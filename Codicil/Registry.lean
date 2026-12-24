import Codicil.Instr
import Codicil.Exceptions.Flow
import Codicil.Types.Laws
import Codicil.Types.Decide
import Codicil.Types.Decide.Apart
import Codicil.Method.Orders
import Codicil.Method.Flow
import Codicil.Method.Marks

/-!
# Every family, finding and ruling, and the checks across them

Each family module proves the checks on its own form. This module lists the
families and proves the checks that hold only of the library as a whole: no two
findings share a number, every finding is cited or says why not, every clause
belongs to a family, to the prefix lines or to a judgment on a whole method, and the
rulings are well formed.

The two judgments on a whole method are not families: the one on control flow
(`Codicil/Method/Flow.lean`), and the one on what is kept of `this` along the paths of the method
(`Codicil/Method/Marks.lean`). Each is four trees over a type of clauses of its own, and no tree is
the rule of an instruction. Their clauses are not clauses of an instruction (`Clause`).
`LibraryClause` is the one type of the clauses of all three kinds, and the checks on the citing of
findings are about that type.

The documentation is generated from these lists, so a family that is not listed
here has no page.
-/

namespace Codicil

/-- A family with its clauses named as clauses of an instruction. -/
def Family.map {C D : Type} (g : C → D) (f : Family C) : Family D where
  name := f.name
  forms := f.forms
  parameters := f.parameters
  describedIn := f.describedIn
  shape := f.shape.map g
  authorship := f.authorship

/-- Every family written so far, in the order of their pages. -/
def families : List (Family Clause) :=
  [ Ldloc.family.map .ldloc
  , Ldloca.family.map .ldloca
  , Stloc.family.map .stloc
  , Ldarg.family.map .ldarg
  , Ldarga.family.map .ldarga
  , Starg.family.map .starg
  , LdcI4.family.map .ldcI4
  , LdcI8.family.map .ldcI8
  , Ldnull.family.map .ldnull
  , Ldstr.family.map .ldstr
  , Dup.family.map .dup
  , Pop.family.map .pop
  , Nop.family.map .nop
  , Add.family.map .add
  , Sub.family.map .sub
  , Mul.family.map .mul
  , BitAnd.family.map .bitAnd
  , BitOr.family.map .bitOr
  , BitXor.family.map .bitXor
  , Shl.family.map .shl
  , Ceq.family.map .ceq
  , Conv.family.map .conv
  , Box.family.map .box
  , Initobj.family.map .initobj
  , Isinst.family.map .isinst
  , Ldflda.family.map .ldflda
  , Ldsfld.family.map .ldsfld
  , Stfld.family.map .stfld
  , Ldobj.family.map .ldobj
  , Stind.family.map .stind
  , Newarr.family.map .newarr
  , Newobj.family.map .newobj
  , Stelem.family.map .stelem
  , Ldtoken.family.map .ldtoken
  , Br.family.map .br
  , Brfalse.family.map .brfalse
  , Brtrue.family.map .brtrue
  , Beq.family.map .beq
  , Bge.family.map .bge
  , BgeUn.family.map .bgeUn
  , Bgt.family.map .bgt
  , BgtUn.family.map .bgtUn
  , Ble.family.map .ble
  , BleUn.family.map .bleUn
  , Blt.family.map .blt
  , BltUn.family.map .bltUn
  , BneUn.family.map .bneUn
  , Switch.family.map .switch
  , Ret.family.map .ret
  , Throw.family.map .throw
  , Rethrow.family.map .rethrow
  , Endfilter.family.map .endfilter
  , Endfinally.family.map .endfinally
  , Call.family.map .call
  , Callvirt.family.map .callvirt
  , Leave.family.map .leave
  , Ldind.family.map .ldind ]

/-- No element of the list is repeated. -/
def distinct {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => !xs.contains x && distinct xs

/-- No element of the first list is in the second. -/
def apart {α : Type} [DecidableEq α] (a b : List α) : Bool := a.all fun x => !b.contains x

/-- Each list has no repeated element, and no two of the lists share one. -/
def distinctParts {α : Type} [DecidableEq α] : List (List α) → Bool
  | [] => true
  | p :: ps => distinct p && ps.all (apart p) && distinctParts ps

theorem distinct_append {α : Type} [DecidableEq α] (a b : List α) :
    distinct (a ++ b) = (distinct a && apart a b && distinct b) := by
  induction a with
  | nil => simp [distinct, apart]
  | cons x a ih =>
    simp only [List.cons_append, distinct, ih, apart, List.all_cons, List.contains_append,
      Bool.not_or]
    cases a.contains x <;> cases b.contains x <;> cases distinct a <;> simp

theorem all_both {α : Type} (p : List α) (f g : α → Bool) :
    (p.all fun x => f x && g x) = (p.all f && p.all g) := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    simp only [List.all_cons, ih]
    cases f x <;> cases g x <;> cases p.all f <;> simp

theorem apart_flatten {α : Type} [DecidableEq α] (p : List α) (ps : List (List α)) :
    apart p ps.flatten = ps.all (apart p) := by
  induction ps with
  | nil => simp [apart]
  | cons q ps ih =>
    simp only [List.flatten_cons, List.all_cons, ← ih, apart, List.contains_append, Bool.not_or,
      all_both]

/-- Lists put end to end have no repeated element exactly when each has none and no two of
them share one. So a list made of parts is checked part by part and pair by pair, and not
as one list. -/
theorem distinct_flatten {α : Type} [DecidableEq α] (parts : List (List α)) :
    distinct parts.flatten = distinctParts parts := by
  induction parts with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.flatten_cons, distinct_append, apart_flatten, ih, distinctParts]

/-! ## The whole from its parts

The clauses of the library are those of the rule on the list of prefixes and of each family
(`clauseParts`), and its findings are those of each group, of each family, and
of the modules that own findings but no clause (`findingParts`). A property of
every clause is proved for each part, from what the family's own module proves,
and the whole follows. No check evaluates one list of every clause, so the cost
of a check does not grow faster than the library. -/

/-- A property that holds of every item of every part holds of every item. -/
theorem all_flatten_of {α : Type} (parts : List (List α)) (p : α → Bool)
    (h : ∀ part, part ∈ parts → part.all p = true) : parts.flatten.all p = true := by
  induction parts with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatten_cons, List.all_append, Bool.and_eq_true]
    exact ⟨h a (.head _), ih fun q hq => h q (.tail _ hq)⟩

/-- Renaming the clauses of a shape renames the list of its clauses. -/
theorem Shape.clauses_map {C D : Type} (e : C → D) (sh : Shape C) :
    (sh.map e).clauses = sh.clauses.map e := by
  induction sh with
  | done c => rfl
  | bind c rest ih => simp [Shape.map, Shape.clauses, ih]
  | test c rest ih => simp [Shape.map, Shape.clauses, ih]
  | note c rest ih => simp [Shape.map, Shape.clauses, ih]

/-- If every clause of a family has a source, so has every clause of the family
when named as a clause of an instruction. -/
theorem sourced_part {C F : Type} [Clauses C F] (e : C → Clause) (g : F → FindingId)
    (hinfo : ∀ c, Clauses.info (e c) = (Clauses.info c).map g)
    (h : ((Clauses.all (C := C)).all fun c => !(Clauses.info c).sources.isEmpty) = true) :
    ((Clause.of e).all fun d => !(Clauses.info d).sources.isEmpty) = true := by
  rw [List.all_eq_true] at h
  simp only [Clause.of, List.all_map, List.all_eq_true, Function.comp]
  intro c hc
  have hs := h c hc
  rw [hinfo]
  simpa [ClauseInfo.map] using hs

/-- If every clause of a family stands on one line of its rule, every clause of
the family, named as a clause of an instruction, stands on a line of the rule so
named. -/
theorem on_lines_part {C F : Type} [Clauses C F] [DecidableEq C] (f : Family C) (e : C → Clause)
    (h : f.eachClauseOnce = true) :
    ((Clause.of e).all fun d => (f.map e).shape.clauses.contains d) = true := by
  have h' := List.all_eq_true.1 h
  simp only [Clause.of, List.all_map, List.all_eq_true, Function.comp]
  intro c hc
  have h1 : f.shape.clauses.count c = 1 := by simpa using h' c hc
  have hmem : c ∈ f.shape.clauses := List.count_pos_iff.1 (by omega)
  show ((f.shape.map e).clauses.contains (e c)) = true
  rw [Shape.clauses_map]
  simpa using ⟨c, hmem, rfl⟩

/-! ## Every identifier is listed

The checks below are about the clauses and findings that the lists hold. These two
theorems say that the lists hold every clause and every finding there is, with
the exceptions that `Clause.namesNoClause` names, now none: a new identifier that is left out of its module's
list does not build. -/

/-- A clause of a part is in the list of all clauses, if the part lists it. -/
theorem listed_of_part {C F : Type} [Clauses C F] (e : C → Clause)
    (hp : (Clauses.all (C := C)).map e ∈ clauseParts) (c : C) (h : c ∈ Clauses.all (C := C)) :
    e c ∈ Clauses.all (C := Clause) :=
  List.mem_flatten.2 ⟨_, hp, List.mem_map.2 ⟨c, h, rfl⟩⟩

/-- The identifiers that name no clause: none now. `call` and `callvirt` each state every clause that
they share. -/
def Clause.namesNoClause : Clause → Bool := fun _ => false

/-- Every identifier there is, is in the list of clauses, or is one of those
that name no clause, of which there are none. -/
theorem every_clause_listed (c : Clause) :
    c.namesNoClause = true ∨ c ∈ Clauses.all (C := Clause) := by
  cases c with
  | prefixes c =>
    exact .inr (listed_of_part .prefixes (by simp [clauseParts, prefixClauses]) c
      (by cases c <;> (try (rename_i k; cases k)) <;> decide))
  | call c =>
    exact .inr (listed_of_part .call (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | ldloc c =>
    exact .inr (listed_of_part .ldloc (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | ldloca c =>
    exact .inr (listed_of_part .ldloca (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | stloc c =>
    exact .inr (listed_of_part .stloc (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | ldarg c =>
    exact .inr (listed_of_part .ldarg (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | ldarga c =>
    exact .inr (listed_of_part .ldarga (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | starg c =>
    exact .inr (listed_of_part .starg (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | ldcI4 c =>
    exact .inr (listed_of_part .ldcI4 (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | ldcI8 c =>
    exact .inr (listed_of_part .ldcI8 (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | ldnull c =>
    exact .inr (listed_of_part .ldnull (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | ldstr c =>
    exact .inr (listed_of_part .ldstr (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | dup c =>
    exact .inr (listed_of_part .dup (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | pop c =>
    exact .inr (listed_of_part .pop (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | nop c =>
    exact .inr (listed_of_part .nop (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | add c =>
    exact .inr (listed_of_part .add (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | sub c =>
    exact .inr (listed_of_part .sub (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | mul c =>
    exact .inr (listed_of_part .mul (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | bitAnd c =>
    exact .inr (listed_of_part .bitAnd (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | bitOr c =>
    exact .inr (listed_of_part .bitOr (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | bitXor c =>
    exact .inr (listed_of_part .bitXor (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | shl c =>
    exact .inr (listed_of_part .shl (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | ceq c =>
    exact .inr (listed_of_part .ceq (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | conv c =>
    exact .inr (listed_of_part .conv (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | box c =>
    exact .inr (listed_of_part .box (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | initobj c =>
    exact .inr (listed_of_part .initobj (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | isinst c =>
    exact .inr (listed_of_part .isinst (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | ldflda c =>
    exact .inr (listed_of_part .ldflda (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | ldsfld c =>
    exact .inr (listed_of_part .ldsfld (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | stfld c =>
    exact .inr (listed_of_part .stfld (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | ldobj c =>
    exact .inr (listed_of_part .ldobj (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | stind c =>
    exact .inr (listed_of_part .stind (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | newarr c =>
    exact .inr (listed_of_part .newarr (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | newobj c =>
    exact .inr (listed_of_part .newobj (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | stelem c =>
    exact .inr (listed_of_part .stelem (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | ldtoken c =>
    exact .inr (listed_of_part .ldtoken (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | br c =>
    exact .inr (listed_of_part .br (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | brfalse c =>
    exact .inr (listed_of_part .brfalse (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | brtrue c =>
    exact .inr (listed_of_part .brtrue (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | beq c =>
    exact .inr (listed_of_part .beq (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | bge c =>
    exact .inr (listed_of_part .bge (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | bgeUn c =>
    exact .inr (listed_of_part .bgeUn (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | bgt c =>
    exact .inr (listed_of_part .bgt (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | bgtUn c =>
    exact .inr (listed_of_part .bgtUn (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | ble c =>
    exact .inr (listed_of_part .ble (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | bleUn c =>
    exact .inr (listed_of_part .bleUn (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | blt c =>
    exact .inr (listed_of_part .blt (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | bltUn c =>
    exact .inr (listed_of_part .bltUn (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | bneUn c =>
    exact .inr (listed_of_part .bneUn (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | switch c =>
    exact .inr (listed_of_part .switch (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | ret c =>
    exact .inr (listed_of_part .ret (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | throw c =>
    exact .inr (listed_of_part .throw (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | rethrow c =>
    exact .inr (listed_of_part .rethrow (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | endfilter c =>
    exact .inr (listed_of_part .endfilter (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | endfinally c =>
    exact .inr (listed_of_part .endfinally (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | callvirt c =>
    exact .inr (listed_of_part .callvirt (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | leave c =>
    exact .inr (listed_of_part .leave (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))
  | ldind c =>
    exact .inr (listed_of_part .ldind (by simp [clauseParts, Clause.of]) c
      (by cases c <;> (try (rename_i g; cases g)) <;> decide))

/-- A finding of a part is in the list of all findings, if the part lists it. -/
theorem finding_listed_of_part {F : Type} [Findings F] (e : F → FindingId)
    (hp : (Findings.all (F := F)).map e ∈ findingParts) (x : F) (h : x ∈ Findings.all (F := F)) :
    e x ∈ Findings.all (F := FindingId) :=
  List.mem_flatten.2 ⟨_, hp, List.mem_map.2 ⟨x, h, rfl⟩⟩

/-- Every finding there is, is in the list of findings. -/
theorem every_finding_listed (x : FindingId) : x ∈ Findings.all (F := FindingId) := by
  cases x with
  | prefixes x =>
    exact finding_listed_of_part .prefixes (by simp [findingParts]) x (by cases x <;> decide)
  | calls x =>
    exact finding_listed_of_part .calls (by simp [findingParts]) x (by cases x <;> decide)
  | ldloc x =>
    exact finding_listed_of_part .ldloc (by simp [findingParts]) x (by cases x <;> decide)
  | loadsStores x =>
    exact finding_listed_of_part .loadsStores (by simp [findingParts]) x (by cases x <;> decide)
  | numeric x =>
    exact finding_listed_of_part .numeric (by simp [findingParts]) x (by cases x <;> decide)
  | objects x =>
    exact finding_listed_of_part .objects (by simp [findingParts]) x (by cases x <;> decide)
  | branches x =>
    exact finding_listed_of_part .branches (by simp [findingParts]) x (by cases x <;> decide)
  | leave x =>
    exact finding_listed_of_part .leave (by simp [findingParts]) x (by cases x <;> decide)
  | ldind x =>
    exact finding_listed_of_part .ldind (by simp [findingParts]) x (by cases x <;> decide)
  | augments x =>
    exact finding_listed_of_part .augments (by simp [findingParts]) x (by cases x <;> decide)
  | unowned x =>
    exact finding_listed_of_part .unowned (by simp [findingParts]) x (by cases x <;> decide)
  | exceptions x =>
    exact finding_listed_of_part .exceptions (by simp [findingParts]) x (by cases x <;> decide)
  | types x =>
    exact finding_listed_of_part .types (by simp [findingParts]) x (by cases x <;> decide)
  | methodFlow x =>
    exact finding_listed_of_part .methodFlow (by simp [findingParts]) x (by cases x <;> decide)
  | methodMarks x =>
    exact finding_listed_of_part .methodMarks (by simp [findingParts]) x (by cases x <;> decide)

/-! ## Families and clauses -/

/-- No two families share a name. -/
theorem family_names_distinct : distinct (families.map (·.name)) = true := by decide

/-- A clause that stands on a line of a listed family's rule stands on a line. -/
theorem line_in_families (fam : Family Clause) (hf : fam ∈ families) (part : List Clause)
    (h : (part.all fun d => fam.shape.clauses.contains d) = true) :
    (part.all fun c =>
      families.any (fun f => f.shape.clauses.contains c) || prefixClauses.contains c) = true := by
  rw [List.all_eq_true] at h ⊢
  intro c hc
  simp only [Bool.or_eq_true, List.any_eq_true]
  exact Or.inl ⟨fam, hf, h c hc⟩

/-- Every clause stands on a line of some family's rule, or is one of the clauses
of the rule on the list of prefixes. Proved for each family from its own `eachClauseOnce`. -/
theorem every_clause_has_a_line :
    ((Clauses.all (C := Clause)).all fun c =>
      families.any (fun f => f.shape.clauses.contains c) || prefixClauses.contains c) = true := by
  refine all_flatten_of clauseParts _ fun part h => ?_
  simp only [clauseParts, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl
  · rw [List.all_eq_true]
    intro c hc
    simp only [Bool.or_eq_true]
    exact Or.inr (by simpa using hc)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Ldloc.family .ldloc Ldloc.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Ldloca.family .ldloca Ldloca.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Stloc.family .stloc Stloc.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Ldarg.family .ldarg Ldarg.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Ldarga.family .ldarga Ldarga.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Starg.family .starg Starg.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part LdcI4.family .ldcI4 LdcI4.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part LdcI8.family .ldcI8 LdcI8.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Ldnull.family .ldnull Ldnull.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Ldstr.family .ldstr Ldstr.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Dup.family .dup Dup.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Pop.family .pop Pop.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Nop.family .nop Nop.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Add.family .add Add.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Sub.family .sub Sub.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Mul.family .mul Mul.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part BitAnd.family .bitAnd BitAnd.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part BitOr.family .bitOr BitOr.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part BitXor.family .bitXor BitXor.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Shl.family .shl Shl.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Ceq.family .ceq Ceq.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Conv.family .conv Conv.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Box.family .box Box.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Initobj.family .initobj Initobj.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Isinst.family .isinst Isinst.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Ldflda.family .ldflda Ldflda.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Ldsfld.family .ldsfld Ldsfld.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Stfld.family .stfld Stfld.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Ldobj.family .ldobj Ldobj.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Stind.family .stind Stind.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Newarr.family .newarr Newarr.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Newobj.family .newobj Newobj.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Stelem.family .stelem Stelem.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Ldtoken.family .ldtoken Ldtoken.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Br.family .br Br.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Brfalse.family .brfalse Brfalse.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Brtrue.family .brtrue Brtrue.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Beq.family .beq Beq.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Bge.family .bge Bge.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part BgeUn.family .bgeUn BgeUn.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Bgt.family .bgt Bgt.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part BgtUn.family .bgtUn BgtUn.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Ble.family .ble Ble.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part BleUn.family .bleUn BleUn.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Blt.family .blt Blt.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part BltUn.family .bltUn BltUn.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part BneUn.family .bneUn BneUn.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Switch.family .switch Switch.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Ret.family .ret Ret.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Throw.family .throw Throw.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Rethrow.family .rethrow Rethrow.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Endfilter.family .endfilter Endfilter.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Endfinally.family .endfinally Endfinally.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Call.family .call Call.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Callvirt.family .callvirt Callvirt.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Leave.family .leave Leave.eachClauseOnce)
  · exact line_in_families _ (by simp [families]) _ (on_lines_part Ldind.family .ldind Ldind.eachClauseOnce)

/-- Every clause of the rule on the list of prefixes stands on a line of that rule. -/
theorem every_prefix_clause_has_a_line :
    (prefixClauses.all fun c =>
      (Prefixes.shape.map Clause.prefixes).clauses.contains c) = true := by
  decide

/-- With the prefix lines in front, a rule is well kinded exactly when it is well
kinded without them: each prefix line that is a `test` carries a condition, and
the one that is a `note` carries a clause that cannot fail. This holds of every
rule, whatever stands under the prefix lines. -/
theorem prefix_lines_well_kinded (sh : Shape Clause) :
    (Prefixes.linesShape Clause.prefixes sh).wellKinded = sh.wellKinded := by
  rfl

/-- Every clause has a source. Proved for each family from its own `sourced`. -/
theorem every_clause_sourced :
    ((Clauses.all (C := Clause)).all fun c => !(Clauses.info c).sources.isEmpty) = true := by
  refine all_flatten_of clauseParts _ fun part h => ?_
  simp only [clauseParts, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl
  · exact sourced_part .prefixes .prefixes (fun _ => rfl) Prefixes.sourced
  · exact sourced_part .ldloc .ofCited (fun _ => rfl) Ldloc.sourced
  · exact sourced_part .ldloca .ofCited (fun _ => rfl) Ldloca.sourced
  · exact sourced_part .stloc .ofCited (fun _ => rfl) Stloc.sourced
  · exact sourced_part .ldarg .ofCited (fun _ => rfl) Ldarg.sourced
  · exact sourced_part .ldarga .ofCited (fun _ => rfl) Ldarga.sourced
  · exact sourced_part .starg .ofCited (fun _ => rfl) Starg.sourced
  · exact sourced_part .ldcI4 .loadsStores (fun _ => rfl) LdcI4.sourced
  · exact sourced_part .ldcI8 .loadsStores (fun _ => rfl) LdcI8.sourced
  · exact sourced_part .ldnull .loadsStores (fun _ => rfl) Ldnull.sourced
  · exact sourced_part .ldstr .loadsStores (fun _ => rfl) Ldstr.sourced
  · exact sourced_part .dup .loadsStores (fun _ => rfl) Dup.sourced
  · exact sourced_part .pop .loadsStores (fun _ => rfl) Pop.sourced
  · exact sourced_part .nop .loadsStores (fun _ => rfl) Nop.sourced
  · exact sourced_part .add .ofNumericCited (fun _ => rfl) Add.sourced
  · exact sourced_part .sub .ofNumericCited (fun _ => rfl) Sub.sourced
  · exact sourced_part .mul .numeric (fun _ => rfl) Mul.sourced
  · exact sourced_part .bitAnd .numeric (fun _ => rfl) BitAnd.sourced
  · exact sourced_part .bitOr .numeric (fun _ => rfl) BitOr.sourced
  · exact sourced_part .bitXor .numeric (fun _ => rfl) BitXor.sourced
  · exact sourced_part .shl .numeric (fun _ => rfl) Shl.sourced
  · exact sourced_part .ceq .numeric (fun _ => rfl) Ceq.sourced
  · exact sourced_part .conv .numeric (fun _ => rfl) Conv.sourced
  · exact sourced_part .box .ofObjectsCited (fun _ => rfl) Box.sourced
  · exact sourced_part .initobj .ofObjectsCited (fun _ => rfl) Initobj.sourced
  · exact sourced_part .isinst .ofObjectsCited (fun _ => rfl) Isinst.sourced
  · exact sourced_part .ldflda .ofObjectsCited (fun _ => rfl) Ldflda.sourced
  · exact sourced_part .ldsfld .ofObjectsCited (fun _ => rfl) Ldsfld.sourced
  · exact sourced_part .stfld .ofObjectsCited (fun _ => rfl) Stfld.sourced
  · exact sourced_part .ldobj .ofObjectsCited (fun _ => rfl) Ldobj.sourced
  · exact sourced_part .stind .ofObjectsCited (fun _ => rfl) Stind.sourced
  · exact sourced_part .newarr .ofObjectsCited (fun _ => rfl) Newarr.sourced
  · exact sourced_part .newobj .ofObjectsCited (fun _ => rfl) Newobj.sourced
  · exact sourced_part .stelem .ofObjectsCited (fun _ => rfl) Stelem.sourced
  · exact sourced_part .ldtoken .ofObjectsCited (fun _ => rfl) Ldtoken.sourced
  · exact sourced_part .br .ofBranchesCited (fun _ => rfl) Br.sourced
  · exact sourced_part .brfalse .ofBranchesCited (fun _ => rfl) Brfalse.sourced
  · exact sourced_part .brtrue .ofBranchesCited (fun _ => rfl) Brtrue.sourced
  · exact sourced_part .beq .ofBranchesCited (fun _ => rfl) Beq.sourced
  · exact sourced_part .bge .ofBranchesCited (fun _ => rfl) Bge.sourced
  · exact sourced_part .bgeUn .ofBranchesCited (fun _ => rfl) BgeUn.sourced
  · exact sourced_part .bgt .ofBranchesCited (fun _ => rfl) Bgt.sourced
  · exact sourced_part .bgtUn .ofBranchesCited (fun _ => rfl) BgtUn.sourced
  · exact sourced_part .ble .ofBranchesCited (fun _ => rfl) Ble.sourced
  · exact sourced_part .bleUn .ofBranchesCited (fun _ => rfl) BleUn.sourced
  · exact sourced_part .blt .ofBranchesCited (fun _ => rfl) Blt.sourced
  · exact sourced_part .bltUn .ofBranchesCited (fun _ => rfl) BltUn.sourced
  · exact sourced_part .bneUn .ofBranchesCited (fun _ => rfl) BneUn.sourced
  · exact sourced_part .switch .ofBranchesCited (fun _ => rfl) Switch.sourced
  · exact sourced_part .ret .ofBranchesCited (fun _ => rfl) Ret.sourced
  · exact sourced_part .throw .ofBranchesCited (fun _ => rfl) Throw.sourced
  · exact sourced_part .rethrow .ofBranchesCited (fun _ => rfl) Rethrow.sourced
  · exact sourced_part .endfilter .ofBranchesCited (fun _ => rfl) Endfilter.sourced
  · exact sourced_part .endfinally .ofBranchesCited (fun _ => rfl) Endfinally.sourced
  · exact sourced_part .call .ofCallsCited (fun _ => rfl) Call.sourced
  · exact sourced_part .callvirt .ofCallsCited (fun _ => rfl) Callvirt.sourced
  · exact sourced_part .leave (WithGroup.elim FindingId.ofBranchesCited FindingId.leave) (fun _ => rfl) Leave.sourced
  · exact sourced_part .ldind .ofObjectsCited (fun _ => rfl) Ldind.sourced

/-! ## The clauses of the library

Those of the rules for the instructions, and those of the two judgments on a whole method. The three
theorems above on the clauses of an instruction, that each is listed, stands on a line and has a
source, are stated again here of every clause of the library. -/

/-- A clause of the library: one of a rule for an instruction with its prefixes, one of the judgment
on control flow in a whole method, or one of the judgment on what is kept of `this`. -/
inductive LibraryClause where
  | instr (c : Clause)
  | methodFlow (c : Method.Flow.Clause)
  | methodMarks (c : Method.Marks.Clause)
  deriving DecidableEq, Repr

instance : Clauses LibraryClause FindingId where
  info
    | .instr c => Clauses.info c
    | .methodFlow c => (Clauses.info c).map .ofMethodFlowCited
    | .methodMarks c => (Clauses.info c).map .ofMethodMarksCited
  all :=
    (Clauses.all (C := Clause)).map .instr
      ++ (Clauses.all (C := Method.Flow.Clause)).map .methodFlow
      ++ (Clauses.all (C := Method.Marks.Clause)).map .methodMarks

/-- A property of every clause of the library holds if it holds of the clauses of each kind. -/
theorem library_all_of (p : LibraryClause → Bool)
    (hi : ((Clauses.all (C := Clause)).all fun c => p (.instr c)) = true)
    (hf : ((Clauses.all (C := Method.Flow.Clause)).all fun c => p (.methodFlow c)) = true)
    (hm : ((Clauses.all (C := Method.Marks.Clause)).all fun c => p (.methodMarks c)) = true) :
    (Clauses.all (C := LibraryClause)).all p = true := by
  show (((Clauses.all (C := Clause)).map LibraryClause.instr
    ++ (Clauses.all (C := Method.Flow.Clause)).map LibraryClause.methodFlow
    ++ (Clauses.all (C := Method.Marks.Clause)).map LibraryClause.methodMarks).all p) = true
  rw [List.all_append, List.all_append, List.all_map, List.all_map, List.all_map, Bool.and_eq_true,
    Bool.and_eq_true]
  exact ⟨⟨hi, hf⟩, hm⟩

/-- Every clause there is, of an instruction or of a judgment, is in the list of clauses of the
library. -/
theorem every_library_clause_listed (c : LibraryClause) :
    c ∈ Clauses.all (C := LibraryClause) := by
  cases c with
  | instr c =>
    rcases every_clause_listed c with h | h
    · exact absurd h (by simp [Clause.namesNoClause])
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨c, h, rfl⟩))
  | methodFlow c =>
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.2 ⟨c, (by cases c <;> decide : c ∈ Clauses.all (C := Method.Flow.Clause)), rfl⟩))
  | methodMarks c =>
    exact List.mem_append_right _
      (List.mem_map.2 ⟨c, (by cases c <;> decide : c ∈ Clauses.all (C := Method.Marks.Clause)), rfl⟩)

/-- Does the clause stand on a line: for a clause of an instruction, as `every_clause_has_a_line`
says; for a clause of a judgment, of one of its four trees? -/
def LibraryClause.hasLine : LibraryClause → Bool
  | .instr c => families.any (fun f => f.shape.clauses.contains c) || prefixClauses.contains c
  | .methodFlow c => Method.Flow.judgment.clauses.contains c
  | .methodMarks c => Method.Marks.judgment.clauses.contains c

/-- Every clause of the library stands on a line. Proved for each judgment from its own
`eachClauseOnce`. -/
theorem every_library_clause_has_a_line :
    (Clauses.all (C := LibraryClause)).all LibraryClause.hasLine = true := by
  refine library_all_of _ every_clause_has_a_line ?_ ?_
  · have h := List.all_eq_true.1 Method.Flow.eachClauseOnce
    rw [List.all_eq_true]
    intro c hc
    have h1 : Method.Flow.judgment.clauses.count c = 1 := by simpa using h c hc
    exact List.contains_iff_mem.2 (List.count_pos_iff.1 (by omega))
  · have h := List.all_eq_true.1 Method.Marks.eachClauseOnce
    rw [List.all_eq_true]
    intro c hc
    have h1 : Method.Marks.judgment.clauses.count c = 1 := by simpa using h c hc
    exact List.contains_iff_mem.2 (List.count_pos_iff.1 (by omega))

/-- Every clause of the library has a source. Proved for each judgment from its own `sourced`. -/
theorem every_library_clause_sourced :
    ((Clauses.all (C := LibraryClause)).all fun c => !(Clauses.info c).sources.isEmpty) = true := by
  refine library_all_of _ every_clause_sourced ?_ ?_
  · have h := List.all_eq_true.1 Method.Flow.sourced
    rw [List.all_eq_true]
    intro c hc
    have hs := h c hc
    show (!((Clauses.info c).map FindingId.ofMethodFlowCited).sources.isEmpty) = true
    simpa [ClauseInfo.map] using hs
  · have h := List.all_eq_true.1 Method.Marks.sourced
    rw [List.all_eq_true]
    intro c hc
    have hs := h c hc
    show (!((Clauses.info c).map FindingId.ofMethodMarksCited).sources.isEmpty) = true
    simpa [ClauseInfo.map] using hs

/-! ## Findings -/

/-- The numbers of the findings, in order. -/
def findingNumbers : List Nat :=
  (Findings.all (F := FindingId)).map fun f => (Findings.info f).number

/-- No two findings share a number. -/
theorem finding_numbers_distinct : distinct findingNumbers = true := by decide

/-- Every finding gives at least one reading other than the working choice. Proved for the findings of
each part. -/
theorem findings_have_readings : findingsHaveReadings FindingId = true := by
  refine all_flatten_of findingParts _ fun part h => ?_
  simp only [findingParts, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl <;> decide

/-- A finding that says why no clause cites it yet gives a reason: the text is not
empty. -/
theorem pending_reasons_given :
    ((Findings.all (F := FindingId)).all fun x => (Findings.info x).pending != some "") = true := by
  refine all_flatten_of findingParts _ fun part h => ?_
  simp only [findingParts, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl <;> decide

/-- Every place in the augments document that a finding is about names a heading
that is in the table, under its area, and, where it names a section, one that the
heading amends. The same is checked below for the places that clauses and shared
definitions cite. -/
theorem finding_places_known :
    ((Findings.all (F := FindingId)).all fun x =>
      (Findings.info x).about.all Place.augmentKnown) = true := by
  refine all_flatten_of findingParts _ fun part h => ?_
  simp only [findingParts, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl <;> decide

/-- The clauses of the six families that can cite the findings of `LoadsStores.Cited`. -/
def slotClauses : List Clause :=
  Clause.of .ldloc ++ Clause.of .ldloca ++ Clause.of .stloc ++ Clause.of .ldarg ++ Clause.of .ldarga
    ++ Clause.of .starg

/-- The clauses of the nine numeric families. -/
def numericClauses : List Clause :=
  Clause.of .add ++ Clause.of .sub ++ Clause.of .mul ++ Clause.of .bitAnd ++ Clause.of .bitOr
    ++ Clause.of .bitXor ++ Clause.of .shl ++ Clause.of .ceq ++ Clause.of .conv

/-- The clauses of the thirteen families of instructions on objects and addresses. -/
def objectClauses : List Clause :=
  Clause.of .box ++ Clause.of .initobj ++ Clause.of .isinst ++ Clause.of .ldflda
    ++ Clause.of .ldsfld ++ Clause.of .stfld ++ Clause.of .ldobj ++ Clause.of .ldind
    ++ Clause.of .stind ++ Clause.of .newarr ++ Clause.of .newobj ++ Clause.of .stelem
    ++ Clause.of .ldtoken

/-- The clauses of the ten branches on two operands, which read Table III.4. -/
def compareBranchClauses : List Clause :=
  Clause.of .beq ++ Clause.of .bge ++ Clause.of .bgeUn ++ Clause.of .bgt ++ Clause.of .bgtUn
    ++ Clause.of .ble ++ Clause.of .bleUn ++ Clause.of .blt ++ Clause.of .bltUn ++ Clause.of .bneUn

/-- The clauses of the other branches and transfers of control that can cite a finding on the kind
of an operand. -/
def operandClauses : List Clause :=
  Clause.of .brfalse ++ Clause.of .brtrue ++ Clause.of .switch ++ Clause.of .throw
    ++ Clause.of .endfilter

/-- The clauses of `call` and `callvirt`. -/
def callClauses : List Clause := Clause.of .call ++ Clause.of .callvirt

/-- The clauses that can cite a finding, in parts. A clause's sources can name only the
findings of its own family and of the groups its family uses, so a finding of a
family can be cited only by that family's clauses, a finding of the module for the calls
only by the clauses of `call` and `callvirt`, and a finding of the loads and
stores only by the clauses of those families. The exception is the six families among them
whose clauses cite findings of the type `LoadsStores.Cited`. Their clauses can also cite the
findings of the shared definitions on types and those of `ldind` and `ldloc`. A finding of the
numeric instructions can be cited by the clauses of those nine families, and those of `add` and
`sub` can also cite the findings of `ldind`. The clauses of the instructions on objects and
addresses cite findings of the type `Objects.Cited`: their own, those of `ldind`, of the loads and
stores, of the numeric instructions, and of the shared definitions on types. The clauses of the
branches and the other transfers of control can cite the findings of
`Codicil/Families/Branches.lean`; those of them that ask for the kind of an operand can cite the
findings of the numeric instructions as well; those of `ret`, which tests verifier-assignable-to,
the findings that this depends on; and those that read the exception table, the findings of the
shared definitions on exception handling. The clauses of `call` and `callvirt` can cite, besides the
findings of `Codicil/Groups/Calls.lean`, what those of the instructions on objects can. No clause of
an instruction can name a finding of the augments document, one that no module owns, or one of a
judgment on a whole method. The clauses of the two judgments that can cite the finding are given
beside these (`FindingId.methodFlowCiters` and `FindingId.methodMarksCiters`). `citers_complete`
proves that the three together leave no citing clause out. -/
def FindingId.citerParts : FindingId → List (List Clause)
  | .prefixes _ => [prefixClauses]
  | .calls _ => [callClauses]
  | .ldloc _ => [slotClauses]
  | .loadsStores _ =>
    [ slotClauses
    , Clause.of .ldcI4 ++ Clause.of .ldcI8 ++ Clause.of .ldnull ++ Clause.of .ldstr
      ++ Clause.of .dup ++ Clause.of .pop ++ Clause.of .nop
    , objectClauses, callClauses ]
  | .numeric _ => [numericClauses, objectClauses, compareBranchClauses, operandClauses, callClauses]
  | .objects _ => [objectClauses, callClauses]
  | .branches _ =>
    [ compareBranchClauses, operandClauses
    , Clause.of .br ++ Clause.of .ret ++ Clause.of .rethrow ++ Clause.of .endfinally
      ++ Clause.of .leave ]
  | .leave _ => [Clause.of .leave]
  | .ldind _ => [objectClauses, slotClauses, Clause.of .add ++ Clause.of .sub, Clause.of .ret, callClauses]
  | .types _ => [slotClauses, objectClauses, Clause.of .ret, callClauses]
  | .exceptions _ =>
    [ compareBranchClauses
    , Clause.of .br ++ Clause.of .brfalse ++ Clause.of .brtrue ++ Clause.of .switch
    , Clause.of .throw ++ Clause.of .rethrow ++ Clause.of .endfinally ++ Clause.of .leave ]
  | .augments _ | .unowned _ | .methodFlow _ | .methodMarks _ => []

/-- The clauses of the judgment on control flow in a whole method that can cite the finding: none for
a finding of the prefixes, of the instructions on objects, of `leave` or of the other judgment, which
its type `Method.Flow.Cited` cannot name, and every one for any other finding. -/
def FindingId.methodFlowCiters : FindingId → List Method.Flow.Clause
  | .prefixes _ | .objects _ | .leave _ | .methodMarks _ => []
  | _ => Clauses.all (C := Method.Flow.Clause)

/-- The clauses of the judgment on what is kept of `this` that can cite the finding: none for a finding
of the prefixes or of `leave`, which its type `Method.Marks.Cited` cannot name, and every one for any
other finding. -/
def FindingId.methodMarksCiters : FindingId → List Method.Marks.Clause
  | .prefixes _ | .leave _ => []
  | _ => Clauses.all (C := Method.Marks.Clause)

/-- The clauses that can cite a finding, as one list: those of the rules for the instructions, and
those of the two judgments on a whole method. -/
def FindingId.citers (x : FindingId) : List LibraryClause :=
  x.citerParts.flatten.map .instr ++ x.methodFlowCiters.map .methodFlow
    ++ x.methodMarksCiters.map .methodMarks

/-- Does some clause of the library cite the finding? The parts are looked through one by one, so that
the cost does not grow with the length of one list. -/
def FindingId.cited (x : FindingId) : Bool :=
  (x.citerParts.any fun part => part.any fun c => (Clauses.findingsOf c).contains x)
    || (x.methodFlowCiters.any fun c =>
      (Clauses.findingsOf (LibraryClause.methodFlow c)).contains x)
    || x.methodMarksCiters.any fun c =>
      (Clauses.findingsOf (LibraryClause.methodMarks c)).contains x

/-- `FindingId.cited` looks among all the clauses that can cite the finding. -/
theorem FindingId.cited_eq (x : FindingId) :
    x.cited = x.citers.any fun c => (Clauses.findingsOf c).contains x := by
  simp only [FindingId.cited, FindingId.citers, List.any_append, List.any_map, List.any_flatten]
  rfl

/-- A clause of an instruction is among the clauses that can cite a finding if it is in one of the
parts. -/
theorem FindingId.citers_instr (x : FindingId) (c : Clause)
    (h : x.citerParts.flatten.contains c = true) : x.citers.contains (.instr c) = true :=
  List.contains_iff_mem.2
    (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map.2 ⟨c, List.contains_iff_mem.1 h, rfl⟩)))

/-- A clause of the judgment on control flow is among the clauses that can cite a finding if it is
listed for it. -/
theorem FindingId.citers_methodFlow (x : FindingId) (c : Method.Flow.Clause)
    (h : x.methodFlowCiters.contains c = true) : x.citers.contains (.methodFlow c) = true :=
  List.contains_iff_mem.2
    (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map.2 ⟨c, List.contains_iff_mem.1 h, rfl⟩)))

/-- A clause of the judgment on what is kept of `this` is among the clauses that can cite a finding if
it is listed for it. -/
theorem FindingId.citers_methodMarks (x : FindingId) (c : Method.Marks.Clause)
    (h : x.methodMarksCiters.contains c = true) : x.citers.contains (.methodMarks c) = true :=
  List.contains_iff_mem.2
    (List.mem_append_right _ (List.mem_map.2 ⟨c, List.contains_iff_mem.1 h, rfl⟩))

/-- Every clause of an instruction that cites a finding is in one of the parts of the finding.
Proved for the clauses of each part. -/
theorem citer_parts_complete :
    ((Clauses.all (C := Clause)).all fun c =>
      (Clauses.findingsOf c).all fun x => x.citerParts.flatten.contains c) = true := by
  refine all_flatten_of clauseParts _ fun part h => ?_
  simp only [clauseParts, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl <;> decide

/-- Every clause of the judgment on control flow that cites a finding is listed for it. -/
theorem method_flow_citers_complete :
    ((Clauses.all (C := Method.Flow.Clause)).all fun c =>
      (Clauses.findingsOf (LibraryClause.methodFlow c)).all fun x =>
        x.methodFlowCiters.contains c) = true := by decide

/-- Every clause of the judgment on what is kept of `this` that cites a finding is listed for it. -/
theorem method_marks_citers_complete :
    ((Clauses.all (C := Method.Marks.Clause)).all fun c =>
      (Clauses.findingsOf (LibraryClause.methodMarks c)).all fun x =>
        x.methodMarksCiters.contains c) = true := by decide

/-- Every clause of the library that cites a finding is among the clauses that can cite it. -/
theorem citers_complete :
    ((Clauses.all (C := LibraryClause)).all fun c =>
      (Clauses.findingsOf c).all fun x => x.citers.contains c) = true := by
  refine library_all_of _ ?_ ?_ ?_
  · have h := List.all_eq_true.1 citer_parts_complete
    refine List.all_eq_true.2 fun c hc => List.all_eq_true.2 fun x hx => ?_
    exact x.citers_instr c (List.all_eq_true.1 (h c hc) x hx)
  · have h := List.all_eq_true.1 method_flow_citers_complete
    refine List.all_eq_true.2 fun c hc => List.all_eq_true.2 fun x hx => ?_
    exact x.citers_methodFlow c (List.all_eq_true.1 (h c hc) x hx)
  · have h := List.all_eq_true.1 method_marks_citers_complete
    refine List.all_eq_true.2 fun c hc => List.all_eq_true.2 fun x hx => ?_
    exact x.citers_methodMarks c (List.all_eq_true.1 (h c hc) x hx)

/-- Every finding is cited by a clause, or says why none cites it yet; and none
does both. Proved for the findings of each part, against the clauses that can
cite them. -/
theorem findings_cited_or_pending :
    ((Findings.all (F := FindingId)).all fun x =>
      x.cited != (Findings.info x).pending.isSome) = true := by
  refine all_flatten_of findingParts _ fun part h => ?_
  simp only [findingParts, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl <;> decide

/-- No clause cites a finding one of whose readings has an effect that is not
established. When a rule first needs such a finding, the effect is worked out in
the same batch; until it is, the build fails here. Proved for the findings of each
part, against the clauses that can cite them. -/
theorem cited_findings_have_established_effects :
    ((Findings.all (F := FindingId)).all fun x =>
      !x.cited || (Findings.info x).effectsEstablished) = true := by
  refine all_flatten_of findingParts _ fun part h => ?_
  simp only [findingParts, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl <;> decide

/-! ## Rulings -/

/-- Every ruling made so far, with the finding it rules on. -/
def rulings : List (FindingId × Ruling) :=
  (Findings.all (F := FindingId)).filterMap fun x => (Findings.info x).ruling.map fun r => (x, r)

/-- No two rulings share a number. -/
theorem ruling_numbers_distinct : distinct (rulings.map (·.2.number)) = true := by decide

/-- Every ruling chooses a reading its finding lists. -/
theorem rulings_choose_a_reading : rulingsChooseAReading FindingId = true := by decide

/-- A ruling that follows an observed behaviour gives an observation's identifier,
and no other ruling gives one. No ruling made so far follows an observation, so
today this checks that none gives an identifier. -/
theorem observed_rulings_name_the_observation :
    (rulings.all fun xr => decide (xr.2.basis = .observed) == xr.2.observation.isSome) = true := by
  decide

/-- No ruling gives an empty identifier for its observation. That the identifier is
that of a recorded observation is not checked: no observation is recorded yet. -/
theorem observation_identifiers_given :
    (rulings.all fun xr => xr.2.observation != some "") = true := by decide

/-! ## Open points

Points raised against a rule written so far that are not settled. Each is printed
on the family's page, and is to be taken up when the rule is drafted again. -/

/-- What the judgment on what is kept of `this` states of an input of a rule, and where the rule is
given it: `what` it states, in the function `function` of `Codicil/Method/Marks.lean`. -/
def keptOfThis (what function : String) : String :=
  "The judgment method-marks states " ++ what ++ ", in the function `" ++ function ++ "` of \
    `Codicil/Method/Marks.lean`. Where a whole method is followed, `Codicil/Method/Joined.lean` \
    gives the rule the answer of that function, in the record `Facts` of `Codicil/Instr.lean`."

/-- `keptOfThis`, for a rule that reads whether an item of the stack is an uninitialized `this`. -/
def itemKept : String := keptOfThis "which items of the stack are one" "itemIsUninitThis"

/-- The two points that are open for every numeric family. -/
def numericOpenPoints : List String :=
  [ "Whether an uninitialized this may be used here is not settled (finding F-120). The \
     working choice follows the words \"No operations can be performed\" of §III.1.8.1.4. The \
     state carries no mark for such a value: the rule takes the mark as an input. " ++ itemKept
  , "Whether a method pointer may be an operand here is not settled (finding F-121). The \
     rule makes the instruction invalid; another reading takes the pointer as a native int." ]

/-- The point that is open for each instruction on objects and addresses that takes an operand which
may be an uninitialized `this`. `kept` says what states the mark. -/
def objectMarkPoint (finding : String) (kept : String := itemKept) : String :=
  "Whether an uninitialized this may be used here is not settled (finding " ++ finding ++ "). The \
    working choice follows the words \"No operations can be performed\" of §III.1.8.1.4, and what \
    they except. The state carries no mark for such a value: the rule takes the mark as an input. "
    ++ kept

/-- The point that is open for each instruction that reads or writes through an address by the
relation the text names. -/
def widthPoint (finding : String) : String :=
  "How wide a type an instruction may name for an address is not settled (finding " ++ finding ++ "). The \
    working choice takes assignable-to as it is printed, which relates int32 and int8, so that an \
    instruction that names a four-byte type through an int8& is accepted. Another reading asks for equal verification \
    types."

/-- The point that is open for the obj of a field instruction. -/
def boxedParameterPoint : String :=
  "The rule rejects, as invalid, a boxed generic parameter as the obj for a field of the class that \
    is its constraint. Both authors' drafts do so by the letter of the Correctness paragraph of \
    ldflda. The note of §II.9.11 supposes that such an access is possible once the value is boxed. \
    Finding F-152."

/-- The open point on family access, for the instructions that reach a field through an item of the
stack. -/
def familyAccessPoint : String :=
  "Whether the field is accessible is read as one fact about the field. For family access, \
    §I.8.5.3.2 adds a requirement for verifiable code on the item the field is reached through. \
    The input does not include it, and the rule does not state it. No judgment of the library \
    states it. Finding F-155; finding F-287 says the same of the calls."

/-- The open point on the uninitialized `this`, for the branches and other transfers of control that
take the mark. -/
def uninitThisOpenPoint : String :=
  "Whether an uninitialized this may be used here is not settled (finding F-202). The \
   working choice follows the words \"No operations can be performed\" of §III.1.8.1.4. The \
   state carries no mark for such a value: the rule takes the mark as an input. " ++ itemKept

/-- The open point on the method pointer, for the branches and `switch`. -/
def methodPointerOpenPoint : String :=
  "Whether a method pointer may be the operand here is not settled (finding F-121). The rule \
   makes the instruction invalid. The drafts of both authors of this rule took the pointer as a \
   native int."

/-- The open point on fall through, for the conditional branches and `switch`. -/
def fallThroughOpenPoint : String :=
  "The rule does not state the conditions on fall through: that control does not fall into a \
   filter or a handler, or out of a protected block, a filter or a handler, and that it falls \
   into a protected block only with an empty stack (§I.12.4.2.8.1 and the last note of \
   §I.12.4.2.8.2.7). They bind every instruction that falls through, and the judgment on control \
   flow in a whole method states them, in its clauses `method-flow.noFallIntoHandler`, \
   `method-flow.noFallOutOfBlock` and `method-flow.fallsIntoTryEmpty`."

/-- The open point on the sequences that create a delegate. -/
def delegateOpenPoint : String :=
  "Which addresses lie within a sequence that creates a delegate is an input of the rule. No \
   judgment of the library reads them off the instructions. Where a whole method is followed \
   (`Codicil/Method/Joined.lean`), no address is taken to lie within one: each such sequence \
   contains ldftn or ldvirtftn, which are not in the first slice."

/-- The points that are open for the eight ordering branches. -/
def orderingOpenPoints : List String :=
  [ methodPointerOpenPoint, fallThroughOpenPoint, delegateOpenPoint ]

/-- The points that are open for `beq` and `bne.un`. -/
def equalityOpenPoints : List String := uninitThisOpenPoint :: orderingOpenPoints

/-- The points that are open for `call` and `callvirt` alike. -/
def callOpenPoints : List String :=
  [ "What type the this pointer has, where the method is virtual and the reference names a value type \
     as its class, is a question for the maintainer (finding F-268). The passages contradict each \
     other. The rule takes a managed pointer to the value type, and makes the boxed value invalid."
  , "Whether a call of the Address method of an array is an exception to the sentence that a call of a \
     method returning a managed pointer is not verifiable is a question for the maintainer (finding \
     F-023). The rule makes it unverifiable, with readonly. or without."
  , "Whether an argument or a this pointer of the wrong type makes the call invalid, or only \
     unverifiable, is a question for the maintainer, with the same question for starg (findings F-001 \
     and F-109). The rule makes it invalid, but for a native int where a managed pointer is asked for."
  , "Whether an uninitialized this may be used here is not settled (finding F-279). The state carries \
     no mark for such a value: the rule takes the marks as inputs. The judgment method-marks \
     states them, in the functions `receiverIsUninitThis` and `argumentIsUninitThis` of \
     `Codicil/Method/Marks.lean`. What a call of a constructor does to the marks is not in the \
     result of the rule: that judgment states it, in its clause `method-marks.constructs`. Where \
     a whole method is followed, `Codicil/Method/Joined.lean` gives the rule the answers of the \
     functions, in the record `Facts` of `Codicil/Instr.lean`, and moves the marks as that \
     judgment states."
  , "After tail., passing a managed pointer into the frame that is removed is not correct. The \
     state does not say where a pointer points, and the judgment method-marks keeps nothing of \
     where one came from (finding F-340), so the rule reports such a call as unverifiable and not \
     as invalid. Finding F-274."
  , "Whether visibility and accessibility allow the call is read as one fact about the method. For \
     family access, §I.8.5.3.2 adds a requirement for verifiable code on the item the member is accessed \
     through. The input does not include it, and the rule does not state it. No judgment of the \
     library states it. Finding F-287." ]

/-- The open points against each family's rule, by the family's name. -/
def openPoints : List (String × List String) :=
  [ ("ldloc",
      [ "Whether a proof that the local variable has been assigned may take the place of the \
         localsinit flag at a load is a question for the maintainer (finding F-006). The two \
         authors of the rule differ on it. The rule asks for the flag." ])
  , ("stloc",
      [ "Whether an uninitialized this may be used here is not settled (finding F-110). The \
         working choice follows the words \"No operations can be performed\" of \
         §III.1.8.1.4. The state carries no mark for such a value: the rule takes the mark as an \
         input. " ++ itemKept
      , "Whether a generic parameter may be constrained to a type that is not its own \
         verification type, such as unsigned int32, is not settled (§II.9.11). Where it may, \
         the other reading of finding F-031 accepts a store that the rule rejects." ])
  , ("ldarg",
      [ "Whether an uninitialized this may be used here is not settled (finding F-103). The \
         working choice follows the words \"No operations can be performed\" of \
         §III.1.8.1.4. The state carries no mark for such a value, so ldarg does not say that it \
         pushes one. The judgment method-marks states it, in its clause \
         `method-marks.loadsArgument0`, and the function `itemIsUninitThis` of \
         `Codicil/Method/Marks.lean` gives the mark for the rules that read it. Where a whole \
         method is followed, `Codicil/Method/Joined.lean` gives those rules the answer of that \
         function, in the record `Facts` of `Codicil/Instr.lean`."
      , "The type of argument 0 in a virtual method of a value type is not settled: §I.8.6.1.5 \
         and §I.8.9.7 contradict §II.13.3 and the informative §I.12.1.6.2.4. The rule reads the type from its input, so \
         no outcome is reported as resting on it. Finding F-102." ])
  , ("ldarga",
      [ "Whether an uninitialized this may be used here is not settled (finding F-104). The \
         working choice follows the words \"No operations can be performed\" of \
         §III.1.8.1.4. The state carries no mark for such a value: the rule takes the mark as an \
         input. " ++ keptOfThis "whether argument 0 is one" "argument0IsUninitThis"
      , "The type of argument 0 in a virtual method of a value type is not settled: §I.8.6.1.5 \
         and §I.8.9.7 contradict §II.13.3 and the informative §I.12.1.6.2.4. The rule reads the type from its input, so \
         no outcome is reported as resting on it. Finding F-102." ])
  , ("starg",
      [ "Whether an uninitialized this may be used here is not settled (findings F-108 and F-110). The \
         working choice follows the words \"No operations can be performed\" of \
         §III.1.8.1.4. The state carries no mark for such a value: the rule takes two marks as inputs, \
         one for argument 0 and one for the value stored. The judgment method-marks states them, in \
         the functions `argument0IsUninitThis` and `itemIsUninitThis` of `Codicil/Method/Marks.lean`. \
         Where a whole method is followed, `Codicil/Method/Joined.lean` gives the rule the answers \
         of those functions, in the record `Facts` of `Codicil/Instr.lean`."
      , "The type of argument 0 in a virtual method of a value type is not settled: §I.8.6.1.5 \
         and §I.8.9.7 contradict §II.13.3 and the informative §I.12.1.6.2.4. The rule reads the type from its input, so \
         no outcome is reported as resting on it. Finding F-102."
      , "The working choice of finding F-109, that a store starg's Correctness paragraph \
         does not name is invalid, is also that of finding F-001 on the parallel sentences for \
         call and callvirt. The two are to be ruled on together."
      , "Whether a generic parameter may be constrained to a type that is not its own \
         verification type, such as unsigned int32, is not settled (§II.9.11). Where it may, \
         the other reading of finding F-031 accepts a store that the rule rejects." ])
  , ("ldstr",
      [ "Which tokens are valid string literal tokens is an input. That a token with \
         offset 0 is not one is a choice about that input. Finding F-119." ])
  , ("dup",
      [ "Whether an uninitialized this may be used here is not settled (finding F-117). The \
         working choice follows the words \"No operations can be performed\" of \
         §III.1.8.1.4. The state carries no mark for such a value: the rule takes the mark as an \
         input. " ++ itemKept ])
  , ("pop",
      [ "Whether an uninitialized this may be used here is not settled (finding F-117). The \
         working choice follows the words \"No operations can be performed\" of \
         §III.1.8.1.4. The state carries no mark for such a value: the rule takes the mark as an \
         input. " ++ itemKept ])
  , ("leave",
      [ "The descriptions of endfilter and endfinally say that it is not valid to execute a \
         leave within a filter, a fault handler or a finally handler. The rule follows \
         §I.12.4.2.8.2.8 alone and accepts such a leave when its target is within the same \
         region. Finding F-020."
      , delegateOpenPoint
      , "Finding F-005 says that its readings of \"disjoint\" agree on every exception table \
         that §I.12.4.2.7 allows. That is argued in the finding and is not proved in the \
         library. The rule does not check the table against §I.12.4.2.7. The judgment on control \
         flow in a whole method does, in its clause `method-flow.pairAllowed` and the clauses \
         beside it." ])
  , ("call", callOpenPoints ++
      [ "Table II.2 marks a call of an instance method of an interface as invalid, and the augments \
         document allows such methods to have bodies without amending the table. The rule follows the \
         table. Finding F-271."
      , "Whether the this pointer is the result of ldarg 0, and whether the body stores to \
         argument 0 or takes its address, are inputs. The judgment method-marks states them, in \
         the functions `receiverIsArgument0` and `writesArgument0` of `Codicil/Method/Marks.lean`. \
         Where a whole method is followed, `Codicil/Method/Joined.lean` gives the rule the \
         answers of those functions, in the records `Facts` and `Method` of `Codicil/Instr.lean`. \
         That the condition does not bind a managed pointer to a value type is finding F-269." ])
  , ("callvirt", callOpenPoints ++
      [ "Partition II says that callvirt shall not be used with unboxed value types. The \
         rule does not forbid a method that a value type declares, with constrained. or without \
         it; what is compared after constrained. is finding F-013. Finding F-018."
      , "§I.12.4.1.3 says that the method token shall refer to a virtual method on a class \
         that is a direct ancestor of the class of the first argument. The rule does not \
         require the method to be virtual. Nor does it after constrained., where §III.2.1 speaks \
         of virtual methods. Finding F-019." ])
  , ("ldind",
      [ "The Correctness paragraph of §III.3.42 asks that ldind be used in a manner \
         consistent with the type of the pointer. The rule states no such condition of \
         validity. Both authors' drafts do. Finding F-027."
      , widthPoint "F-027"
      , "The Description asks that the address be aligned for the type. The state the rule \
         reads records no alignment, and no clause states the requirement." ])
  , ("add", numericOpenPoints)
  , ("sub", numericOpenPoints)
  , ("mul", numericOpenPoints)
  , ("and", numericOpenPoints)
  , ("or", numericOpenPoints)
  , ("xor", numericOpenPoints)
  , ("shl", numericOpenPoints)
  , ("ceq", numericOpenPoints)
  , ("conv", numericOpenPoints)
  , ("box", [objectMarkPoint "F-140"])
  , ("initobj", [widthPoint "F-144"])
  , ("isinst", [objectMarkPoint "F-140"])
  , ("ldflda", [objectMarkPoint "F-154", boxedParameterPoint, familyAccessPoint])
  , ("stfld",
      [ objectMarkPoint "F-159"
      , boxedParameterPoint
      , familyAccessPoint
      , "Whether a store to an init-only field outside the initializer is invalid, unverifiable or \
         accepted is not settled (finding F-161). The rule makes it invalid for a static and for an \
         instance field. A write to such a field through its address is not tested."
      , "The working choice of finding F-160, that a value which does not suit the field is \
         invalid, is to be settled with those of findings F-109, F-021 and F-001." ])
  , ("ldobj", [widthPoint "F-144"])
  , ("stind", [objectMarkPoint "F-140", widthPoint "F-144"])
  , ("newobj",
      [ objectMarkPoint "F-140"
          (keptOfThis "whether an argument is one" "argumentIsUninitThis")
      , "Whether newobj of a constructor of an abstract class is invalid, or is accepted and throws \
         an exception, is not settled (finding F-165). That the rule rejects it rests on convention \
         C-3. That the rejection is invalid rests on the words \"shall not be instantiated\"."
      , "Whether ldftn of a virtual instance method may make a delegate is not settled (finding \
         F-167): item 1 of the conditions excludes it, and item 6 supposes it. A static virtual \
         method passes item 1. The working choice rests on \
         convention C-3."
      , "Delegate-assignable-to is defined with the directions that §II.14.6.1 prints. Whether they \
         are the ones that are meant is finding F-052."
      , "Whether a delegate can be made verifiably for an instance method of a value type is not \
         settled (finding F-176). Where the this signature of the method is a managed pointer, the \
         rule accepts no target. The this signature is an input. For a virtual method of a value \
         type the sources contradict each other on whether it is a managed pointer or the boxed \
         type (finding F-102 for the loads and stores, and F-268 for the calls), and with the \
         boxed type the rule accepts a boxed value after dup; ldvirtftn."
      , "The instructions before newobj, what the function token names, and where the branches of \
         the method go are inputs, which no judgment of the library supplies. Where a whole method \
         is followed (`Codicil/Method/Joined.lean`), the rule is given that there is no sequence: \
         each sequence contains ldftn or ldvirtftn, which are not in the first slice." ])
  , ("stelem", [objectMarkPoint "F-140"])
  , ("ldtoken",
      [ "Whether a token may name a literal field is not settled (finding F-175). The rule accepts \
         one, and does not read whether the field is literal." ])
  , ("br", [ delegateOpenPoint ])
  , ("brfalse", equalityOpenPoints)
  , ("brtrue",
      [ "Which types the operand may have is not settled, and is a question for the maintainer \
         (finding F-204). §III.3.18 names native int and O. The rule also takes an int32, which \
         §III.3.5 needs. An int64 and a managed pointer, which §III.3.17 names for brfalse, are \
         invalid by convention C-2." ] ++ equalityOpenPoints)
  , ("beq", equalityOpenPoints)
  , ("bne.un", equalityOpenPoints)
  , ("bge", orderingOpenPoints)
  , ("bge.un", orderingOpenPoints)
  , ("bgt", orderingOpenPoints)
  , ("bgt.un", orderingOpenPoints)
  , ("ble", orderingOpenPoints)
  , ("ble.un", orderingOpenPoints)
  , ("blt", orderingOpenPoints)
  , ("blt.un", orderingOpenPoints)
  , ("switch", orderingOpenPoints)
  , ("throw", [ uninitThisOpenPoint ])
  , ("ret",
      [ "Whether a managed pointer or a byref-like value may be returned verifiably is not \
         settled: two passages of the standard speak against it, and others for it. The rule makes \
         the instruction unverifiable. Finding F-210."
      , "The rule does not say that this of a value type does not escape through the value \
         returned, which the augments document asks of a module that opts in. No judgment states \
         it either: the judgment method-marks keeps nothing of where a managed pointer came from \
         (finding F-340). Finding F-213."
      , "Whether a value of the wrong type is invalid or only unverifiable is to be ruled on with \
         the parallel questions for call, stloc and starg. Finding F-209."
      , "Whether, in a constructor, another constructor has been called on this is an input of the \
         rule. " ++ keptOfThis "whether one is still owed" "constructorPending"
      , uninitThisOpenPoint ])
  , ("rethrow",
      [ "A rethrow in a filter within a catch handler is invalid by convention C-3, and that is \
         to be ruled on. Finding F-061." ])
  , ("endfilter",
      [ "§III.3.34 asks more of a filter than this rule states: that it end with an endfilter, \
         and that it hold no try block. These are conditions on the method and its exception \
         table. The judgment on control flow in a whole method states them, in its clauses \
         `method-flow.filterEndsWithEndfilter` and `method-flow.pairAllowed`." ]) ]

/-- Every list of open points is for a family that exists. -/
theorem open_points_name_families :
    (openPoints.all fun np => families.any fun f => f.name == np.1) = true := by
  decide

/-! ## Everything that cites the sources

The augments document amends sections of the standard. Whatever cites a section
has to take account of an amendment to it: a family's rule, a group of shared
clauses, a shared definition, and a judgment on a whole method. Each of
them is listed here with the places it cites. The checks below are proved for
each of them in turn. -/

/-- The shared definitions written so far, in parts: the operand type tables, with the
definitions the numeric instructions share; the definitions of each module of `Codicil/Types/`
and of `Codicil/Exceptions/`; the one the loads and stores share; the forms of `conv`; those of the
instructions on objects and addresses, with delegate-assignable-to; what the branches share and `ret`
adds; which prefixes may stand where; what the calls share and each of the two adds;
the laws of the merge as a method is followed; and those of each of the two judgments on a whole
method. The checks below are proved part by part. -/
def definitionParts : List (List Definition) :=
  [ Numeric.numericStated.map Stated.toDefinition
  , Objects.objectsStated.map Stated.toDefinition
  , Newobj.newobjStated.map Stated.toDefinition
  , Types.typesStated.map Stated.toDefinition
  , Types.functionsStated.map Stated.toDefinition
  , Types.relationsStated.map Stated.toDefinition
  , Types.mergeStated.map Stated.toDefinition
  , Types.lawsStated.map Stated.toDefinition
  , Types.Decide.decideStated.map Stated.toDefinition
  , Types.Decide.apartStated.map Stated.toDefinition
  , Exceptions.tableStated.map Stated.toDefinition
  , Exceptions.regionsStated.map Stated.toDefinition
  , Exceptions.wellFormedStated.map Stated.toDefinition
  , Exceptions.flowStated.map Stated.toDefinition
  , LoadsStores.loadsStoresStated.map Stated.toDefinition
  , Conv.convStated.map Stated.toDefinition
  , Branches.branchesStated.map Stated.toDefinition
  , Ret.retStated.map Stated.toDefinition
  , Prefixes.prefixesStated.map Stated.toDefinition
  , Calls.callsStated.map Stated.toDefinition
  , Call.callStated.map Stated.toDefinition
  , Callvirt.callvirtStated.map Stated.toDefinition
  , Method.storedStated.map Stated.toDefinition
  , Method.ordersStated.map Stated.toDefinition
  , Method.Flow.flowStated.map Stated.toDefinition
  , Method.Marks.marksStated.map Stated.toDefinition ]

/-- The shared definitions written so far. -/
def definitions : List Definition := definitionParts.flatten

/-- Every finding that a shared definition says it depends on is a finding of the
library. Proved for the definitions of each part. -/
theorem definition_findings_listed :
    (definitions.all fun d => d.findings.all fun n => findingNumbers.contains n) = true := by
  refine all_flatten_of definitionParts _ fun part h => ?_
  simp only [definitionParts, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- What kind of thing cites the sources. -/
inductive CitingKind where
  | family | group | judgment | definition
  deriving DecidableEq, Repr

/-- Something that cites the sources, with the places it cites. -/
structure Citing where
  kind : CitingKind
  name : String
  places : List Place

/-- The places the clauses cite. -/
def placesOf {C F : Type} [Clauses C F] (cs : List C) : List Place :=
  cs.flatMap fun c =>
    (Clauses.info c).sources.filterMap fun
      | .text place => some place
      | .finding _ => none

/-- Is the clause one of a shared group, stated on a family's line? Its places
are then counted once, under the group. -/
def Clause.ofGroup : Clause → Bool
  | .call (.calls _) | .callvirt (.calls _) => true
  | _ => false

/-- A shared definition, as something that cites the sources. -/
def Definition.citing (d : Definition) : Citing :=
  { kind := .definition, name := d.name, places := d.cites }

/-- The families, the groups of shared clauses and the two judgments on a whole method, as things that
cite the sources. A family is counted with the section that describes it and the places
its own clauses cite, and a judgment with the places that the clauses of its four trees cite. -/
def citingRules : List Citing :=
  (families.map fun f =>
    { kind := .family, name := f.name
      places := f.describedIn :: placesOf (f.shape.clauses.filter fun c => !c.ofGroup) })
  ++ [ { kind := .group, name := "prefixes", places := placesOf (Clauses.all (C := Prefixes.Clause)) }
     , { kind := .group, name := "calls", places := placesOf (Clauses.all (C := Calls.Clause)) }
     , { kind := .judgment, name := Method.Flow.judgment.name
         places := placesOf Method.Flow.judgment.clauses }
     , { kind := .judgment, name := Method.Marks.judgment.name
         places := placesOf Method.Marks.judgment.clauses } ]

/-- Everything that cites the sources: the families, the groups of shared clauses, the two judgments on
a whole method and the shared definitions. -/
def citing : List Citing := citingRules ++ definitions.map Definition.citing

/-- A property of everything that cites the sources holds if it holds of each
family and group, and of the definitions of each part. -/
theorem citing_all_of (p : Citing → Bool) (hr : citingRules.all p = true)
    (hd : ∀ part, part ∈ definitionParts → part.all (fun d => p d.citing) = true) :
    citing.all p = true := by
  simp only [citing, List.all_append, Bool.and_eq_true, List.all_map]
  exact ⟨hr, all_flatten_of definitionParts (fun d => p d.citing) hd⟩

/-- Something among the families and groups has a property. -/
theorem citing_any_of_rule {p : Citing → Bool} (h : citingRules.any p = true) :
    citing.any p = true := by
  simp only [citing, List.any_append, Bool.or_eq_true]
  exact .inl h

/-- Something among the definitions of one part has a property. The part alone is looked through. -/
theorem citing_any_of_part {p : Citing → Bool} {part : List Definition} (hp : part ∈ definitionParts)
    (h : part.any (fun d => p d.citing) = true) : citing.any p = true := by
  simp only [citing, List.any_append, Bool.or_eq_true, List.any_map]
  obtain ⟨d, hd, e⟩ := List.any_eq_true.1 h
  exact .inr (List.any_eq_true.2 ⟨d, List.mem_flatten.2 ⟨part, hp, hd⟩, e⟩)

/-- Looking for something that cites the sources, among the families and groups and then
part by part among the definitions, is looking through all of them. A check that uses this
form looks through no list longer than one part. -/
theorem citing_any_eq (p : Citing → Bool) :
    citing.any p
      = (citingRules.any p || definitionParts.any fun part => part.any fun d => p d.citing) := by
  simp only [citing, definitions, List.any_append, List.any_map, List.any_flatten]
  rfl

/-- The names of the things that cite the sources: those of the families and groups, and
those of the definitions of each part. -/
def citingNameParts : List (List String) :=
  citingRules.map (·.name) :: definitionParts.map fun part => part.map fun d => d.citing.name

theorem citing_names_eq : citing.map (·.name) = citingNameParts.flatten := by
  simp only [citing, definitions, citingNameParts, List.map_append, List.map_map,
    List.map_flatten, List.flatten_cons, Function.comp_def]

/-- The sections of the standard it cites. -/
def Citing.sections (u : Citing) : List (Partition × List Nat) :=
  u.places.filterMap fun
    | .standard p sect _ => some (p, sect)
    | _ => none

/-- Does it cite the heading of the augments document? -/
def Citing.citesAugment (u : Citing) (a : Augment) : Bool :=
  u.places.any fun
    | .augment area heading _ _ => area == a.area && heading == a.title
    | .augmentHeading area heading => area == a.area && heading == a.title
    | .standard _ _ _ => false

/-- Does the heading amend a section it cites, a section within one, or a
section containing one? -/
def Citing.touchedBy (u : Citing) (a : Augment) : Bool :=
  a.amends.any fun x => u.sections.any fun (p, sect) => x.touches p sect

/-- A recorded reason why something cites a section that the augments document
amends, without citing the amendment. -/
structure AugmentNote where
  /-- The name of the family, group, judgment or definition. -/
  name : String
  /-- The line of the heading, as in `Codicil.augments`. -/
  line : Nat
  reason : String

/-- The same note for each of several names. -/
def notesFor (line : Nat) (reason : String) (names : List String) : List AugmentNote :=
  names.map fun name => { name, line, reason }

/-- The notes for the definitions under `Codicil/Types/`, and for the two under
`Codicil/Method/` that cite a section the augments document touches (one within §I.8.7,
one within §II.22), one list for each heading.
Most of these definitions cite §I.8.7 or a section within it, which three headings of
the augments document amend. Each definition a heading touches is named, so that a
new definition is not covered without being looked at. -/
def typeAugmentNotes : List (List AugmentNote) :=
  [ notesFor 892
      "The text under this heading adds a relation, covariant-return-compatible-with, \
        that governs the overriding of methods. It changes no rule of the relations of \
        §I.8.7.1, and no definition under `Codicil/Types/` uses the new relation, which \
        the library does not define."
      [ "Codicil.Types.Ty"
      , "Codicil.Types.ArityOk"
      , "Codicil.Types.Reading"
      , "Codicil.Types.Underlying"
      , "Codicil.Types.Reduced"
      , "Codicil.Types.Pointee"
      , "Codicil.Types.Verification"
      , "Codicil.Types.Intermediate"
      , "Codicil.Types.DirectBase"
      , "Codicil.Types.Interfaces"
      , "Codicil.Types.Reference"
      , "Codicil.Types.Assignable"
      , "Codicil.Types.Verifier"
      , "Codicil.Types.certificate_iff"
      , "Codicil.Types.Closest"
      , "Codicil.Types.compatible_refl"
      , "Codicil.Types.verifier_refl"
      , "Codicil.Types.unmanaged_loaded_as"
      , "Codicil.Types.unmanaged_byref_verification"
      , "Codicil.Types.verifier_working_of_other"
      , "Codicil.Types.vector_not_compatible_general"
      , "Codicil.Types.controlled_assignable_differs"
      , "Codicil.Types.Vectors.array_not_least"
      , "Codicil.Types.region_list"
      , "Codicil.Types.Decide.decide"
      , "Codicil.Types.Decide.Universe.judge"
      , "Codicil.Types.Decide.Local.answer"
      , "Codicil.Types.Decide.Local.test"
      , "Codicil.Types.Decide.Universe.UniverseCloses"
      , "Codicil.Types.Decide.Universe.Suffices"
      , "Codicil.Types.Decide.Universe.GoalsClose"
      , "Codicil.Types.Decide.Universe.UpsFlat"
      , "Codicil.Types.Decide.Local.Adequate"
      , "Codicil.Types.Decide.Local.conclusive"
      , "Codicil.Types.Decide.verifierApart"
      , "Codicil.Types.Decide.Apart.region_all"
      , "Codicil.Types.Decide.Apart.Rows" ]
  , notesFor 955
      "The text under this heading changes item iv of the list on determining a type \
        from a signature: only whether a calling convention is managed or unmanaged is \
        part of a function pointer type. The model of method signature types \
        (`Codicil.Types.Ty`) and the rules of compatible-with \
        (`Codicil.Types.Compatible`, finding F-044) cite it. This definition takes method \
        signature types as that model gives them, and the text changes nothing else that \
        §I.8.7 defines."
      [ "Codicil.Types.ArityOk"
      , "Codicil.Types.Reading"
      , "Codicil.Types.Underlying"
      , "Codicil.Types.Reduced"
      , "Codicil.Types.Pointee"
      , "Codicil.Types.Verification"
      , "Codicil.Types.Intermediate"
      , "Codicil.Types.DirectBase"
      , "Codicil.Types.Interfaces"
      , "Codicil.Types.Reference"
      , "Codicil.Types.Location"
      , "Codicil.Types.Assignable"
      , "Codicil.Types.Verifier"
      , "Codicil.Types.certificate_iff"
      , "Codicil.Types.Closest"
      , "Codicil.Types.compatible_refl"
      , "Codicil.Types.location_refl"
      , "Codicil.Types.location_not_refl_controlledAsOrdinary"
      , "Codicil.Types.assignable_refl"
      , "Codicil.Types.verifier_refl"
      , "Codicil.Types.int32_native_both"
      , "Codicil.Method.merge_int32_native"
      , "Codicil.Types.unmanaged_native_both"
      , "Codicil.Types.unmanaged_loaded_as"
      , "Codicil.Types.unmanaged_byref_verification"
      , "Codicil.Types.unmanaged_byref_pointer"
      , "Codicil.Types.verifier_working_of_other"
      , "Codicil.Types.vector_not_compatible_general"
      , "Codicil.Types.controlled_assignable_differs"
      , "Codicil.Types.Vectors.array_not_least"
      , "Codicil.Types.region_list"
      , "Codicil.Types.Decide.decide"
      , "Codicil.Types.Decide.Universe.judge"
      , "Codicil.Types.Decide.Local.answer"
      , "Codicil.Types.Decide.Local.test"
      , "Codicil.Types.Decide.Universe.UniverseCloses"
      , "Codicil.Types.Decide.Universe.Suffices"
      , "Codicil.Types.Decide.Universe.GoalsClose"
      , "Codicil.Types.Decide.Universe.UpsFlat"
      , "Codicil.Types.Decide.Local.Adequate"
      , "Codicil.Types.Decide.Local.conclusive"
      , "Codicil.Types.Decide.verifierApart"
      , "Codicil.Types.Decide.Apart.region_all"
      , "Codicil.Types.Decide.Apart.Rows" ]
  , notesFor 1019
      "The text under this heading changes only the section from which the byref \
        constraint is referenced, in the list on determining a type from a signature. It \
        changes no definition of §I.8.7."
      [ "Codicil.Types.ArityOk"
      , "Codicil.Types.Reading"
      , "Codicil.Types.Underlying"
      , "Codicil.Types.Reduced"
      , "Codicil.Types.Pointee"
      , "Codicil.Types.Verification"
      , "Codicil.Types.Intermediate"
      , "Codicil.Types.DirectBase"
      , "Codicil.Types.Interfaces"
      , "Codicil.Types.Reference"
      , "Codicil.Types.Compatible"
      , "Codicil.Types.Location"
      , "Codicil.Types.Assignable"
      , "Codicil.Types.Verifier"
      , "Codicil.Types.certificate_iff"
      , "Codicil.Types.Closest"
      , "Codicil.Types.compatible_refl"
      , "Codicil.Types.location_refl"
      , "Codicil.Types.location_not_refl_controlledAsOrdinary"
      , "Codicil.Types.assignable_refl"
      , "Codicil.Types.verifier_refl"
      , "Codicil.Types.int32_native_both"
      , "Codicil.Method.merge_int32_native"
      , "Codicil.Types.unmanaged_native_both"
      , "Codicil.Types.unmanaged_loaded_as"
      , "Codicil.Types.unmanaged_byref_verification"
      , "Codicil.Types.unmanaged_byref_pointer"
      , "Codicil.Types.verifier_working_of_other"
      , "Codicil.Types.vector_not_compatible_general"
      , "Codicil.Types.controlled_assignable_differs"
      , "Codicil.Types.Vectors.array_not_least"
      , "Codicil.Types.region_list"
      , "Codicil.Types.Decide.decide"
      , "Codicil.Types.Decide.Universe.judge"
      , "Codicil.Types.Decide.Local.answer"
      , "Codicil.Types.Decide.Local.test"
      , "Codicil.Types.Decide.Universe.UniverseCloses"
      , "Codicil.Types.Decide.Universe.Suffices"
      , "Codicil.Types.Decide.Universe.GoalsClose"
      , "Codicil.Types.Decide.Universe.UpsFlat"
      , "Codicil.Types.Decide.Local.Adequate"
      , "Codicil.Types.Decide.Local.conclusive"
      , "Codicil.Types.Decide.verifierApart"
      , "Codicil.Types.Decide.Apart.region_all"
      , "Codicil.Types.Decide.Apart.Rows" ]
  , notesFor 1022
      "The text under this heading adds that an unmanaged pointer type cannot point to a \
        managed pointer. It does not bear on which types are value types or object types."
      [ "Codicil.Types.ValueType"
      , "Codicil.Types.ObjectType" ]
  , notesFor 434
      "For §I.8.9.5 the text changes when a type initializer runs. It does not bear on \
        which types are value types or object types."
      [ "Codicil.Types.ValueType"
      , "Codicil.Types.ObjectType" ]
  , notesFor 1039
      "The text under this heading changes what a managed pointer may point to, and \
        permits a null managed pointer. It does not bear on the verification type or the \
        intermediate type of any type, or on the arithmetic on pointers that §III.1.1.5 \
        lists."
      [ "Codicil.Types.Verification"
      , "Codicil.Types.unmanaged_loaded_as" ]
  , notesFor 358
      "The text under this heading deletes the requirement that the InterfaceImpl table be \
        sorted by its Interface column. It does not bear on what a row of the table may \
        name."
      [ "Codicil.Method.DeclaredClass.needed" ] ]

/-- The notes for the families of loads and stores, one list for each heading. -/
def loadStoreAugmentNotes : List (List AugmentNote) :=
  [ notesFor 846
      "The text under this heading changes the second paragraph of the Description of call, \
        and an item of its list, to cover virtual static methods. The rule cites the sentence \
        that numbers the arguments on the callee side, which the text leaves as it is."
      [ "ldarg", "ldarga", "starg" ]
  , notesFor 892
      "The text under this heading adds a relation, covariant-return-compatible-with, that \
        governs the overriding of methods. The rule cites the definitions of the \
        verification type and the intermediate type, which the text leaves as they are."
      [ "ldarg", "ldarga", "ldloc", "ldloca" ]
  , notesFor 955
      "The text under this heading changes which part of a calling convention belongs to a \
        function pointer type. It does not change the definitions of the verification type \
        and the intermediate type, which the rule cites."
      [ "ldarg", "ldarga", "ldloc", "ldloca" ]
  , notesFor 1019
      "The text under this heading changes only the section from which the byref constraint \
        is referenced. It does not change the definitions of the verification type and the \
        intermediate type, which the rule cites."
      [ "ldarg", "ldarga", "ldloc", "ldloca" ]
  , notesFor 1039
      "The text under this heading changes what a managed pointer may point to by adding \
        addresses past the end of a field, and permits a null managed pointer. It leaves the \
        item the rule cites as it is."
      [ "ldarga", "starg", "ldloca", "stloc" ]
  , notesFor 1163
      "The text deletes what §I.12.3.2.1 says of transient pointers. The rule cites \
        §I.12.3.2 for its item on the local variable array, which the text leaves as it is."
      [ "ldloc", "stloc" ]
  , notesFor 192
      "The text under this heading replaces the diagram of a locals signature, so that a custom \
        modifier may stand in more places. The rule cites the sentence that the signature captures \
        the type of all the local variables, which the text leaves as it is, and takes those types \
        without custom modifiers."
      [ "ldloc" ]
  , notesFor 1224
      "The text under this heading says that implicit argument coercion as defined in \
        §III.1.6 does not match existing practice. It gives one example and no replacement \
        wording, so there is nothing to apply. Findings F-109 and F-112 cite it."
      [ "starg" ] ]

/-- The notes for the numeric families and for the definitions they share, one list for each
heading. -/
def numericAugmentNotes : List (List AugmentNote) :=
  [ notesFor 892
      "The text under this heading adds a relation, covariant-return-compatible-with, that \
        governs the overriding of methods. The definitions of the underlying type, the \
        intermediate type and a reference type, which are what is cited here, stay as they are."
      [ "add", "sub", "mul", "and", "or", "xor", "shl", "ceq", "conv", "Codicil.Numeric.KindOf" ]
  , notesFor 955
      "The text under this heading changes which part of a calling convention belongs to a \
        function pointer type. It does not change the definitions of the underlying type, the \
        intermediate type and a reference type, which are what is cited here."
      [ "add", "sub", "mul", "and", "or", "xor", "shl", "ceq", "conv", "Codicil.Numeric.KindOf" ]
  , notesFor 1019
      "The text under this heading changes only the section from which the byref constraint is \
        referenced. It does not change the definitions of the underlying type, the \
        intermediate type and a reference type, which are what is cited here."
      [ "add", "sub", "mul", "and", "or", "xor", "shl", "ceq", "conv", "Codicil.Numeric.KindOf" ]
  , notesFor 1039
      "The text under this heading changes what a managed pointer may point to, and permits a \
        null managed pointer. A null managed pointer is still a managed pointer. The text \
        leaves the list of basic CLI types (§III.1.1) and what §III.1.1.5 says of arithmetic \
        on pointers as they are."
      [ "add", "sub", "mul", "and", "or", "xor", "shl", "ceq", "Codicil.Numeric.KindOf" ]
  , notesFor 1025
      "The text under this heading changes what §II.14.4.2 says a managed pointer may point to, \
        and permits a null managed pointer. The rule cites the list of arithmetic operations of \
        §II.14.4, which the text leaves as it is."
      [ "add", "sub" ]
  , notesFor 1022
      "The text under this heading adds that an unmanaged pointer type cannot point to a \
        managed pointer. It does not bear on which types are object types."
      [ "Codicil.Numeric.KindOf" ]
  , notesFor 434
      "For §I.8.9.5 the text changes when a type initializer runs. It does not bear on which \
        types are object types."
      [ "Codicil.Numeric.KindOf" ] ]

/-- The notes for the instructions on objects and addresses and for the definitions they share, one
list for each heading. -/
def objectsAugmentNotes : List (List AugmentNote) :=
  [ notesFor 892
      "The text under this heading adds a relation, covariant-return-compatible-with, that \
        governs the overriding of methods. The definitions of §I.8.7 and the relations of \
        §I.8.7.1 that are cited here stay as they are."
      [ "initobj", "ldflda", "ldsfld", "stfld", "ldobj", "newarr", "stelem", "ldind" ]
  , notesFor 955
      "The text under this heading changes which part of a calling convention belongs to a \
        function pointer type, which the library's relations take into account (finding F-044). \
        It does not change the definitions of §I.8.7 that are cited here, nor what is said there \
        of void and of literal fields."
      [ "initobj", "ldflda", "ldsfld", "stfld", "ldobj", "stind", "newarr", "stelem", "ldind" ]
  , notesFor 1019
      "The text under this heading changes only the section from which the byref constraint is \
        referenced. It does not change the definitions of §I.8.7 that are cited here, nor what is \
        said there of void and of literal fields."
      [ "initobj", "ldflda", "ldsfld", "stfld", "ldobj", "stind", "newarr", "stelem", "ldind" ]
  , notesFor 1039
      "The text under this heading changes what a managed pointer may point to, and permits a \
        null managed pointer. It leaves the list of basic CLI types (§III.1.1) as it is, and the \
        item of §III.1.1.5.2 that a managed pointer cannot point to another managed pointer."
      [ "isinst", "ldflda", "newarr", "stelem" ]
  , notesFor 434
      "For §I.8.5.3.2 the text widens which types count as supporting the type of a member with \
        family access, to types that implement it as an interface. What makes a member \
        accessible is input here."
      [ "ldflda", "ldsfld", "stfld", "newobj" ]
  , notesFor 846
      "The text under this heading changes the second paragraph of the Description of call, and an \
        item of its list, to cover virtual static methods. What is cited here is the paragraph on \
        a call to a non-final virtual method on an instance, which the text leaves as it is."
      [ "newobj" ]
  , notesFor 1183
      "The text under this heading adds a way to lay out a type. What is cited here of §II.10.1 is \
        the sentence on the attribute abstract, which the text leaves as it is."
      [ "newobj" ]
  , notesFor 1224
      "The text under this heading says that implicit argument coercion as defined in §III.1.6 \
        does not match existing practice. It gives one example, on how an int32 is widened to a \
        native unsigned int, and no replacement wording, so there is nothing to apply. The table \
        of §III.1.6 is transcribed as printed, with the example beside it."
      [ "stfld", "newobj", "Codicil.Newobj.DelegateType" ]
  , notesFor 1228
      "The text under this heading replaces a note of §III.4.28 on init-only fields. What is cited \
        here of that section is what it says of the type of obj."
      [ "Codicil.Objects.Holder" ]
  , notesFor 1169
      "The text under this heading replaces what §III.4.21 says of zero-based, one-dimensional \
        arrays. What is cited here is what that section asks of the arguments."
      [ "Codicil.Newobj.DelegateType" ]
  , notesFor 78
      "The text under this heading changes how the definition of a generic type is encoded in the \
        grammars of Type and TypeSpec, and says that at least one type argument follows. What is \
        cited here is which types the grammar of §II.23.2.14 has a production for, which the text \
        leaves as it is."
      [ "box", "initobj", "isinst", "ldobj", "newarr" ]
  , notesFor 192
      "The text under this heading changes where custom modifiers stand in the signature grammars. \
        What is cited here is which types the grammar of §II.23.2.14 has a production for, which \
        the text leaves as it is."
      [ "box", "initobj", "isinst", "ldobj", "newarr" ]
  , notesFor 1183
      "The text under this heading adds a way to lay out a type. What is cited here of §II.10.1 is \
        its section on generic parameters, §II.10.1.7, which the text leaves as it is."
      [ "box", "newarr" ]
  , notesFor 1011
      "The text under this heading adds the byref constraint to the list of location constraints. \
        What is cited here of §I.8.6.1.2 is the item on the literal constraint, which the text \
        leaves as it is."
      [ "ldtoken" ] ]

/-- The notes for the branches and the other transfers of control, one list for each heading. -/
def branchAugmentNotes : List (List AugmentNote) :=
  [ notesFor 434
      "In §III.2.1 the text under this heading extends the paragraph on the boxing that the \
        constrained. prefix does. The rule cites the opening paragraph of §III.2, on branches to \
        what follows a prefix, which the text leaves as it is."
      [ "br", "brfalse", "brtrue", "beq", "bge", "bge.un", "bgt", "bgt.un", "ble", "ble.un", "blt"
      , "blt.un", "bne.un", "switch", "leave" ]
  , notesFor 802
      "The text under this heading permits the constrained. prefix on call and ldftn. The rule \
        cites the opening paragraph of §III.2, on branches to what follows a prefix, which holds \
        for every prefix and which the text leaves as it is."
      [ "br", "brfalse", "brtrue", "beq", "bge", "bge.un", "bgt", "bgt.un", "ble", "ble.un", "blt"
      , "blt.un", "bne.un", "switch", "leave" ]
  , notesFor 1078
      "The text under this heading adds a case to what a call with the constrained. prefix does \
        when it runs. The rule cites the opening paragraph of §III.2, on branches to what follows \
        a prefix, which the text leaves as it is."
      [ "br", "brfalse", "brtrue", "beq", "bge", "bge.un", "bgt", "bgt.un", "ble", "ble.un", "blt"
      , "blt.un", "bne.un", "switch", "leave" ]
  , notesFor 1169
      "The text under this heading replaces the note in §III.4.21 on creating zero-based, \
        one-dimensional arrays with newobj. The rule cites the verification rules for creating a \
        delegate, which the text leaves as they are."
      [ "br", "brfalse", "brtrue", "beq", "bge", "bge.un", "bgt", "bgt.un", "ble", "ble.un", "blt"
      , "blt.un", "bne.un", "switch", "leave" ]
  , notesFor 892
      "The text under this heading adds a relation, covariant-return-compatible-with, that \
        governs the overriding of methods. The definitions of the underlying type, the \
        intermediate type and a reference type, which are what is cited here, stay as they are."
      [ "brfalse", "brtrue", "beq", "bge", "bge.un", "bgt", "bgt.un", "ble", "ble.un", "blt"
      , "blt.un", "bne.un", "switch", "throw", "endfilter" ]
  , notesFor 955
      "The text under this heading changes which part of a calling convention belongs to a \
        function pointer type. It does not change the definitions of the underlying type, the \
        intermediate type and a reference type, which are what is cited here."
      [ "brfalse", "brtrue", "beq", "bge", "bge.un", "bgt", "bgt.un", "ble", "ble.un", "blt"
      , "blt.un", "bne.un", "switch", "throw", "endfilter" ]
  , notesFor 1019
      "The text under this heading changes only the section from which the byref constraint is \
        referenced. It does not change the definitions of the underlying type, the \
        intermediate type and a reference type, which are what is cited here."
      [ "brfalse", "brtrue", "beq", "bge", "bge.un", "bgt", "bgt.un", "ble", "ble.un", "blt"
      , "blt.un", "bne.un", "switch", "throw", "endfilter" ]
  , notesFor 1039
      "The text under this heading changes what a managed pointer may point to, and permits a \
        null managed pointer. A null managed pointer is still a managed pointer. The text \
        leaves the list of basic CLI types (§III.1.1) as it is."
      [ "brfalse", "brtrue", "beq", "bge", "bge.un", "bgt", "bgt.un", "ble", "ble.un", "blt"
      , "blt.un", "bne.un", "switch", "throw", "endfilter" ]
  , notesFor 1183
      "The text under this heading adds a kind of layout for types, and changes §II.10.1 for the \
        attribute that names it. It does not bear on the constraints of a generic parameter \
        (§II.10.1.7), which are what is cited here."
      [ "ret" ] ]

/-- The notes for the rule on the list of prefixes, for the calls and for the definitions they share,
one list for each heading. -/
def callAugmentNotes : List (List AugmentNote) :=
  [ notesFor 434
      "In §III.2.1 the text under this heading extends the paragraph on the case where ptr, the \
        managed pointer operand of constrained., is boxed. It changes nothing about which \
        instruction a prefix may precede, about how prefixes combine, or about the operands of a \
        prefix."
      [ "prefixes", "Codicil.Prefixes.MayPrecede", "Codicil.Prefixes.Together"
      , "Codicil.Prefixes.record" ]
  , notesFor 434
      "For §III.4.2 the text under this heading adds two exceptions that callvirt may throw when it \
        runs, and in §III.2.1 it extends the paragraph on the case where ptr is boxed. It changes no \
        condition under Correctness or Verifiability, and nothing about what is taken from the stack or \
        pushed."
      [ "Codicil.Calls.Pops", "Codicil.Calls.ThisCorrect", "Codicil.Calls.Pushed" ]
  , notesFor 434
      "In §III.2.1 the text under this heading extends the case in which a value type is boxed to a \
        method whose implementation an interface provides. What is compared after constrained. is \
        the boxed form of the value type in that case as in the others."
      [ "Codicil.Callvirt.Compared" ]
  , notesFor 771
      "The text under this heading replaces the first paragraph of §II.15.2, on static methods. What \
        is cited here is the paragraph on instance methods and the type of this, which the text \
        leaves as it is."
      [ "calls", "Codicil.Calls.ThisSig" ]
  , notesFor 802
      "The text under this heading permits constrained. on call and ldftn. What is cited here is the \
        opening paragraph of §III.2, on what follows a prefix, and that the operand of constrained. \
        is a valid token, both of which the text leaves as they are."
      [ "Codicil.Prefixes.Together", "Codicil.Prefixes.record" ]
  , notesFor 846
      "The text under this heading changes the second paragraph of the Description of call, and an \
        item of its list, to cover virtual static methods. What is cited here is what the section \
        says of the operands, of this, of the verification of a call and of its result, which the \
        text leaves as it is."
      [ "calls", "Codicil.Calls.ThisSig", "Codicil.Calls.Pops", "Codicil.Calls.ThisCorrect"
      , "Codicil.Calls.Pushed", "Codicil.Call.Bound" ]
  , notesFor 955
      "The text under this heading changes which part of a calling convention belongs to a function \
        pointer type, which the library's relations take into account (finding F-044). It does not \
        change the relations of §I.8.7.2 and §I.8.7.3, which are what is cited here."
      [ "calls", "callvirt" ]
  , notesFor 1019
      "The text under this heading changes only the section from which the byref constraint is \
        referenced. It does not change the relations of §I.8.7.2 and §I.8.7.3, which are what is \
        cited here."
      [ "calls", "callvirt" ]
  , notesFor 1039
      "The text under this heading changes what a managed pointer may point to, and permits a null \
        managed pointer. It leaves the list of basic CLI types (§III.1.1) as it is."
      [ "calls" ]
  , notesFor 1078
      "The text under this heading adds a case to what a call with the constrained. prefix does when \
        it runs. It changes nothing about which instruction a prefix may precede, about how prefixes \
        combine, about the operands of a prefix, or about what the stack holds."
      [ "prefixes", "calls", "Codicil.Prefixes.MayPrecede", "Codicil.Prefixes.Together"
      , "Codicil.Prefixes.record" ]
  , notesFor 1078
      "The text under this heading adds an exception that is thrown when the program runs, where \
        thisType is byref-like and does not implement the method. It states no condition of \
        verification, and what is compared with the class of the method stays the same."
      [ "Codicil.Callvirt.Compared" ]
  , notesFor 1224
      "The text under this heading says that implicit argument coercion as defined in §III.1.6 does \
        not match existing practice. It gives one example and no replacement wording, so there is \
        nothing to apply. The doubt it casts on §III.1.6 is recorded in finding F-001."
      [ "calls" ] ]

/-- The notes for the judgment on control flow in a whole method and for the definitions it states, one
list for each heading and reason. -/
def methodFlowAugmentNotes : List (List AugmentNote) :=
  [ notesFor 434
      "In §III.2.1 the text under this heading extends the paragraph on the boxing that the \
        constrained. prefix does, and for §I.8.9.5 it changes when a type initializer runs. What is \
        cited here is the opening paragraph of §III.2, on branches to what follows a prefix, and the \
        note of §I.8.9 on which types are object types, both of which the text leaves as they are."
      [ "method-flow" ]
  , notesFor 802
      "The text under this heading permits the constrained. prefix on call and ldftn. What is cited \
        here is the opening paragraph of §III.2, on branches to what follows a prefix, which holds \
        for every prefix and which the text leaves as it is."
      [ "method-flow" ]
  , notesFor 1022
      "The text under this heading adds that an unmanaged pointer type cannot point to a managed \
        pointer. It does not bear on which types are object types."
      [ "method-flow", "Codicil.Method.Flow.CatchTypesSuit" ]
  , notesFor 1039
      "The text under this heading changes what a managed pointer may point to, and permits a null \
        managed pointer. A null managed pointer is still a managed pointer. The text leaves the list \
        of basic CLI types (§III.1.1) as it is."
      [ "method-flow", "Codicil.Method.Flow.SlotKindOf" ]
  , notesFor 1078
      "The text under this heading adds a case to what a call with the constrained. prefix does when \
        it runs. What is cited here is the opening paragraph of §III.2, on branches to what follows a \
        prefix, which the text leaves as it is."
      [ "method-flow" ]
  , notesFor 434
      "For §I.8.9.5 the text changes when a type initializer runs. It does not bear on which types \
        are object types."
      [ "Codicil.Method.Flow.CatchTypesSuit" ]
  , notesFor 892
      "The text under this heading adds a relation, covariant-return-compatible-with, that governs \
        the overriding of methods. The definition of the intermediate type, which is what is cited \
        here, stays as it is."
      [ "Codicil.Method.Flow.SlotKindOf" ] ]

/-- The notes for the judgment on what is kept of `this` and for the definitions it states, one list for
each heading and reason. -/
def methodMarksAugmentNotes : List (List AugmentNote) :=
  [ notesFor 846
      "The text under this heading changes the second paragraph of the Description of call, and the \
        second item of its list, to cover virtual static methods. What is cited here is what the \
        section says of the this pointer and of the verification of a call, which the text leaves as \
        it is."
      [ "method-marks", "Codicil.Method.Marks.Tracked", "Codicil.Method.Marks.Constructs"
      , "Codicil.Method.Marks.AfterInstruction", "Codicil.Method.Marks.Combined"
      , "Codicil.Method.Marks.ReceiverIsArgument0", "Codicil.Method.Marks.ArgumentIsUninitThis"
      , "Codicil.Method.Marks.WritesArgument0" ]
  , notesFor 1169
      "The text under this heading replaces the note in §III.4.21 on creating zero-based, \
        one-dimensional arrays with newobj. What is cited here is what that section says of the \
        object that a constructor is called on, which the text leaves as it is."
      [ "method-marks", "Codicil.Method.Marks.ArgumentIsUninitThis" ] ]

/-- The notes, in parts. A check looks through the parts one by one, so that its cost does not grow
with the length of one list. -/
def augmentNoteParts : List (List AugmentNote) :=
  typeAugmentNotes ++ loadStoreAugmentNotes ++ numericAugmentNotes
    ++ objectsAugmentNotes ++ branchAugmentNotes ++ callAugmentNotes ++ methodFlowAugmentNotes
    ++ methodMarksAugmentNotes

/-- Every note. -/
def augmentNotes : List AugmentNote := augmentNoteParts.flatten

/-- The headings that touch a section it cites, and that it neither cites nor
has a note for. By line. -/
def Citing.overlooked (u : Citing) : List Nat :=
  (augments.filter fun a =>
    u.touchedBy a && !u.citesAugment a
      && !(augmentNoteParts.any fun part => part.any fun n => n.name == u.name && n.line == a.line)).map
        (·.line)

/-- `Citing.overlooked` looks for a note among all of them. -/
theorem Citing.overlooked_eq (u : Citing) :
    u.overlooked = (augments.filter fun a =>
      u.touchedBy a && !u.citesAugment a
        && !(augmentNotes.any fun n => n.name == u.name && n.line == a.line)).map (·.line) := by
  simp only [Citing.overlooked, augmentNotes, List.any_flatten]

/-- If the notes of one part cover every heading that touches a section it cites, nothing is
overlooked. -/
theorem overlooked_of_part (part : List AugmentNote) (hp : ∀ n ∈ part, n ∈ augmentNotes) (u : Citing)
    (h : (augments.filter fun a =>
      u.touchedBy a && !u.citesAugment a
        && !(part.any fun n => n.name == u.name && n.line == a.line)).isEmpty = true) :
    u.overlooked.isEmpty = true := by
  rw [Citing.overlooked_eq]
  simp only [List.isEmpty_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff] at h ⊢
  intro a ha hc
  apply h a ha
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hc ⊢
  exact ⟨hc.1, fun n hn => hc.2 n (hp n hn)⟩

/-- The notes for the branches are among the notes. -/
theorem branch_notes_listed : ∀ n ∈ branchAugmentNotes.flatten, n ∈ augmentNotes := fun n h => by
  simp only [augmentNotes, augmentNoteParts, List.flatten_append, List.mem_append]
  exact .inl (.inl (.inl (.inr h)))

/-- No two families, groups or judgments share a name, and none has the name of a shared definition. -/
theorem rule_names_distinct :
    (distinct (citingRules.map (·.name))
      && (definitionParts.map fun part => part.map fun d => d.citing.name).all
        (apart (citingRules.map (·.name)))) = true := by
  decide

/-- No two shared definitions share a name. Checked part by part and pair by pair. -/
theorem definition_names_distinct :
    distinctParts (definitionParts.map fun part => part.map fun d => d.citing.name) = true := by
  decide +kernel

/-- No two of the things that cite the sources share a name, so a note names one. Checked
part by part and pair by pair (`distinct_flatten`). -/
theorem citing_names_distinct : distinct (citing.map (·.name)) = true := by
  rw [citing_names_eq, distinct_flatten]
  show (_ && distinctParts (definitionParts.map fun part => part.map fun d => d.citing.name)) = true
  rw [definition_names_distinct, Bool.and_true]
  exact rule_names_distinct

/-- No family or group overlooks an amendment, and neither does a judgment on a whole method. -/
theorem rules_overlook_nothing :
    (citingRules.all fun u => u.overlooked.isEmpty) = true := by
  simp only [citingRules, families, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide

/-- No shared definition overlooks an amendment. Proved for the definitions of each part. -/
theorem definitions_overlook_nothing (part : List Definition) (h : part ∈ definitionParts) :
    (part.all fun d => d.citing.overlooked.isEmpty) = true := by
  simp only [definitionParts, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **No amendment is overlooked.** Where the augments document touches a section
that a family, a group of shared clauses, a judgment on a whole method or a shared
definition cites, it cites the heading, as an amendment of a section or for what the text under it says, or
has a note for that heading. The check is by heading: it does not show that the
citation is of the amended section itself. `augment_note_reasons_given` checks
that the note gives a reason; whether the reason is a good one is for a reader. -/
theorem no_augment_overlooked : (citing.all fun u => u.overlooked.isEmpty) = true :=
  citing_all_of _ rules_overlook_nothing definitions_overlook_nothing

/-- Every note is for something that exists and a heading that exists, and is
needed: the heading touches a section it cites, and it does not cite the
heading. -/
theorem augment_notes_needed :
    (augmentNotes.all fun n =>
      citing.any fun u =>
        u.name == n.name
          && augments.any fun a => a.line == n.line && u.touchedBy a && !u.citesAugment a)
      = true := by
  simp only [augmentNotes, augmentNoteParts, List.flatten_append, List.all_append,
    Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · refine all_flatten_of typeAugmentNotes _ fun part h => ?_
    simp only [typeAugmentNotes, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [citing_any_eq]; decide)
  · refine all_flatten_of loadStoreAugmentNotes _ fun part h => ?_
    simp only [loadStoreAugmentNotes, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [citing_any_eq]; decide)
  · refine all_flatten_of numericAugmentNotes _ fun part h => ?_
    simp only [numericAugmentNotes, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [citing_any_eq]; decide)
  · refine all_flatten_of objectsAugmentNotes _ fun part h => ?_
    simp only [objectsAugmentNotes, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [citing_any_eq]; decide)
  · refine all_flatten_of branchAugmentNotes _ fun part h => ?_
    simp only [branchAugmentNotes, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [citing_any_eq]; decide)
  · refine all_flatten_of callAugmentNotes _ fun part h => ?_
    simp only [callAugmentNotes, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [notesFor, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true]
    all_goals repeat' apply And.intro
    all_goals first
      | exact citing_any_of_part (part := Calls.callsStated.map Stated.toDefinition)
          (by simp [definitionParts]) (by decide)
      | exact citing_any_of_part (part := Prefixes.prefixesStated.map Stated.toDefinition)
          (by simp [definitionParts]) (by decide)
      | exact citing_any_of_part (part := Call.callStated.map Stated.toDefinition)
          (by simp [definitionParts]) (by decide)
      | exact citing_any_of_part (part := Callvirt.callvirtStated.map Stated.toDefinition)
          (by simp [definitionParts]) (by decide)
      | exact citing_any_of_rule (by decide)
  · refine all_flatten_of methodFlowAugmentNotes _ fun part h => ?_
    simp only [methodFlowAugmentNotes, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [notesFor, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true]
    all_goals repeat' apply And.intro
    all_goals first
      | exact citing_any_of_part (part := Method.Flow.flowStated.map Stated.toDefinition)
          (by simp [definitionParts]) (by decide)
      | exact citing_any_of_rule (by decide)
  · refine all_flatten_of methodMarksAugmentNotes _ fun part h => ?_
    simp only [methodMarksAugmentNotes, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;>
      simp only [notesFor, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true]
    all_goals repeat' apply And.intro
    all_goals first
      | exact citing_any_of_part (part := Method.Marks.marksStated.map Stated.toDefinition)
          (by simp [definitionParts]) (by decide)
      | exact citing_any_of_rule (by decide)

/-- Every note gives a reason. -/
theorem augment_note_reasons_given : (augmentNotes.all fun n => n.reason != "") = true := by
  have h : ∀ parts : List (List AugmentNote),
      (parts.all fun part => part.all fun n => n.reason != "") = true →
        (parts.flatten.all fun n => n.reason != "") = true :=
    fun parts h => all_flatten_of parts _ (List.all_eq_true.1 h)
  simp only [augmentNotes, augmentNoteParts, List.flatten_append, List.all_append,
    Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨h typeAugmentNotes (by decide), h loadStoreAugmentNotes (by decide)⟩,
    h numericAugmentNotes (by decide)⟩, h objectsAugmentNotes (by decide)⟩,
    h branchAugmentNotes (by decide)⟩, h callAugmentNotes (by decide)⟩,
    h methodFlowAugmentNotes (by decide)⟩, h methodMarksAugmentNotes (by decide)⟩

/-- Every citation of the augments document by a family, a group of shared
clauses, a judgment on a whole method or a shared definition names a heading that is in the table, under its
area, and, where it names a section, one that the heading amends.
`finding_places_known` says the same of the places the findings are about. -/
theorem augment_places_known :
    (citing.all fun u => u.places.all Place.augmentKnown) = true := by
  refine citing_all_of _ ?_ fun part h => ?_
  · simp only [citingRules, families, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide
  · simp only [definitionParts, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end Codicil
