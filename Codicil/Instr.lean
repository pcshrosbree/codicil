import Codicil.Augments
import Codicil.Unowned
import Codicil.Exceptions.Findings
import Codicil.Types.Findings
import Codicil.Groups.Prefixes
import Codicil.Families.Ldloc
import Codicil.Families.Ldloca
import Codicil.Families.Stloc
import Codicil.Families.Ldarg
import Codicil.Families.Ldarga
import Codicil.Families.Starg
import Codicil.Families.LdcI4
import Codicil.Families.LdcI8
import Codicil.Families.Ldnull
import Codicil.Families.Ldstr
import Codicil.Families.Dup
import Codicil.Families.Pop
import Codicil.Families.Nop
import Codicil.Families.Add
import Codicil.Families.Sub
import Codicil.Families.Mul
import Codicil.Families.BitAnd
import Codicil.Families.BitOr
import Codicil.Families.BitXor
import Codicil.Families.Shl
import Codicil.Families.Ceq
import Codicil.Families.Conv
import Codicil.Families.Box
import Codicil.Families.Initobj
import Codicil.Families.Isinst
import Codicil.Families.Ldflda
import Codicil.Families.Ldsfld
import Codicil.Families.Stfld
import Codicil.Families.Ldobj
import Codicil.Families.Stind
import Codicil.Families.Newarr
import Codicil.Families.Newobj
import Codicil.Families.Stelem
import Codicil.Families.Ldtoken
import Codicil.Families.Br
import Codicil.Families.Brfalse
import Codicil.Families.Brtrue
import Codicil.Families.Beq
import Codicil.Families.Bge
import Codicil.Families.BgeUn
import Codicil.Families.Bgt
import Codicil.Families.BgtUn
import Codicil.Families.Ble
import Codicil.Families.BleUn
import Codicil.Families.Blt
import Codicil.Families.BltUn
import Codicil.Families.BneUn
import Codicil.Families.Switch
import Codicil.Families.Ret
import Codicil.Families.Throw
import Codicil.Families.Rethrow
import Codicil.Families.Endfilter
import Codicil.Families.Endfinally
import Codicil.Families.Call
import Codicil.Families.Callvirt
import Codicil.Families.Leave
import Codicil.Families.Ldind

/-!
# An instruction with its prefixes

Each family's module gives the rule for one family, with clauses named for that
family alone. This module puts them together: one type of clause and one type of
finding for every instruction, the rule for an instruction with its prefixes,
and the checker. Nothing about any instruction is stated here; every line of
every rule comes from a family or from a shared group.

The clauses and findings are those of every family. The rule for an instruction with its
prefixes is the lines on the list of prefixes (`Prefixes.lines` of `Codicil/Groups/Prefixes.lean`) in
front of the rule for the operation. Those lines are the same for every instruction.

The operations here are `ldloc` and `leave`, whose rules are stated over any type of types, and so is the
rule for an instruction. The rules of the other families are stated over the types of `Codicil/Types/`:
the loads and stores (`Codicil/Families/LoadsStores.lean`), the numeric instructions
(`Codicil/Families/Numeric.lean`), the instructions on objects and addresses
(`Codicil/Families/Objects.lean`), the branches and the other transfers of control but for `leave`
(`Codicil/Families/Branches.lean`), and `call` and `callvirt` (`Codicil/Groups/Calls.lean`). They are not
among the operations here: their clauses are listed, and each rule is run in its own module. The examples
at the end put the lines on the prefixes in front of some of them, as the rule for an instruction puts
them in front of an operation. No definition does so for the whole slice.

Agreement between the checker and the rules is an instance of the theorems of
`Codicil.Tree`, which hold for every rule.
-/

namespace Codicil

/-! ## Instructions -/

/-- The decoded instructions written so far. Short and long encodings decode to
the same value: `ldloc.0`, `ldloc.s 0` and `ldloc 0` are all `ldloc 0`. The exception is
`leave`, which keeps its form, since the form limits the offset. -/
inductive Op where
  | ldloc (index : Nat)
  | leave (form : Branches.OffsetForm) (offset : Int)
  deriving DecidableEq, Repr

/-- An instruction with its prefixes. "An instruction having one or more prefixes
introduces only one instruction that begins at the first byte of the first
instruction prefix" (§III.1.7.1). The prefixes are listed in the order they stand. -/
structure Instr where
  prefixes : List Slice.Prefix
  op : Op
  deriving DecidableEq, Repr

/-- The family of an operation, by the name that the rule on the list of prefixes has for it. -/
def Op.follower : Op → Slice.Follower
  | .ldloc _ => .ldloc
  | .leave _ _ => .leave

/-! ## What the rules read

All of it is input. The field `intermediate` is a question the shared definitions
answer; nothing here says what the answer is. -/

structure Env (Ty : Type) where
  intermediate : Ty → Ty
  /-- The types of the method's local variables, from the locals signature. -/
  locals : List Ty
  /-- The `localsinit` flag of the method header. -/
  localsInit : Bool
  /-- What a metadata token refers to, when it refers to a type. The rule on the list of prefixes
  reads it for `constrained.`. -/
  typeOf : Nat → Option Types.Ty
  /-- The addresses at which the instructions of this method begin. -/
  code : Exceptions.Code
  /-- The method's exception table. -/
  table : Exceptions.Table Nat
  /-- The addresses within the sequences that create a delegate, other than the first of
  each. -/
  interior : List Nat
  /-- The address of the instruction after the one at an address. -/
  nextOf : Nat → Nat

/-- What `leave` reads, at address `pc`. -/
def Env.site {Ty : Type} (E : Env Ty) (pc : Nat) : Branches.Site Nat where
  code := E.code
  table := E.table
  interior := E.interior
  address := pc
  next := E.nextOf pc

/-! ## One type of finding and one type of clause -/

/-- Every finding, each under the group or family that states it. A finding of a
shared group has one identifier here, whichever family's clause cites it. -/
inductive FindingId where
  | prefixes (f : Prefixes.FindingId)
  | calls (f : Calls.FindingId)
  | ldloc (f : Ldloc.FindingId)
  | loadsStores (f : LoadsStores.FindingId)
  | numeric (f : Numeric.FindingId)
  | objects (f : Objects.FindingId)
  | branches (f : Branches.FindingId)
  | leave (f : Leave.FindingId)
  | ldind (f : Ldind.FindingId)
  | augments (f : Augments.FindingId)
  | unowned (f : Unowned.FindingId)
  | exceptions (f : Exceptions.FindingId)
  | types (f : Types.FindingId)
  deriving DecidableEq, Repr

/-- A finding that a clause of `ldarg`, `ldarga`, `starg`, `ldloca` or `stloc` cites, under
the group, the family or the shared definitions that state it. -/
def FindingId.ofCited : LoadsStores.Cited → FindingId
  | .own f => .loadsStores f
  | .types f => .types f
  | .ldind f => .ldind f
  | .ldloc f => .ldloc f

/-- A finding that a clause of `add` or `sub` cites, under the module that states it. -/
def FindingId.ofNumericCited : Numeric.Cited → FindingId
  | .own f => .numeric f
  | .ldind f => .ldind f

/-- A finding that a clause of the instructions on objects and addresses cites, under the module
that states it. -/
def FindingId.ofObjectsCited : Objects.Cited → FindingId
  | .own f => .objects f
  | .types f => .types f
  | .ldind f => .ldind f
  | .loads f => .loadsStores f
  | .numeric f => .numeric f

/-- A finding that a clause of one of the branches and other transfers of control cites, under
the module that states it. -/
def FindingId.ofBranchesCited : Branches.Cited → FindingId
  | .own f => .branches f
  | .numeric f => .numeric f
  | .shared f => .ofCited f
  | .exceptions f => .exceptions f

/-- A finding that a clause of `call` or `callvirt` cites, under the module that states it. -/
def FindingId.ofCallsCited : Calls.Cited → FindingId
  | .own f => .calls f
  | .objects f => .ofObjectsCited f

/-- The findings of the library, in parts: those of each group of shared clauses,
of each family, of the augments document, those no module owns yet, and those of
the shared definitions of exception handling and of the types. The
checks across the library are proved part by part, so that none of them
evaluates one list of every clause. One check does read one list about every
finding: that no two findings share a number. -/
def findingParts : List (List FindingId) :=
  [ (Findings.all (F := Prefixes.FindingId)).map .prefixes
  , (Findings.all (F := Calls.FindingId)).map .calls
  , (Findings.all (F := Ldloc.FindingId)).map .ldloc
  , (Findings.all (F := LoadsStores.FindingId)).map .loadsStores
  , (Findings.all (F := Numeric.FindingId)).map .numeric
  , (Findings.all (F := Objects.FindingId)).map .objects
  , (Findings.all (F := Branches.FindingId)).map .branches
  , (Findings.all (F := Leave.FindingId)).map .leave
  , (Findings.all (F := Ldind.FindingId)).map .ldind
  , (Findings.all (F := Augments.FindingId)).map .augments
  , (Findings.all (F := Unowned.FindingId)).map .unowned
  , (Findings.all (F := Exceptions.FindingId)).map .exceptions
  , (Findings.all (F := Types.FindingId)).map .types ]

instance : Findings FindingId where
  info
    | .prefixes f => Findings.info f
    | .calls f => Findings.info f
    | .ldloc f => Findings.info f
    | .loadsStores f => Findings.info f
    | .numeric f => Findings.info f
    | .objects f => Findings.info f
    | .branches f => Findings.info f
    | .leave f => Findings.info f
    | .ldind f => Findings.info f
    | .augments f => Findings.info f
    | .unowned f => Findings.info f
    | .exceptions f => Findings.info f
    | .types f => Findings.info f
  all := findingParts.flatten

inductive Clause where
  | prefixes (c : Prefixes.Clause)
  | ldloc (c : Ldloc.Clause)
  | ldloca (c : Ldloca.Clause)
  | stloc (c : Stloc.Clause)
  | ldarg (c : Ldarg.Clause)
  | ldarga (c : Ldarga.Clause)
  | starg (c : Starg.Clause)
  | ldcI4 (c : LdcI4.Clause)
  | ldcI8 (c : LdcI8.Clause)
  | ldnull (c : Ldnull.Clause)
  | ldstr (c : Ldstr.Clause)
  | dup (c : Dup.Clause)
  | pop (c : Pop.Clause)
  | nop (c : Nop.Clause)
  | add (c : Add.Clause)
  | sub (c : Sub.Clause)
  | mul (c : Mul.Clause)
  | bitAnd (c : BitAnd.Clause)
  | bitOr (c : BitOr.Clause)
  | bitXor (c : BitXor.Clause)
  | shl (c : Shl.Clause)
  | ceq (c : Ceq.Clause)
  | conv (c : Conv.Clause)
  | box (c : Box.Clause)
  | initobj (c : Initobj.Clause)
  | isinst (c : Isinst.Clause)
  | ldflda (c : Ldflda.Clause)
  | ldsfld (c : Ldsfld.Clause)
  | stfld (c : Stfld.Clause)
  | ldobj (c : Ldobj.Clause)
  | stind (c : Stind.Clause)
  | newarr (c : Newarr.Clause)
  | newobj (c : Newobj.Clause)
  | stelem (c : Stelem.Clause)
  | ldtoken (c : Ldtoken.Clause)
  | br (c : Br.Clause)
  | brfalse (c : Brfalse.Clause)
  | brtrue (c : Brtrue.Clause)
  | beq (c : Beq.Clause)
  | bge (c : Bge.Clause)
  | bgeUn (c : BgeUn.Clause)
  | bgt (c : Bgt.Clause)
  | bgtUn (c : BgtUn.Clause)
  | ble (c : Ble.Clause)
  | bleUn (c : BleUn.Clause)
  | blt (c : Blt.Clause)
  | bltUn (c : BltUn.Clause)
  | bneUn (c : BneUn.Clause)
  | switch (c : Switch.Clause)
  | ret (c : Ret.Clause)
  | throw (c : Throw.Clause)
  | rethrow (c : Rethrow.Clause)
  | endfilter (c : Endfilter.Clause)
  | endfinally (c : Endfinally.Clause)
  | call (c : Call.Clause)
  | callvirt (c : Callvirt.Clause)
  | leave (c : Leave.Clause)
  | ldind (c : Ldind.Clause)
  deriving DecidableEq, Repr

/-- The clauses of the rule on the list of prefixes. All but the last, `record`, stand on the lines
that the list adds to the rule for an instruction. -/
def prefixClauses : List Clause := (Clauses.all (C := Prefixes.Clause)).map .prefixes

/-- The clauses of one family, named as clauses of an instruction. -/
def Clause.of {C F : Type} [Clauses C F] (emb : C → Clause) : List Clause :=
  (Clauses.all (C := C)).map emb

/-- The clauses of the library, in parts: those of the rule on
the list of prefixes, and those of each family. -/
def clauseParts : List (List Clause) :=
  [ prefixClauses
  , Clause.of .ldloc
  , Clause.of .ldloca
  , Clause.of .stloc
  , Clause.of .ldarg
  , Clause.of .ldarga
  , Clause.of .starg
  , Clause.of .ldcI4
  , Clause.of .ldcI8
  , Clause.of .ldnull
  , Clause.of .ldstr
  , Clause.of .dup
  , Clause.of .pop
  , Clause.of .nop
  , Clause.of .add
  , Clause.of .sub
  , Clause.of .mul
  , Clause.of .bitAnd
  , Clause.of .bitOr
  , Clause.of .bitXor
  , Clause.of .shl
  , Clause.of .ceq
  , Clause.of .conv
  , Clause.of .box
  , Clause.of .initobj
  , Clause.of .isinst
  , Clause.of .ldflda
  , Clause.of .ldsfld
  , Clause.of .stfld
  , Clause.of .ldobj
  , Clause.of .stind
  , Clause.of .newarr
  , Clause.of .newobj
  , Clause.of .stelem
  , Clause.of .ldtoken
  , Clause.of .br
  , Clause.of .brfalse
  , Clause.of .brtrue
  , Clause.of .beq
  , Clause.of .bge
  , Clause.of .bgeUn
  , Clause.of .bgt
  , Clause.of .bgtUn
  , Clause.of .ble
  , Clause.of .bleUn
  , Clause.of .blt
  , Clause.of .bltUn
  , Clause.of .bneUn
  , Clause.of .switch
  , Clause.of .ret
  , Clause.of .throw
  , Clause.of .rethrow
  , Clause.of .endfilter
  , Clause.of .endfinally
  , Clause.of .call
  , Clause.of .callvirt
  , Clause.of .leave
  , Clause.of .ldind ]

instance : Clauses Clause FindingId where
  info
    | .prefixes c => (Clauses.info c).map .prefixes
    | .ldloc c => (Clauses.info c).map .ldloc
    | .ldloca c => (Clauses.info c).map .ofCited
    | .stloc c => (Clauses.info c).map .ofCited
    | .ldarg c => (Clauses.info c).map .ofCited
    | .ldarga c => (Clauses.info c).map .ofCited
    | .starg c => (Clauses.info c).map .ofCited
    | .ldcI4 c => (Clauses.info c).map .loadsStores
    | .ldcI8 c => (Clauses.info c).map .loadsStores
    | .ldnull c => (Clauses.info c).map .loadsStores
    | .ldstr c => (Clauses.info c).map .loadsStores
    | .dup c => (Clauses.info c).map .loadsStores
    | .pop c => (Clauses.info c).map .loadsStores
    | .nop c => (Clauses.info c).map .loadsStores
    | .add c => (Clauses.info c).map .ofNumericCited
    | .sub c => (Clauses.info c).map .ofNumericCited
    | .mul c => (Clauses.info c).map .numeric
    | .bitAnd c => (Clauses.info c).map .numeric
    | .bitOr c => (Clauses.info c).map .numeric
    | .bitXor c => (Clauses.info c).map .numeric
    | .shl c => (Clauses.info c).map .numeric
    | .ceq c => (Clauses.info c).map .numeric
    | .conv c => (Clauses.info c).map .numeric
    | .box c => (Clauses.info c).map .ofObjectsCited
    | .initobj c => (Clauses.info c).map .ofObjectsCited
    | .isinst c => (Clauses.info c).map .ofObjectsCited
    | .ldflda c => (Clauses.info c).map .ofObjectsCited
    | .ldsfld c => (Clauses.info c).map .ofObjectsCited
    | .stfld c => (Clauses.info c).map .ofObjectsCited
    | .ldobj c => (Clauses.info c).map .ofObjectsCited
    | .stind c => (Clauses.info c).map .ofObjectsCited
    | .newarr c => (Clauses.info c).map .ofObjectsCited
    | .newobj c => (Clauses.info c).map .ofObjectsCited
    | .stelem c => (Clauses.info c).map .ofObjectsCited
    | .ldtoken c => (Clauses.info c).map .ofObjectsCited
    | .br c => (Clauses.info c).map .ofBranchesCited
    | .brfalse c => (Clauses.info c).map .ofBranchesCited
    | .brtrue c => (Clauses.info c).map .ofBranchesCited
    | .beq c => (Clauses.info c).map .ofBranchesCited
    | .bge c => (Clauses.info c).map .ofBranchesCited
    | .bgeUn c => (Clauses.info c).map .ofBranchesCited
    | .bgt c => (Clauses.info c).map .ofBranchesCited
    | .bgtUn c => (Clauses.info c).map .ofBranchesCited
    | .ble c => (Clauses.info c).map .ofBranchesCited
    | .bleUn c => (Clauses.info c).map .ofBranchesCited
    | .blt c => (Clauses.info c).map .ofBranchesCited
    | .bltUn c => (Clauses.info c).map .ofBranchesCited
    | .bneUn c => (Clauses.info c).map .ofBranchesCited
    | .switch c => (Clauses.info c).map .ofBranchesCited
    | .ret c => (Clauses.info c).map .ofBranchesCited
    | .throw c => (Clauses.info c).map .ofBranchesCited
    | .rethrow c => (Clauses.info c).map .ofBranchesCited
    | .endfilter c => (Clauses.info c).map .ofBranchesCited
    | .endfinally c => (Clauses.info c).map .ofBranchesCited
    | .call c => (Clauses.info c).map .ofCallsCited
    | .callvirt c => (Clauses.info c).map .ofCallsCited
    | .leave c =>
      (Clauses.info c).map (WithGroup.elim FindingId.ofBranchesCited FindingId.leave)
    | .ldind c => (Clauses.info c).map .ofObjectsCited
  all := clauseParts.flatten

/-! ## The rule for an instruction without its prefix lines -/

def Op.shape : Op → Shape Clause
  | .ldloc _ => Ldloc.shape.map .ldloc
  | .leave _ _ => Leave.shape.map .leave

section
variable {Ty : Type} (E : Env Ty)

/-- The rule for an operation without prefixes, at address `pc`, in state `s`. -/
def opRule (pc : Nat) (s : State Ty) : (op : Op) → Rule Clause (Succ Ty) op.shape
  | .ldloc n => (Ldloc.rule E.intermediate E.locals E.localsInit n s).map Clause.ldloc
  | .leave form offset => (Leave.rule form offset (E.site pc) s).map Clause.leave

end

/-! ## The rule for an instruction, and the checker -/

/-- The shape of the rule for an instruction with its prefixes. -/
def Instr.shape (i : Instr) : Shape Clause :=
  Prefixes.linesShape .prefixes i.op.shape

section
variable {Ty : Type} (E : Env Ty)

/-- The rule for an instruction with its prefixes, at address `pc`, in state `s`. -/
def rule (pc : Nat) (i : Instr) (s : State Ty) : Rule Clause (Succ Ty) i.shape :=
  Prefixes.lines Clause.prefixes E.typeOf i.prefixes i.op.follower (opRule E pc s i.op)

/-- `Accepted E pc i s σ`: instruction `i` at address `pc`, in state `s`, is
accepted, with successors `σ`. -/
def Accepted (pc : Nat) (i : Instr) (s : State Ty) (σ : Succ Ty) : Prop :=
  (rule E pc i s).Accepts σ

/-- `Failed E pc i s c`: clause `c` fails for instruction `i`. -/
def Failed (pc : Nat) (i : Instr) (s : State Ty) (c : Clause) : Prop :=
  (rule E pc i s).Fails c

/-- `Rejected E pc i s v`: instruction `i` is rejected, with verdict `v`. -/
def Rejected (pc : Nat) (i : Instr) (s : State Ty) (v : Verdict) : Prop :=
  (rule E pc i s).Rejects v

/-- The checker: the successors, or every clause that failed. -/
def step (pc : Nat) (i : Instr) (s : State Ty) : Result Clause (Succ Ty) :=
  (rule E pc i s).run

end

/-! ## Agreement

Each is an instance of a theorem proved once in `Codicil.Tree`. -/

section
variable {Ty : Type} {E : Env Ty} {pc : Nat} {i : Instr} {s : State Ty}

/-- **Agreement on acceptance.** -/
theorem step_ok_iff {σ : Succ Ty} : Accepted E pc i s σ ↔ step E pc i s = .ok σ :=
  Rule.run_ok_iff _ _

/-- **Agreement on failed clauses.** -/
theorem step_fail_iff {c : Clause} : Failed E pc i s c ↔ c ∈ (step E pc i s).failed :=
  Rule.run_fail_iff _ _

/-- **Agreement on the verdict.** -/
theorem rejected_iff {v : Verdict} : Rejected E pc i s v ↔ (step E pc i s).verdict? = some v :=
  Rule.run_verdict_iff _ _

/-- **The rules are total.** -/
theorem step_total : (∃ σ, Accepted E pc i s σ) ∨ (∃ c, Failed E pc i s c) :=
  Rule.total _

/-- **Acceptance is deterministic.** -/
theorem accepted_unique {σ σ' : Succ Ty}
    (h : Accepted E pc i s σ) (h' : Accepted E pc i s σ') : σ = σ' :=
  Rule.accepts_unique _ h h'

/-- **Acceptance and failure exclude each other.** -/
theorem accepted_not_failed {σ : Succ Ty} {c : Clause}
    (h : Accepted E pc i s σ) : ¬ Failed E pc i s c :=
  Rule.accepts_not_fails _ h

end

/-! ## Examples

These run the checker on instructions with prefixes. Lean's kernel checks each by evaluation. A passing
example shows only that the checker agrees with what its author expected.

The operations run over a type system of two types. The rules that are stated over the types of
`Codicil/Types/` are not operations of `Op`: for them the lines on the prefixes are put in front of the
family's rule here (`prefixed`), as `rule` does for an operation, and run on the program
`Siblings.program` of `Codicil/Types/Laws.lean`. A stack is written top first. -/

namespace Instr.Examples

inductive Toy where
  | int32 | object
  deriving DecidableEq, Repr

/-- Token 1 names the value type of `Siblings.program`, and token 2 the class `left`. No other names a
type. -/
def typeOf : Nat → Option Types.Ty
  | 1 => some Numeric.Examples.value
  | 2 => some Types.Siblings.left
  | _ => none

def E : Env Toy where
  intermediate := id
  locals := [.int32]
  localsInit := true
  typeOf := typeOf
  code := ⟨List.range 8, 8⟩
  table := []
  interior := []
  nextOf pc := pc + 1

/-- The checker on an instruction with the given prefixes. -/
def run (prefixes : List Slice.Prefix) (op : Op) (stack : List Toy) : Result Clause (Succ Toy) :=
  step E 0 ⟨prefixes, op⟩ ⟨stack⟩

def shapeOf (prefixes : List Slice.Prefix) (op : Op) : Shape Clause := Instr.shape ⟨prefixes, op⟩

/-! ### Operations -/

-- With no prefix the lines ask nothing.
example : run [] (.ldloc 0) [] = .ok (.fallThrough ⟨[.int32]⟩) := by decide
example (op : Op) (s : State Toy) : step E 0 ⟨[], op⟩ s = (opRule E 0 s op).run :=
  Prefixes.lines_nil _ _ _ _

-- volatile. and constrained. before an instruction they may not precede.
example :
    (run [.volatile] (.ldloc 0) []).failed = [.prefixes (.permitted .volatile)] := by
  decide
example :
    (run [.volatile] (.ldloc 0) []).restsOn (shapeOf [.volatile] (.ldloc 0))
      = [.prefixes .shallOrShould] := by decide
example :
    (run [.constrained 1] (.ldloc 0) []).failed
      = [.prefixes (.permitted .constrained)] := by decide

example : (run [.volatile] (.leave .short 5) []).failed = [.prefixes (.permitted .volatile)] := by decide

-- A clause of the list and one of the operation are both reported.
example : (run [.tail] (.ldloc 1) []).failed
    = [.prefixes (.permitted .tail), .ldloc .index] := by decide

-- leave reads the instructions of the method through the rule for an instruction: from the address 0
-- to 6, and to 8, where none begins.
example : run [] (.leave .short 5) [.int32] = .ok (.branchTo 6 ⟨[]⟩) := by decide
example : (run [] (.leave .short 7) [.int32]).failed = [.leave .target] := by decide

/-! ### The lines in front of the rules of other families -/

open Types.Siblings (left root program)

/-- The rule `r` of a family, with the prefixes `ps` on an instruction of the family `f`. -/
def prefixed {sh : Shape Clause} (ps : List Slice.Prefix) (f : Slice.Follower)
    (r : Rule Clause (Succ Types.Ty) sh) : Rule Clause (Succ Types.Ty) (Prefixes.linesShape .prefixes sh) :=
  Prefixes.lines Clause.prefixes typeOf ps f r

/-- int32&. -/
def int32Ref : Types.Ty := .byref Numeric.int32

/-- ldind.i4 with the prefixes, on an int32&. -/
def ldind (ps : List Slice.Prefix) :
    Rule Clause (Succ Types.Ty) (Prefixes.linesShape .prefixes (Ldind.shape.map .ldind)) :=
  prefixed ps .ldind
    ((@Ldind.rule program .working .i4 ⟨[int32Ref]⟩ Objects.Examples.pair).map Clause.ldind)

/-- What an ldind.i4 leaves. -/
def loaded : Result Clause (Succ Types.Ty) := .ok (.fallThrough ⟨[Numeric.int32]⟩)

-- volatile. and unaligned. change nothing about the stack: each alone, and both in both orders.
example : (ldind [.volatile]).run = loaded := by decide
example : (ldind [.unaligned 1]).run = loaded := by decide
example : (ldind [.unaligned 1, .volatile]).run = loaded := by decide
example : (ldind [.volatile, .unaligned 1]).run = loaded := by decide

-- That acceptance rests on the findings whose other readings reject something the working choice
-- accepts: those of the lines on the prefixes, and those of ldind, among them the one about its
-- "consistent with the type of the pointer", and the one about unmanaged pointers.
example : (ldind [.volatile]).run.restsOn (Prefixes.linesShape .prefixes (Ldind.shape.map .ldind))
    = [ .prefixes .diagram, .prefixes .alignmentDuty, .prefixes .unmanagedGloss
      , .numeric .unmanagedKind, .ldind .consistentUse, .ldind .unmanagedPointer
      , .types .reducedItself, .objects .pastEnd ] := by decide
example : (ldind [.volatile]).run.basis (Prefixes.linesShape .prefixes (Ldind.shape.map .ldind))
    = .workingChoice := by decide

-- A repeated prefix: invalid, by a working choice under the finding on repetition.
example : (ldind [.volatile, .volatile]).run.failed = [.prefixes (.once .volatile)] := by decide
example : (ldind [.volatile, .volatile]).run.verdict? = some .invalid := by decide
example : (ldind [.volatile, .volatile]).run.restsOn
      (Prefixes.linesShape .prefixes (Ldind.shape.map .ldind))
    = [.prefixes .repeated] := by decide

/-- stfld of an int32 to an instance field of `left`, with the prefixes. -/
def stfld (ps : List Slice.Prefix) :
    Rule Clause (Succ Types.Ty) (Prefixes.linesShape .prefixes (Stfld.shape.map .stfld)) :=
  prefixed ps .stfld
    ((@Stfld.rule program .working .fieldRef (some Stfld.Examples.plain) false false false false
      ⟨[Numeric.int32, left]⟩ Objects.Examples.pair Objects.Examples.pair
      Objects.Examples.pair).map Clause.stfld)

-- no. nullcheck before stfld: correct, and unverifiable. no. rangecheck is invalid there.
example : (stfld []).run = .ok (.fallThrough ⟨[]⟩) := by decide
-- unaligned. before stfld to a field of an object: accepted. Each other reading of F-266 rejects it.
example : (stfld [.unaligned 1]).run = .ok (.fallThrough ⟨[]⟩) := by decide
example : (stfld [.no 4]).run.failed = [.prefixes .noVerifiable] := by decide
example : (stfld [.no 4]).run.verdict? = some .unverifiable := by decide
example : (stfld [.no 2]).run.failed = [.prefixes (.permitted .no), .prefixes .noVerifiable] := by decide
example : (stfld [.no 2]).run.verdict? = some .invalid := by decide

/-- callvirt with the prefixes, of a virtual method of System.Object that takes an int32, on an int32
above a managed pointer to the value type. The rule reads the record of the prefixes. -/
def callvirt (ps : List Slice.Prefix)
    (t : (Prefixes.record typeOf ps).constrained = none →
      Objects.Decides program .working (Objects.verifies .working)
        ((Calls.receiver Callvirt.Examples.ofObject
          [Numeric.int32, .byref Numeric.Examples.value]).map Calls.seen)
        (Calls.thisSig Callvirt.Examples.ofObject) := by exact fun h => absurd h (by decide))
    (b : ∀ (t : {t // t ∈ (Prefixes.record typeOf ps).thisType})
        (u : {u // u ∈ Callvirt.comparedWith Callvirt.Examples.ofObject}), Objects.boxable t.val = true →
        Decidable (Types.VerifierIn program .working
          (Callvirt.compared Objects.Examples.nullable Callvirt.Examples.ofObject.owner t.val)
          u.val) := by
      first
        | exact Callvirt.Examples.forTwo fun _ => Objects.Examples.settled (by decide)
        | exact fun t => nomatch t.property) :
    Rule Clause (Succ Types.Ty) (Prefixes.linesShape .prefixes (Callvirt.shape.map .callvirt)) :=
  prefixed ps .callvirt
    ((Callvirt.rule program .working Objects.Examples.nullable (Prefixes.record typeOf ps)
      (some Callvirt.Examples.ofObject) Call.Examples.beforeRet false false
      ⟨[Numeric.int32, .byref Numeric.Examples.value]⟩
      (Callvirt.Examples.forCallee
        ⟨⟨fun _ => Objects.Examples.settled (by decide), t,
          Newobj.Examples.settledEach _ _ (by decide)⟩, b⟩)).map Clause.callvirt)

-- constrained. callvirt, on a stack that callvirt alone rejects.
example : (callvirt [.constrained 1]).run = .ok (.fallThrough ⟨[]⟩) := by decide
example : (callvirt [] (t := fun _ => Call.Examples.thisApart (Callvirt.Examples.byref_not_root _))).run.failed
    = [.callvirt (.calls .thisCorrect), .callvirt (.calls .thisVerifiable)] := by decide

-- constrained. twice; an operand that names no type. What callvirt asks of obj without the prefix is not
-- asked in either case.
example : (callvirt [.constrained 1, .constrained 1]).run.failed
    = [.prefixes (.once .constrained)] := by decide
example : (callvirt [.constrained 3]).run.failed = [.prefixes .thisType] := by decide
example : (callvirt [.constrained 3]).run.verdict? = some .invalid := by decide

-- Two different prefixes that the standard does not say can be combined: volatile., which may not
-- precede callvirt, with constrained.; and tail. with constrained., each of which may.
example : (callvirt [.volatile, .constrained 1]).run.failed
    = [.prefixes (.permitted .volatile), .prefixes .together] := by decide
example : (callvirt [.tail, .constrained 1]).run.failed
    = [.prefixes .together, .callvirt (.calls .tailPointers)] := by decide

-- The order in which the prefixes stand is not read.
example : (callvirt [.constrained 1, .volatile]).run = (callvirt [.volatile, .constrained 1]).run := by
  decide

/-- call with the prefixes, of a static method that takes nothing and returns nothing, in the method that
`c` describes. -/
def call (ps : List Slice.Prefix) (c : Calls.Caller Nat)
    (r : (Prefixes.record typeOf ps).tail = true →
      Decidable (Types.Holds program .working (.assign .void c.returns)) := by
        exact fun _ => Objects.Examples.settled (by decide)) :
    Rule Clause (Succ Types.Ty) (Prefixes.linesShape .prefixes (Call.shape.map .call)) :=
  prefixed ps .call
    ((Call.rule program .working (Prefixes.record typeOf ps) false (some (Call.Examples.static [])) c
      false false ⟨[]⟩
      (Call.Examples.forMethod ⟨r, fun _ => Objects.Examples.noFirst, ()⟩)).map Clause.call)

-- tail. before call: accepted with a ret after it, and invalid without.
example : (call [.tail] Call.Examples.beforeRet).run = .ok (.fallThrough ⟨[]⟩) := by decide
example : (call [.tail] Call.Examples.site).run.failed = [.call (.calls .tailRet)] := by decide
example : (call [] Call.Examples.site).run = .ok (.fallThrough ⟨[]⟩) := by decide

-- constrained. before call of a static method that is not virtual, with an operand that names a type and with
-- one that names none. The method is unsuitable whatever the operand names, and is reported in both cases.
-- That the type does not implement the interface is reported only where there is a type.
example : (call [.constrained 2] Call.Examples.site).run.failed
    = [.call .staticTarget, .call .implementor] := by decide
example : (call [.constrained 3] Call.Examples.site).run.failed
    = [.prefixes .thisType, .call .staticTarget] := by decide
example : (call [.constrained 3] Call.Examples.site).run.verdict? = some .invalid := by decide

end Instr.Examples

end Codicil
