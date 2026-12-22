import Codicil.Families.Objects

/-!
# ldind.<type> — load value indirect onto the stack (§III.3.42)

The rule asks for an address on the stack: a managed pointer, ordinary or controlled-mutability, or
a native int. A native int is correct and unverifiable. For a managed pointer to T, T is assignable-to
the type that the form names, or a reference type for `ldind.ref`, and otherwise the instruction is
unverifiable. For `ldind.ref` T is not a generic parameter.

The rule is reconciled from the drafts of two authors, neither of whom saw the other's, and
compared with a third draft written before them. The three differ on "a manner consistent with
the type of the pointer" (finding F-027): the rule here takes the third draft's reading. The
findings F-011, F-022 and F-027 are in `Codicil/Families/LdindFindings.lean`.
-/

namespace Codicil.Ldind

open Codicil Codicil.Types Codicil.Objects

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## The forms -/

/-- The forms of the instruction. `ldind.u8` is an alias of `ldind.i8`, with one opcode. -/
inductive Form where
  | i1 | i2 | i4 | i8 | u1 | u2 | u4 | r4 | u8 | r8 | i | ref
  deriving DecidableEq, Repr

/-- The forms, in the order of the variant table. -/
def Form.all : List Form := [.i1, .i2, .i4, .i8, .u1, .u2, .u4, .r4, .u8, .r8, .i, .ref]

/-- The assembly format. -/
def Form.name : Form → String
  | .i1 => "ldind.i1" | .i2 => "ldind.i2" | .i4 => "ldind.i4" | .i8 => "ldind.i8"
  | .u1 => "ldind.u1" | .u2 => "ldind.u2" | .u4 => "ldind.u4" | .u8 => "ldind.u8"
  | .r4 => "ldind.r4" | .r8 => "ldind.r8" | .i => "ldind.i" | .ref => "ldind.ref"

/-- The <type> in the instruction: none for `ldind.ref`, which loads an object reference. -/
def Form.type : Form → Option Ty
  | .i1 => some (.integer .w8 false)
  | .i2 => some (.integer .w16 false)
  | .i4 => some (.integer .w32 false)
  | .i8 => some (.integer .w64 false)
  | .u1 => some (.integer .w8 true)
  | .u2 => some (.integer .w16 true)
  | .u4 => some (.integer .w32 true)
  | .u8 => some (.integer .w64 true)
  | .r4 => some .f32
  | .r8 => some .f64
  | .i => some (.integer .native false)
  | .ref => none

/-- The names are those of the variant table, row by row. -/
theorem names_from_table : Form.all.map Form.name = ldindVariants.map Variant.name := by decide

/-- The type of a form is the one that the variant table gives for its name. -/
theorem type_from_table (f : Form) : typeOf ldindVariants f.name = some f.type := by
  cases f <;> decide

/-- What `ldind` pushes through a pointer to `t`: for `ldind.ref` the verification type of `t`, and
for the other forms the intermediate type of the type the form names. -/
inductive Pushes (rd : Reading) : Form → Ty → Ty → Prop where
  | ref {t : Ty} : Pushes rd .ref t (verificationIn rd t)
  | named {f : Form} {t u : Ty} : f.type = some u → Pushes rd f t (intermediateIn rd u)

/-- The executable form of `Pushes`. -/
def pushed (rd : Reading) (f : Form) (t : Ty) : Ty :=
  match f.type with
  | none => verificationIn rd t
  | some u => intermediateIn rd u

theorem pushed_iff (rd : Reading) (f : Form) (t u : Ty) : Pushes rd f t u ↔ u = pushed rd f t := by
  constructor
  · intro h
    cases h with
    | ref => rfl
    | named e => simp [pushed, e]
  · rintro rfl
    unfold pushed
    split
    · rename_i h
      cases f <;> first | exact .ref | cases h
    · rename_i h
      exact .named h

/-! ## Clauses -/

inductive Clause where
  | stack | address | notParameter | managed | reference | assignable | dereference | result
  deriving DecidableEq, Repr

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo Cited
  | .stack =>
    { kind := requires invalid
      text := "the stack holds an item, addr"
      sources := .text (std .III [3, 42] "Stack Transition") :: stackSources }
  | .address =>
    { kind := requires invalid
      text := "addr is a native int or a managed pointer"
      sources :=
        [ .text (std .III [3, 42] "Description, paragraph 1, sentence 1 (\"addr (an unmanaged pointer, native int, or managed pointer, &)\")")
        , .finding (.ldind .addressKind) ] ++ nativeSources }
  | .notParameter =>
    { kind := requires invalid
      text := "for ldind.ref, where addr is a managed pointer to T, T is not a generic parameter"
      sources :=
        [ .text (std .III [3, 42] "Correctness, sentence 2 (\"For ldind.ref the type pointer at by addr cannot be a generic parameter.\")")
        , .finding (.own .nativeTarget) ]
      leftOut := some "For a native int address there is no T in the state, and nothing is tested." }
  | .managed =>
    { kind := requires unverifiable
      text := "addr is a managed pointer, ordinary or controlled-mutability, to some type T"
      sources :=
        [ .text (std .III [3, 42] "Verifiability, both paragraphs (\"addr shall be a managed pointer, T&\")")
        , .text (std .III [1, 1, 5, 1] "the item \"Verifiable code cannot use unmanaged pointers to reference memory.\"")
        , .text (std .III [1, 8, 1, 2, 2] "paragraph 2, item 2 (\"As the pointer parameter to a ldind.* or ldobj instruction.\")")
        , .finding (.own .nativeTarget) ] }
  | .reference =>
    { kind := requires unverifiable
      text := "for ldind.ref, T is a reference type"
      sources :=
        [ .text (std .III [3, 42] "Verifiability, paragraph 1 (\"T shall be a reference type\")")
        , .text (std .I [8, 7] "Definitions, \"A type T is a reference type if and only if\", rules 1-2")
        , .finding (.ldind .consistentUse) ] }
  | .assignable =>
    { kind := requires unverifiable
      text := "for the other forms, T is assignable-to the type that the form names"
      sources :=
        [ .text (std .III [3, 42] "Verifiability, paragraph 2 (\"T shall be assignable-to (§I.8.7.3) the <type> in the instruction\")")
        , .text (std .III [3, 42] "Correctness, sentence 1 (\"Correct CIL only uses an ldind instruction in a manner consistent with the type of the pointer.\")")
        , .text (std .I [8, 7, 3] "rules 1-5")
        , .finding (.ldind .consistentUse) ]
        ++ numericFindings.map .finding
      leftOut := some "No clause makes a use that is not \"consistent with the type of the pointer\" \
        invalid: the standard does not say what consistent means, and the finding that this clause \
        cites records the question. The alignment of the address (Description, paragraph 4) is not \
        in the state." }
  | .dereference =>
    { kind := allows
      text := "whether addr is past the end of an object or an array is not tested"
      sources := dereferenceSources
      leftOut := some dereferenceLeftOut }
  | .result =>
    { kind := defines
      text := "addr is popped, and control falls through. ldind.ref pushes the verification type of \
        T, and the other forms push the intermediate type of the type that the form names"
      sources :=
        [ .text (std .III [3, 42] "Stack Transition")
        , .text (std .III [3, 42] "Verifiability, both paragraphs (\"verification tracks the type of the result value as the verification type of T\"; \"Verification tracks the type of the result value as the intermediate type of <type>.\")")
        , .text (std .III [3, 42] "the instruction variant table, printed page 367")
        , .text LoadsStores.fallsThrough ] }

instance : Clauses Clause Cited where
  info := Clause.info
  all :=
    [.stack, .address, .notParameter, .managed, .reference, .assignable, .dereference, .result]

/-! ## The rule -/

def shape : Shape Clause :=
  .bind .stack <|
  .test .address <|
  .test .notParameter <|
  .bind .managed <|
  .test .reference <|
  .test .assignable <|
  .note .dereference <|
  .done .result

/-- `p`: the program; `rd`: the reading of the shared definitions in force; `form`: the form of the
instruction; `s`: the state before it; `d`: a decision of assignable-to for what the address points
to and the type the form names. -/
def rule (p : Program) (rd : Reading) (form : Form) (s : State Ty)
    [d : Decides p rd .assign (s.stack.head?.bind points) form.type] :
    Rule Clause (Succ Ty) shape :=
  .bind Clause.stack s.stack.head?.attach fun ⟨addr, ha⟩ =>
  .test Clause.address (address addr = true) <|
  .test Clause.notParameter (form = .ref → (points addr).any parameter = false) <|
  .bind Clause.managed (points addr).attach fun ⟨t, hp⟩ =>
  letI : Decidable (∀ u ∈ form.type, Holds p rd (.assign t u)) :=
    onFound form.type (d ⟨t, found ha hp⟩)
  .test Clause.reference (form = .ref → reference t = true) <|
  .test Clause.assignable (∀ u ∈ form.type, Holds p rd (.assign t u)) <|
  .note Clause.dereference <|
  .done Clause.result (.fallThrough (s.withStack (pushed rd form t :: s.stack.tail)))

def family : Family Clause where
  name := "ldind"
  forms := Form.all.map Form.name
  parameters := "the type named by the instruction"
  describedIn := std .III [3, 42] "whole section"
  shape := shape
  authorship := .blind

/-! ## Checks on the form -/

theorem eachClauseOnce : family.eachClauseOnce = true := by decide
theorem noStrayClause : family.noStrayClause = true := by decide
theorem sourced : family.sourced = true := by decide
theorem wellKinded : shape.wellKinded = true := by decide
theorem findingsCited :
    family.findingsCited
      ([ .ldind .addressKind, .ldind .consistentUse, .own .nativeTarget, .own .pastEnd
       , .numeric .methodPointer, .numeric .unmanagedKind ] ++ numericFindings) = true := by decide

/-- No validity clause of this rule needs a verifiability clause. -/
theorem crossVerdict : shape.crossVerdict = [] := by decide

/-! ## Examples

They run the checker on the program `Siblings.program` of `Codicil/Types/Laws.lean`, in which two
classes, `left` and `right`, extend System.Object, here `root`. Each decision of a relation is
built from a proof: `pair` takes one from the procedures of `Codicil/Types/Decide.lean`. Lean's
kernel checks each example by evaluation. A passing example shows only that the checker agrees
with what its author expected. A stack is written top first. -/

namespace Examples

open Siblings Objects.Examples
open Codicil.Numeric (int32 int64 nativeInt)
open Codicil.Numeric.Examples (ftn value)

/-- The form `f` at the address `addr`, over a null. -/
def run (f : Form) (addr : Ty)
    (d : Decides program .working .assign ((some addr).bind points) f.type := by exact pair) :
    Result Clause (Succ Ty) :=
  (@rule program .working f ⟨[addr, .null]⟩ d).run

/-- An accepted load that pushes `t`. -/
def loaded (t : Ty) : Result Clause (Succ Ty) := .ok (.fallThrough ⟨[t, .null]⟩)

-- Each form through a pointer to the type that it names.
example : run .i1 (.byref int8) = loaded int32 := by decide
example : run .i2 (.byref (.integer .w16 false)) = loaded int32 := by decide
example : run .i4 (.byref int32) = loaded int32 := by decide
example : run .i8 (.byref int64) = loaded int64 := by decide
example : run .u1 (.byref (.integer .w8 true)) = loaded int32 := by decide
example : run .u2 (.byref (.integer .w16 true)) = loaded int32 := by decide
example : run .u4 (.byref uint32) = loaded int32 := by decide
example : run .u8 (.byref (.integer .w64 true)) = loaded int64 := by decide
example : run .r4 (.byref .f32) = loaded .floating := by decide
example : run .r8 (.byref .f64) = loaded .floating := by decide
example : run .i (.byref nativeInt) = loaded nativeInt := by decide
example : run .ref (.byref left) (d := noSecond) = loaded left := by decide

-- Through a controlled-mutability managed pointer.
example : run .i4 (.controlled int32) = loaded int32 := by decide
example : run .ref (.controlled left) (d := noSecond) = loaded left := by decide

-- The depth of the stack: none is too few, one is enough.
example : (@rule program .working .i4 ⟨[]⟩ noFirst).run.failed = [.stack] := by decide
example : (@rule program .working .i4 ⟨[]⟩ noFirst).run.verdict? = some .invalid := by decide
example : (@rule program .working .i4 ⟨[.byref int32]⟩ pair).run
    = .ok (.fallThrough ⟨[int32]⟩) := by decide

-- A native int address: correct, and unverifiable, for ldind.ref too. So are an unsigned native
-- int and an unmanaged pointer that is kept as a type of its own.
example : (run .i4 nativeInt noFirst).failed = [.managed] := by decide
example : (run .i4 nativeInt noFirst).verdict? = some .unverifiable := by decide
example : (run .ref nativeInt noFirst).failed = [.managed] := by decide
example : (run .i4 nativeUInt noFirst).failed = [.managed] := by decide
example : (run .i4 (.unmanaged int32) noFirst).failed = [.managed] := by decide

-- An object reference, an int32 and a method pointer are no addresses: invalid (F-022).
example : (run .i4 left noFirst).failed = [.address, .managed] := by decide
example : (run .i4 left noFirst).verdict? = some .invalid := by decide
example : (run .i4 int32 noFirst).failed = [.address, .managed] := by decide
example : (run .i4 ftn noFirst).failed = [.address, .managed] := by decide

-- ldind.ref through a pointer to a generic parameter: invalid. Another form is only unverifiable.
example : (run .ref (.byref (.param 0)) noSecond).failed = [.notParameter, .reference] := by decide
example : (run .ref (.byref (.param 0)) noSecond).verdict? = some .invalid := by decide
example : (run .i4 (.byref (.param 0))).failed = [.assignable] := by decide

-- A T that does not suit: unverifiable, by the working choice of finding F-027. Both authors make
-- it invalid.
example : (run .i4 (.byref int64)).failed = [.assignable] := by decide
example : (run .i4 (.byref int64)).verdict? = some .unverifiable := by decide
example : (run .i4 (.byref left)).failed = [.assignable] := by decide
example : (run .ref (.byref int32) noSecond).failed = [.reference] := by decide
example : (run .ref (.byref int32) noSecond).verdict? = some .unverifiable := by decide
example : (run .ref (.byref (.boxed int32)) noSecond).verdict? = some .unverifiable := by decide

-- How wide a load may be (F-027): ldind.i4 through an int8& and through a native int&, and ldind.r8
-- through a float32&, are accepted. Author 2's reading makes each invalid.
example : run .i4 (.byref int8) = loaded int32 := by decide
example : run .i4 (.byref nativeInt) = loaded int32 := by decide
example : run .r8 (.byref .f32) = loaded .floating := by decide

-- Finding F-011: a pointer to a location of type int32* is a native int& under the working choice,
-- and ldind.i is accepted. Under the reading that keeps int32* apart it is an int32*&, and the
-- load is unverifiable.
example : (@rule program .unmanagedAsOwnType .i ⟨[.byref (.unmanaged int32)]⟩ pair).run.failed
    = [.assignable] := by decide

-- What an accepted load rests on.
example : (run .i4 (.byref int32)).restsOn shape
    = [ .numeric .unmanagedKind, .ldind .consistentUse, .ldind .unmanagedPointer
      , .types .reducedItself, .own .pastEnd ] := by decide

end Examples

end Codicil.Ldind
