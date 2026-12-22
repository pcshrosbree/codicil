import Codicil.Families.Objects

/-!
# stind.<type> — store value indirect from stack (§III.3.62)

The rule covers the forms `stind.i4` and `stind.i8`. It asks for a value and beneath it an address:
a managed pointer or a native int. A native int is correct and unverifiable, and nothing is tested
of what it points to. A controlled-mutability managed pointer is invalid, as the address and as the
value. For a managed pointer to
T, a value that is not verifier-assignable-to T makes the instruction invalid, and a T that the
type named by the form is not assignable-to makes it unverifiable.

Neither the Correctness nor the Verifiability paragraph mentions the type that the form names
(finding F-162).
-/

namespace Codicil.Stind

open Codicil Codicil.Types Codicil.Objects
open Codicil.LoadsStores (controlled)

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## The forms -/

/-- The forms that the rule covers. -/
inductive Form where
  | i4 | i8
  deriving DecidableEq, Repr

/-- The assembly format. -/
def Form.name : Form → String
  | .i4 => "stind.i4" | .i8 => "stind.i8"

/-- The type that the form names. -/
def Form.type : Form → Ty
  | .i4 => .integer .w32 false
  | .i8 => .integer .w64 false

/-- The type of a form is the one that the variant table gives for its name. -/
theorem type_from_table (f : Form) : typeOf stindVariants f.name = some (some f.type) := by
  cases f <;> decide

/-! ## Clauses -/

inductive Clause where
  | stack | initialized | address | notControlled | valNotControlled | correct | managed | suffix
  | dereference | origin | result
  deriving DecidableEq, Repr

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo Cited
  | .stack =>
    { kind := requires invalid
      text := "the stack holds at least two items, addr and above it val"
      sources := .text (std .III [3, 62] "Stack Transition") :: stackSources }
  | .initialized =>
    { kind := requires unverifiable
      text := "neither addr nor val is an uninitialized this"
      sources := initializedSources
      leftOut := some Numeric.marksLeftOut }
  | .address =>
    { kind := requires invalid
      text := "addr is a native int or a managed pointer"
      sources :=
        [ .text (std .III [3, 62] "Description, paragraph 1, sentence 1 (\"address addr (an unmanaged pointer, type native int, or managed pointer, type &)\")")
        , .finding (.ldind .addressKind) ] ++ nativeSources }
  | .notControlled =>
    { kind := requires invalid
      text := "addr is not a controlled-mutability managed pointer"
      sources := [ .text LoadsStores.controlledUses ] }
  | .valNotControlled =>
    { kind := requires invalid
      text := "val is not a controlled-mutability managed pointer"
      sources := [ .text LoadsStores.controlledUses, .finding (.loads .controlledUse) ] }
  | .correct =>
    { kind := requires invalid
      text := "where addr is a managed pointer to T, val is verifier-assignable-to T"
      sources :=
        [ .text (std .III [3, 62] "Correctness, sentence 1 (\"Correct CIL ensures that addr is a pointer to T and the type of val is verifier-assignable-to T.\")")
        , .text (std .III [3, 62] "Verifiability (\"and the type of val shall be verifier-assignable-to T\")")
        , .text (std .III [1, 8, 1, 2, 3] "paragraph 2 and rules 1-9")
        , .finding (.own .width)
        , .finding (.own .nativeTarget)
        , .finding (.own .storeSuffix) ]
        ++ relationFindings.map .finding
      leftOut := some "The Correctness paragraph names the relation, so a value that fails it is \
        invalid (convention C-1). For a native int address there is no T in the state, and \
        nothing is tested." }
  | .managed =>
    { kind := requires unverifiable
      text := "addr is a managed pointer, to some type T"
      sources :=
        [ .text (std .III [3, 62] "Verifiability (\"For verifiable code, addr shall be a managed pointer, T&\")")
        , .text (std .III [1, 1, 5, 1] "the item \"Verifiable code cannot use unmanaged pointers to reference memory.\"")
        , .finding (.own .nativeTarget) ] }
  | .suffix =>
    { kind := requires unverifiable
      text := "the type that the form names is assignable-to T"
      sources :=
        [ .text (std .III [3, 62] "Description, paragraph 4 (\"Type-safe operation requires that the stind instruction be used in a manner consistent with the type of the pointer.\")")
        , .text (std .III [3, 62] "Description, paragraph 3 (\"all of the other stind instructions are shortcuts for a stobj instruction that specifies the corresponding built-in value class\")")
        , .text (std .III [3, 62] "the instruction variant table, printed page 388")
        , .text (std .I [8, 7, 3] "rules 1-5")
        , .finding (.own .storeSuffix)
        , .finding (.own .width) ]
        ++ numericFindings.map .finding }
  | .dereference =>
    { kind := allows
      text := "whether addr is past the end of an object or an array is not tested"
      sources := dereferenceSources
      leftOut := some dereferenceLeftOut }
  | .origin =>
    { kind := allows
      text := "whether addr is the address of an init-only field outside the initializer that may \
        write to it is not tested"
      sources := initOnlyHomeSources
      leftOut := some originLeftOut }
  | .result =>
    { kind := defines
      text := "addr and val are popped, and control falls through"
      sources :=
        [ .text (std .III [3, 62] "Stack Transition")
        , .text LoadsStores.fallsThrough ]
      leftOut := some "The state does not record that the location was written, nor the \
        alignment of the address (Description, paragraph 1)." }

instance : Clauses Clause Cited where
  info := Clause.info
  all :=
    [ .stack, .initialized, .address, .notControlled, .valNotControlled, .correct, .managed
    , .suffix, .dereference, .origin, .result ]

/-! ## The rule -/

def shape : Shape Clause :=
  .bind .stack <|
  .test .initialized <|
  .test .address <|
  .test .notControlled <|
  .test .valNotControlled <|
  .test .correct <|
  .bind .managed <|
  .test .suffix <|
  .note .dereference <|
  .note .origin <|
  .done .result

/-- `p`: the program; `rd`: the reading of the shared definitions in force; `form`: the form of the
instruction; `topIsUninitThis`: val is an uninitialized `this`; `belowIsUninitThis`: addr is one;
`s`: the state before the instruction; `d`: a decision of verifier-assignable-to for the value and
what the address points to; `e`: a decision of assignable-to for the type the form names and what
the address points to. -/
def rule (p : Program) (rd : Reading) (form : Form) (topIsUninitThis belowIsUninitThis : Bool)
    (s : State Ty) [d : Decides p rd (verifies rd) s.stack[0]? (s.stack[1]?.bind points)]
    [e : Decides p rd .assign (some form.type) (s.stack[1]?.bind points)] :
    Rule Clause (Succ Ty) shape :=
  .bind Clause.stack (top2 s.stack).attach fun ⟨(val, addr, rest), hs⟩ =>
  letI : Decidable (∀ t ∈ points addr, VerifierIn p rd val t) :=
    onFound (points addr) fun ⟨t, ht⟩ => d ⟨val, (first2 hs).1⟩ ⟨t, found (first2 hs).2 ht⟩
  .test Clause.initialized (topIsUninitThis = false ∧ belowIsUninitThis = false) <|
  .test Clause.address (address addr = true) <|
  .test Clause.notControlled (controlled addr = false) <|
  .test Clause.valNotControlled (controlled val = false) <|
  .test Clause.correct (∀ t ∈ points addr, VerifierIn p rd val t) <|
  .bind Clause.managed (points addr).attach fun ⟨t, ht⟩ =>
  letI := e ⟨form.type, rfl⟩ ⟨t, found (first2 hs).2 ht⟩
  .test Clause.suffix (Holds p rd (.assign form.type t)) <|
  .note Clause.dereference <|
  .note Clause.origin <|
  .done Clause.result (.fallThrough (s.withStack rest))

def family : Family Clause where
  name := "stind"
  forms := ["stind.i4", "stind.i8"]
  parameters := "the type named by the instruction"
  describedIn := std .III [3, 62] "whole section"
  shape := shape
  authorship := .blind

/-! ## Checks on the form -/

theorem eachClauseOnce : family.eachClauseOnce = true := by decide
theorem noStrayClause : family.noStrayClause = true := by decide
theorem sourced : family.sourced = true := by decide
theorem wellKinded : shape.wellKinded = true := by decide
theorem findingsCited :
    family.findingsCited
      ([ .own .uninitThis, .own .width, .own .nativeTarget, .own .storeSuffix, .own .pastEnd
       , .own .initOnlyStore, .loads .controlledUse
       , .ldind .addressKind, .numeric .methodPointer, .numeric .unmanagedKind ]
        ++ relationFindings) = true := by decide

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

/-- The form `f` with the value `val` and the address `addr`, over a null. -/
def run (f : Form) (val addr : Ty)
    (d : Decides program .working (verifies .working) (some val) ((some addr).bind points) := by
      exact pair)
    (e : Decides program .working .assign (some f.type) ((some addr).bind points) := by exact pair)
    (valUninit addrUninit : Bool := false) : Result Clause (Succ Ty) :=
  (@rule program .working f valUninit addrUninit ⟨[val, addr, .null]⟩ d e).run

/-- An accepted store. -/
def stored : Result Clause (Succ Ty) := .ok (.fallThrough ⟨[.null]⟩)

example : run .i4 int32 (.byref int32) = stored := by decide
example : run .i8 int64 (.byref int64) = stored := by decide

-- The depth of the stack: one item is too few, two are enough.
example : (@rule program .working .i4 false false ⟨[]⟩ noFirst noSecond).run.failed = [.stack] := by
  decide
example : (@rule program .working .i4 true true ⟨[int32]⟩ noSecond noSecond).run.failed
    = [.stack] := by decide
example : (@rule program .working .i4 false false ⟨[int32, .byref int32]⟩ pair pair).run
    = .ok (.fallThrough ⟨[]⟩) := by decide

-- An uninitialized this (F-140), as the value and as the address. It is no number and no address, so
-- another clause fails too.
example : (run .i4 left (.byref left) (valUninit := true)).failed = [.initialized, .suffix] := by
  decide
example : (run .i4 left (.byref left) (valUninit := true)).verdict? = some .unverifiable := by decide
example : (run .i4 int32 left noSecond noSecond (addrUninit := true)).failed
    = [.initialized, .address, .managed] := by decide

-- An object reference as the address: invalid. A native int: unverifiable, whatever it points to
-- (F-150), and also where the value does not have the type the form names.
example : (run .i4 int32 left noSecond noSecond).failed = [.address, .managed] := by decide
example : (run .i4 int32 left noSecond noSecond).verdict? = some .invalid := by decide
example : (run .i4 int32 nativeInt noSecond noSecond).failed = [.managed] := by decide
example : (run .i4 int32 nativeInt noSecond noSecond).verdict? = some .unverifiable := by decide
example : (run .i4 left nativeInt noSecond noSecond).failed = [.managed] := by decide

-- A controlled-mutability managed pointer.
example : (run .i4 int32 (.controlled int32)).failed = [.notControlled] := by decide
example : (run .i4 int32 (.controlled int32)).verdict? = some .invalid := by decide

-- One as the value (F-116): invalid, whatever the address is.
example : (run .i4 (.controlled int32) nativeInt noSecond noSecond).failed
    = [.valNotControlled, .managed] := by decide
example : (run .i4 (.controlled int32) nativeInt noSecond noSecond).verdict? = some .invalid := by
  decide
example : (run .i4 (.controlled int32) (.byref int32) (apart (controlled_not_int32 _))).failed
    = [.valNotControlled, .correct] := by decide

-- An accepted stind rests on what is said of the address of an init-only field (F-161).
example : (run .i4 int32 (.byref int32)).restsOn shape |>.contains (.own .initOnlyStore) := by decide

-- A value that is not verifier-assignable-to T: invalid.
example : (run .i8 int32 (.byref int64) (apart int32_not_int64)).failed = [.correct] := by decide
example : (run .i8 int32 (.byref int64) (apart int32_not_int64)).verdict? = some .invalid := by decide
example : (run .i4 left (.byref int32) leftApart).failed = [.correct] := by decide
example : (run .i4 (.controlled int32) (.byref int32) (apart (controlled_not_int32 _))).verdict?
    = some .invalid := by decide

-- A native int value stored by stind.i4 (F-162): accepted.
example : run .i4 nativeInt (.byref int32) = stored := by decide

-- The type that the form names is not assignable-to T, although the value suits T (F-162):
-- unverifiable.
example : (run .i4 int64 (.byref int64)).failed = [.suffix] := by decide
example : (run .i4 int64 (.byref int64)).verdict? = some .unverifiable := by decide
example : (run .i8 int32 (.byref int32)).failed = [.suffix] := by decide

-- How wide a store may be (F-144): stind.i4 through an int8& and through a native int& is accepted.
example : run .i4 int32 (.byref int8) = stored := by decide
example : run .i4 int32 (.byref nativeInt) = stored := by decide

end Examples

end Codicil.Stind
