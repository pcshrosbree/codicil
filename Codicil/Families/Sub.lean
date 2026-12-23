import Codicil.Families.Numeric

/-!
# sub — subtract numeric values (§III.3.64)

The rule is that for `add`, with Table III.2 read for `sub`. The table lists `sub` for a managed
pointer minus an integer and for one managed pointer minus another, in shaded boxes, and not for
an integer minus a managed pointer.

What is left out: the value computed, and which array or object a pointer points into. The
marks of the uninitialized `this` are inputs.
-/

namespace Codicil.Sub

open Codicil Codicil.Types Codicil.Numeric
open Codicil.LoadsStores (controlled)

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## Clauses -/

inductive Clause where
  | pop | initialized | notControlled | addresses | operands | table | verifiable | result
  deriving DecidableEq, Repr

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo Numeric.Cited
  | .pop =>
    { kind := requires invalid
      text := "the stack holds at least two items, value1 and above it value2"
      sources :=
        [ .text (std .III [3, 64] "Stack Transition")
        , .text LoadsStores.diagramOfTwo
        , .text LoadsStores.stackHolds ] }
  | .initialized =>
    { kind := requires unverifiable
      text := "neither value1 nor value2 is an uninitialized this"
      sources := initializedSources.map (Source.map .own)
      leftOut := some marksLeftOut }
  | .notControlled =>
    { kind := requires invalid
      text := "neither value1 nor value2 is a controlled-mutability managed pointer"
      sources := [ .text LoadsStores.controlledUses ] }
  | .addresses =>
    { kind := requires unverifiable
      text := "neither value1 nor value2 has an unmanaged pointer type"
      sources :=
        [ .text (std .III [1, 1, 5] "the list, and the sentence after it (\"None of these operations is allowed in verifiable code.\")")
        , .text (std .III [1, 1, 5] "the paragraph after that sentence (\"performing arithmetic on them can endanger the memory safety of the system (hence it is not verifiable)\")")
        , .text (std .II [14, 4] "the list of arithmetic operations, items 2 and 3")
        , .finding (.own .pointerArithmetic)
        , .finding (.ldind .unmanagedPointer) ]
      leftOut := some "A pointer that has become a native int on the stack is not told from \
        another native int. Under the working choice of finding F-011 every unmanaged pointer \
        loaded from a variable has, and this clause then rejects nothing." }
  | .operands =>
    { kind := requires invalid
      text := "value1 and value2 each have one of the six types tracked by the CLI (int32, \
               int64, native int, F, &, O); a type of a location counts as the type that loading it gives"
      sources := kindSources.map (Source.map .own) }
  | .table =>
    { kind := requires invalid
      text := "the box of Table III.2 for the types of value1 (row) and value2 (column) is not \
               marked ✗, and holds simply a result type or lists sub"
      sources :=
        [ .text (std .III [3, 64] "Correctness and Verifiability (\"See Table2: Binary Numeric Operations.\")")
        , .text (std .III [3, 64] "Description, paragraph 2")
        , .text (std .III [1, 5] "paragraph 2 (\"Boxes marked ✗ indicate an invalid CIL instruction.\"; \"Boxes with a list of instructions are valid only for those instructions.\") and Table III.2, printed page 302")
        , .text (std .III [1, 1, 5] "the list, item 2 (\"Note that subtracting a pointer from an integer is not permitted.\")")
        , .text (std .III [1, 1, 4] "sentences 1-2 (\"There are no arithmetic instructions that allow object references as operands\")")
        , .finding (.own .mixedDifference)
        , .finding (.own .objectOffset) ] }
  | .verifiable =>
    { kind := requires unverifiable
      text := "that box of Table III.2 is not shaded; it gives the result type"
      sources :=
        [ .text (std .III [3, 64] "Correctness and Verifiability")
        , .text (std .III [1, 5] "paragraph 2 (\"Shaded boxes indicate a CIL instruction that is not verifiable.\") and Table III.2, printed page 302")
        , .text (std .III [1, 1, 5] "the sentence after the list (\"None of these operations is allowed in verifiable code.\")") ]
      leftOut := some offsetsLeftOut }
  | .result =>
    { kind := defines
      text := "value1 and value2 are popped, the result type is pushed (int32, int64, native \
               int or F), and control falls through"
      sources :=
        [ .text (std .III [3, 64] "Stack Transition")
        , .text (std .III [3, 64] "Description, sentence 1")
        , .text (std .III [1, 5] "Table III.2, the result types in the boxes")
        , .text (std .I [8, 7] "Definitions, \"The intermediate type of a type T\", rules 1-3")
        , .text LoadsStores.fallsThrough ]
      leftOut := some ("The value computed: \"Overflow is not detected for the integral \
        operations\", and for floating-point operands sub returns \"+inf on positive overflow, \
        -inf on negative overflow, and zero on floating-point underflow\" (§III.3.64, \
        Description)." ++ marksAfter) }

instance : Clauses Clause Numeric.Cited where
  info := Clause.info
  all :=
    [ .pop, .initialized, .notControlled, .addresses, .operands, .table, .verifiable, .result ]

/-! ## The rule -/

def shape : Shape Clause :=
  .bind .pop <|
  .test .initialized <|
  .test .notControlled <|
  .test .addresses <|
  .bind .operands <|
  .bind .table <|
  .bind .verifiable <|
  .done .result

/-- `topIsUninitThis`: value2, on top of the stack, is an uninitialized `this`;
`belowIsUninitThis`: value1, below it, is one; `s`: the state before the instruction. -/
def rule (topIsUninitThis belowIsUninitThis : Bool) (s : State Ty) :
    Rule Clause (Succ Ty) shape :=
  .bind Clause.pop (top2 s.stack) fun (value2, value1, rest) =>
  .test Clause.initialized (topIsUninitThis = false ∧ belowIsUninitThis = false) <|
  .test Clause.notControlled (controlled value1 = false ∧ controlled value2 = false) <|
  .test Clause.addresses (explicitAddress value1 = false ∧ explicitAddress value2 = false) <|
  .bind Clause.operands (kindsOf value1 value2) fun (a, b) =>
  .bind Clause.table (binaryFor .sub a b) fun box =>
  .bind Clause.verifiable (white box) fun t =>
  .done Clause.result (.fallThrough (s.withStack (t :: rest)))

def family : Family Clause where
  name := "sub"
  forms := ["sub"]
  parameters := "none"
  describedIn := std .III [3, 64] "whole section"
  shape := shape
  authorship := .blind

/-! ## Checks on the form -/

theorem eachClauseOnce : family.eachClauseOnce = true := by decide
theorem noStrayClause : family.noStrayClause = true := by decide
theorem sourced : family.sourced = true := by decide
theorem wellKinded : shape.wellKinded = true := by decide
theorem findingsCited :
    family.findingsCited
      [ .own .uninitThis, .own .untrackedOperand, .own .methodPointer, .own .unmanagedKind
      , .own .genericOperand, .own .mixedDifference, .own .objectOffset
      , .own .pointerArithmetic, .ldind .unmanagedPointer ] = true := by decide

/-- No validity clause of this rule needs a verifiability clause. -/
theorem crossVerdict : shape.crossVerdict = [] := by decide

/-! ## Examples

They run the checker, and Lean's kernel checks each by evaluation. A passing example shows
only that the checker agrees with what its author expected. A stack is written top first:
`[value2, value1, …]`. -/

namespace Examples

open Numeric.Examples

/-- The rule on a stack, with no operand marked as an uninitialized `this`. -/
def run (stack : List Ty) : Result Clause (Succ Ty) := (rule false false ⟨stack⟩).run

-- An accepted sub: the two operands go, and what is beneath them stays.
example : run [int32, int32, .null] = .ok (.fallThrough ⟨[int32, .null]⟩) := by decide

-- Table III.2 as the rule reads it, row by row. Each row is for one type of value1, and its
-- six outcomes are for value2 of type int32, int64, native int, F, & and O.
example : row run int32 = [i4, inv, ni, inv, inv, inv] := by decide
example : row run int64 = [inv, i8, inv, inv, inv, inv] := by decide
example : row run nativeInt = [ni, inv, ni, inv, inv, inv] := by decide
example : row run .floating = [inv, inv, inv, fl, inv, inv] := by decide
example : row run ptr = [unv, inv, unv, inv, unv, inv] := by decide
example : row run cls = [inv, inv, inv, inv, inv, inv] := by decide

-- The depth of the stack, on both sides: one item is too few, two are enough.
example : (run []).failed = [.pop] := by decide
example : (run [int32]).failed = [.pop] := by decide
example : (run [int32]).verdict? = some .invalid := by decide
example : (rule true true ⟨[int32]⟩).run.failed = [.pop] := by decide
example : run [int32, int32] = .ok (.fallThrough ⟨[int32]⟩) := by decide

-- An uninitialized this, in either place (F-120). It is an object reference, so the sub is
-- invalid by the table as well. With operands of other types, only to show the clause alone.
example : (rule true false ⟨[cls, int32]⟩).run.failed = [.initialized, .table] := by decide
example : (rule false true ⟨[int32, cls]⟩).run.failed = [.initialized, .table] := by decide
example : (rule true false ⟨[int32, int32]⟩).run.failed = [.initialized] := by decide
example : (rule false true ⟨[int32, int32]⟩).run.failed = [.initialized] := by decide
example : (rule false true ⟨[int32, int32]⟩).run.verdict? = some .unverifiable := by decide

-- A controlled-mutability managed pointer, in either place: invalid.
example : (run [int32, readonlyPtr]).failed = [.notControlled, .verifiable] := by decide
example : (run [readonlyPtr, ptr]).failed = [.notControlled, .verifiable] := by decide
example : (run [readonlyPtr, ptr]).verdict? = some .invalid := by decide

-- An integer minus a managed pointer: the box does not list sub. Invalid.
example : (run [ptr, int32]).failed = [.table] := by decide
example : (run [ptr, nativeInt]).failed = [.table] := by decide
example : (run [ptr, int32]).verdict? = some .invalid := by decide

-- A managed pointer minus an integer, and one minus another: the boxes are shaded.
example : (run [int32, ptr]).failed = [.verifiable] := by decide
example : (run [ptr, ptr]).failed = [.verifiable] := by decide
example : (run [ptr, ptr]).verdict? = some .unverifiable := by decide

-- An unmanaged pointer kept as its own type (F-123): unverifiable, in either place. From a
-- managed pointer, by the shading as well. A managed pointer from it is invalid too, by the
-- table (F-124).
example : (run [int32, star]).failed = [.addresses] := by decide
example : (run [star, int32]).failed = [.addresses] := by decide
example : (run [int32, star]).verdict? = some .unverifiable := by decide
example : (run [star, star]).failed = [.addresses] := by decide
example : (run [star, ptr]).failed = [.addresses, .verifiable] := by decide
example : (run [ptr, star]).failed = [.addresses, .table] := by decide
example : (run [ptr, star]).verdict? = some .invalid := by decide

-- The clause on unmanaged pointers reads only the two types, so it is reported beside a box
-- marked ✗ and beside an operand that has no kind. The verdict is then invalid.
example : (run [int64, star]).failed = [.addresses, .table] := by decide
example : (run [int64, star]).verdict? = some .invalid := by decide
example : (run [int64, star]).restsOn shape
    = [ .own .pointerArithmetic, .ldind .unmanagedPointer, .own .mixedDifference
      , .own .objectOffset ] := by decide
example : (run [ftn, star]).failed = [.addresses, .operands] := by decide
example : (run [ftn, star]).verdict? = some .invalid := by decide
example : (run [ftn, star]).restsOn shape
    = [ .own .pointerArithmetic, .ldind .unmanagedPointer, .own .untrackedOperand
      , .own .methodPointer, .own .unmanagedKind, .own .genericOperand ] := by decide

-- A method pointer (F-121), a value type and a typed reference (F-007), and a generic
-- parameter (F-129) have no kind: invalid.
example : (run [int32, ftn]).failed = [.operands] := by decide
example : (run [ptr, ftn]).failed = [.operands] := by decide
example : (run [value, int32]).failed = [.operands] := by decide
example : (run [int32, .typedref]).failed = [.operands] := by decide
example : (run [int32, .param 0]).failed = [.operands] := by decide
example : (run [int32, .param 0]).verdict? = some .invalid := by decide

-- A float64, which is on the stack under the other reading of finding F-042, counts as F. The
-- result is F, as the intermediate types name it.
example : run [.f64, .f64] = .ok (.fallThrough ⟨[.floating]⟩) := by decide

-- What a rejection by the table rests on.
example : (run [ptr, int32]).restsOn shape = [.own .mixedDifference, .own .objectOffset] := by
  decide

end Examples

end Codicil.Sub
