import Codicil.Families.Numeric

/-!
# add — add numeric values (§III.3.1)

The rule asks for two operands on the stack, neither of them an uninitialized `this` or a
controlled-mutability managed pointer, each of one of the six types the operand type tables
name. It then reads Table III.2 for `add`: a box marked ✗, or one whose list of instructions
omits `add`, makes the instruction invalid; a box holding simply a result type admits `add`;
and an admitted box that is shaded makes it unverifiable, unless another clause makes it
invalid. An operand whose type is
an unmanaged pointer type makes it unverifiable too, unless another clause makes it invalid,
where a reading keeps such a type on the stack (finding F-123).

What is left out: the value computed, and which array or object a pointer points into. The
marks of the uninitialized `this` are inputs.

The rule was reconciled from the drafts of two authors, and compared with a third draft,
written before theirs and not shown to them.
-/

namespace Codicil.Add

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
        [ .text (std .III [3, 1] "Stack Transition")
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
        , .text (std .III [1, 8] "paragraph 3 (\"the pointer arithmetic versions of add\")")
        , .text (std .II [14, 4] "the list of arithmetic operations, item 1")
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
               marked ✗, and holds simply a result type or lists add"
      sources :=
        [ .text (std .III [3, 1] "Correctness and Verifiability (\"See Table 2: Binary Numeric Operations.\")")
        , .text (std .III [3, 1] "Description, last sentence")
        , .text (std .III [1, 5] "paragraph 2 (\"Boxes marked ✗ indicate an invalid CIL instruction.\"; \"Boxes with a list of instructions are valid only for those instructions.\") and Table III.2, printed page 302")
        , .text (std .III [1, 1, 4] "sentences 1-2 (\"There are no arithmetic instructions that allow object references as operands\")")
        , .finding (.own .objectOffset) ] }
  | .verifiable =>
    { kind := requires unverifiable
      text := "that box of Table III.2 is not shaded; it gives the result type"
      sources :=
        [ .text (std .III [3, 1] "Correctness and Verifiability")
        , .text (std .III [1, 5] "paragraph 2 (\"Shaded boxes indicate a CIL instruction that is not verifiable.\") and Table III.2, printed page 302")
        , .text (std .III [1, 1, 5] "the sentence after the list (\"None of these operations is allowed in verifiable code.\")")
        , .text (std .III [1, 8] "paragraph 3 (\"the pointer arithmetic versions of add\")") ]
      leftOut := some offsetsLeftOut }
  | .result =>
    { kind := defines
      text := "value1 and value2 are popped, the result type is pushed (int32, int64, native \
               int or F), and control falls through"
      sources :=
        [ .text (std .III [3, 1] "Stack Transition")
        , .text (std .III [3, 1] "Description, sentence 1")
        , .text (std .III [1, 5] "Table III.2, the result types in the boxes")
        , .text (std .I [8, 7] "Definitions, \"The intermediate type of a type T\", rules 1-3")
        , .text LoadsStores.fallsThrough ]
      leftOut := some ("The value computed: \"Overflow is not detected for integral operations\", \
        and \"floating-point overflow returns +inf or -inf\" (§III.3.1, Description)." ++ marksAfter) }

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
  .bind Clause.table (binaryFor .add a b) fun box =>
  .bind Clause.verifiable (white box) fun t =>
  .done Clause.result (.fallThrough (s.withStack (t :: rest)))

def family : Family Clause where
  name := "add"
  forms := ["add"]
  parameters := "none"
  describedIn := std .III [3, 1] "whole section"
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
      , .own .genericOperand, .own .objectOffset, .own .pointerArithmetic
      , .ldind .unmanagedPointer ] = true := by decide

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

-- An accepted add: the two operands go, and what is beneath them stays.
example : run [int32, int32, .null] = .ok (.fallThrough ⟨[int32, .null]⟩) := by decide

-- Table III.2 as the rule reads it, row by row. Each row is for one type of value1, and its
-- six outcomes are for value2 of type int32, int64, native int, F, & and O.
example : row run int32 = [i4, inv, ni, inv, unv, inv] := by decide
example : row run int64 = [inv, i8, inv, inv, inv, inv] := by decide
example : row run nativeInt = [ni, inv, ni, inv, unv, inv] := by decide
example : row run .floating = [inv, inv, inv, fl, inv, inv] := by decide
example : row run ptr = [unv, inv, unv, inv, inv, inv] := by decide
example : row run cls = [inv, inv, inv, inv, inv, inv] := by decide

-- The depth of the stack, on both sides: one item is too few, two are enough. A stack that is
-- too short is not reported as holding an uninitialized this.
example : (run []).failed = [.pop] := by decide
example : (run [int32]).failed = [.pop] := by decide
example : (run [int32]).verdict? = some .invalid := by decide
example : (rule true true ⟨[int32]⟩).run.failed = [.pop] := by decide
example : run [int32, int32] = .ok (.fallThrough ⟨[int32]⟩) := by decide

-- An uninitialized this, in either place (F-120). It is an object reference, so the add is
-- invalid by the table as well. With operands of other types, only to show the clause alone.
example : (rule true false ⟨[cls, int32]⟩).run.failed = [.initialized, .table] := by decide
example : (rule false true ⟨[int32, cls]⟩).run.failed = [.initialized, .table] := by decide
example : (rule true false ⟨[int32, int32]⟩).run.failed = [.initialized] := by decide
example : (rule true false ⟨[int32, int32]⟩).run.verdict? = some .unverifiable := by decide
example : (rule false true ⟨[int32, int32]⟩).run.failed = [.initialized] := by decide

-- A controlled-mutability managed pointer, in either place: invalid. It counts as a &, so the
-- shaded box is reported too.
example : (run [int32, readonlyPtr]).failed = [.notControlled, .verifiable] := by decide
example : (run [readonlyPtr, int32]).failed = [.notControlled, .verifiable] := by decide
example : (run [int32, readonlyPtr]).verdict? = some .invalid := by decide

-- int32 and int64: the box is marked ✗. Two managed pointers: the box does not list add.
example : (run [int64, int32]).failed = [.table] := by decide
example : (run [ptr, ptr]).failed = [.table] := by decide
example : (run [ptr, ptr]).verdict? = some .invalid := by decide

-- A managed pointer and an integer: the box is shaded.
example : (run [int32, ptr]).failed = [.verifiable] := by decide
example : (run [int32, ptr]).verdict? = some .unverifiable := by decide

-- An unmanaged pointer kept as its own type (F-123): unverifiable, in either place.
example : (run [int32, star]).failed = [.addresses] := by decide
example : (run [star, int32]).failed = [.addresses] := by decide
example : (run [int32, star]).verdict? = some .unverifiable := by decide
example : (run [int32, star]).restsOn shape
    = [.own .pointerArithmetic, .ldind .unmanagedPointer] := by decide

-- The clause on unmanaged pointers reads only the two types, so it is reported beside a box
-- marked ✗ and beside an operand that has no kind. The verdict is then invalid.
example : (run [int64, star]).failed = [.addresses, .table] := by decide
example : (run [int64, star]).verdict? = some .invalid := by decide
example : (run [int64, star]).restsOn shape
    = [.own .pointerArithmetic, .ldind .unmanagedPointer, .own .objectOffset] := by decide
example : (run [ftn, star]).failed = [.addresses, .operands] := by decide
example : (run [ftn, star]).verdict? = some .invalid := by decide
example : (run [ftn, star]).restsOn shape
    = [ .own .pointerArithmetic, .ldind .unmanagedPointer, .own .untrackedOperand
      , .own .methodPointer, .own .unmanagedKind, .own .genericOperand ] := by decide

-- What add makes of a value loaded from an argument of type int32* under the three readings
-- of finding F-011: a native int is accepted, and the pointer type is unverifiable.
example : outcome (run [int32, intermediateIn .working star]) = ni := by decide
example : outcome (run [int32, intermediateIn .unmanagedNativeAtIntermediate star]) = ni := by decide
example : outcome (run [int32, intermediateIn .unmanagedAsOwnType star]) = unv := by decide

-- A method pointer has no kind (F-121): invalid, with a managed pointer too.
example : (run [int32, ftn]).failed = [.operands] := by decide
example : (run [ftn, int32]).failed = [.operands] := by decide
example : (run [int32, ftn]).verdict? = some .invalid := by decide
example : (run [ftn, ptr]).failed = [.operands] := by decide
example : (run [ftn, ptr]).verdict? = some .invalid := by decide

-- A user-defined value type, a typed reference (F-007) and a generic parameter (F-129).
example : (run [value, int32]).failed = [.operands] := by decide
example : (run [int32, .typedref]).failed = [.operands] := by decide
example : (run [.param 0, .param 0]).failed = [.operands] := by decide
example : (run [value, int32]).verdict? = some .invalid := by decide

-- An unsigned int32 counts as int32. The result is int32.
example : run [int32, .integer .w32 true] = .ok (.fallThrough ⟨[int32]⟩) := by decide

-- Each type that a location can have and an intermediate type is not, added to itself: it
-- counts as the type the CLI tracks for it, and that type is pushed.
example :
    ([ .integer .w8 false, .integer .w8 true, .integer .w16 false, .integer .w16 true
     , .integer .w32 true, .boolean, .character, .boolEnum 0, .charEnum 0
     , .enumeration 0 .w8 true, .enumeration 0 .w16 false, .enumeration 0 .w32 false
     ] : List Ty).map (fun t => outcome (run [t, t]))
      = [i4, i4, i4, i4, i4, i4, i4, i4, i4, i4, i4, i4] := by decide
example :
    ([.integer .w64 true, .enumeration 0 .w64 false] : List Ty).map (fun t => outcome (run [t, t]))
      = [i8, i8] := by decide
example :
    ([.integer .native true, .enumeration 0 .native true] : List Ty).map
        (fun t => outcome (run [t, t])) = [ni, ni] := by decide
example :
    ([.f32, .f64] : List Ty).map (fun t => outcome (run [t, t])) = [fl, fl] := by decide

-- A rejection read off the table rests on the finding about the row and column of O, which
-- the table clause cites. An accepted add rests on the findings that have a reading which
-- rejects more.
example : (run [int64, int32]).restsOn shape = [.own .objectOffset] := by decide
example : (run [int32, int32]).restsOn shape
    = [ .own .pointerArithmetic, .ldind .unmanagedPointer, .own .unmanagedKind
      , .own .genericOperand ] := by decide

end Examples

end Codicil.Add
