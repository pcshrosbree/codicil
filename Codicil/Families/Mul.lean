import Codicil.Families.Numeric

/-!
# mul — multiply values (§III.3.48)

The rule asks for two operands on the stack, neither of them an uninitialized `this`, each of one
of the six types the operand type tables name, and reads Table III.2 for `mul`. No box that admits
`mul` is shaded (`Numeric.mul_not_shaded`), so no clause on the shading is needed. None is for a &,
so a controlled-mutability managed pointer is rejected by the table.

What is left out: the value computed. The marks of the uninitialized `this` are inputs.
-/

namespace Codicil.Mul

open Codicil Codicil.Types Codicil.Numeric

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## Clauses -/

inductive Clause where
  | pop | initialized | operands | table | result
  deriving DecidableEq, Repr

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo Numeric.FindingId
  | .pop =>
    { kind := requires invalid
      text := "the stack holds at least two items, value1 and above it value2"
      sources :=
        [ .text (std .III [3, 48] "Stack Transition")
        , .text LoadsStores.diagramOfTwo
        , .text LoadsStores.stackHolds ] }
  | .initialized =>
    { kind := requires unverifiable
      text := "neither value1 nor value2 is an uninitialized this"
      sources := initializedSources
      leftOut := some marksLeftOut }
  | .operands =>
    { kind := requires invalid
      text := "value1 and value2 each have one of the six types tracked by the CLI (int32, \
               int64, native int, F, &, O); a type of a location counts as the type that loading it gives"
      sources := kindSources }
  | .table =>
    { kind := requires invalid
      text := "the box of Table III.2 for the types of value1 (row) and value2 (column) is not \
               marked ✗, and holds simply a result type; it gives the result type"
      sources :=
        [ .text (std .III [3, 48] "Correctness and Verifiability (\"See Table 2: Binary Numeric Operations.\")")
        , .text (std .III [3, 48] "Description, paragraph 3")
        , .text (std .III [1, 5] "paragraph 2 (\"Boxes marked ✗ indicate an invalid CIL instruction.\"; \"Boxes with a list of instructions are valid only for those instructions.\") and Table III.2, printed page 302")
        , .text (std .III [1, 1, 1] "the items \"4-byte integers\" and \"Native-size integers\"")
        , .text LoadsStores.controlledUses
        , .finding .sameType ]
      leftOut := some "No box that admits mul is shaded, so no clause asks that it be verifiable. The restriction on controlled-mutability managed pointers (§III.1.8.1.2.2) has no clause of its own: \
        no box for a & admits mul." }
  | .result =>
    { kind := defines
      text := "value1 and value2 are popped, the result type is pushed (int32, int64, native \
               int or F), and control falls through"
      sources :=
        [ .text (std .III [3, 48] "Stack Transition")
        , .text (std .III [3, 48] "Description, sentence 1")
        , .text (std .III [1, 5] "Table III.2, the result types in the boxes")
        , .text (std .I [8, 7] "Definitions, \"The intermediate type of a type T\", rules 1-3")
        , .text LoadsStores.fallsThrough ]
      leftOut := some ("The value computed: \"Integral operations silently truncate the upper bits on overflow\", \
        and \"For floating-point types, 0 × infinity = NaN\" (§III.3.48, Description)." ++ marksAfter) }

instance : Clauses Clause Numeric.FindingId where
  info := Clause.info
  all := [.pop, .initialized, .operands, .table, .result]

/-! ## The rule -/

def shape : Shape Clause :=
  .bind .pop <|
  .test .initialized <|
  .bind .operands <|
  .bind .table <|
  .done .result

/-- `topIsUninitThis`: value2, on top of the stack, is an uninitialized `this`;
`belowIsUninitThis`: value1, below it, is one; `s`: the state before the instruction. -/
def rule (topIsUninitThis belowIsUninitThis : Bool) (s : State Ty) :
    Rule Clause (Succ Ty) shape :=
  .bind Clause.pop (top2 s.stack) fun (value2, value1, rest) =>
  .test Clause.initialized (topIsUninitThis = false ∧ belowIsUninitThis = false) <|
  .bind Clause.operands (kindsOf value1 value2) fun (a, b) =>
  .bind Clause.table ((binaryFor .mul a b).bind white) fun t =>
  .done Clause.result (.fallThrough (s.withStack (t :: rest)))

def family : Family Clause where
  name := "mul"
  forms := ["mul"]
  parameters := "none"
  describedIn := std .III [3, 48] "whole section"
  shape := shape
  authorship := .blind

/-! ## Checks on the form -/

theorem eachClauseOnce : family.eachClauseOnce = true := by decide
theorem noStrayClause : family.noStrayClause = true := by decide
theorem sourced : family.sourced = true := by decide
theorem wellKinded : shape.wellKinded = true := by decide
theorem findingsCited :
    family.findingsCited
      [ .uninitThis, .untrackedOperand, .methodPointer, .unmanagedKind, .genericOperand
      , .sameType ] = true := by decide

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

-- An accepted mul: the two operands go, and what is beneath them stays.
example : run [int32, int32, .null] = .ok (.fallThrough ⟨[int32, .null]⟩) := by decide

-- Table III.2 as the rule reads it, row by row. Each row is for one type of value1, and its
-- six outcomes are for value2 of type int32, int64, native int, F, & and O.
example : row run int32 = [i4, inv, ni, inv, inv, inv] := by decide
example : row run int64 = [inv, i8, inv, inv, inv, inv] := by decide
example : row run nativeInt = [ni, inv, ni, inv, inv, inv] := by decide
example : row run .floating = [inv, inv, inv, fl, inv, inv] := by decide
example : row run ptr = [inv, inv, inv, inv, inv, inv] := by decide
example : row run cls = [inv, inv, inv, inv, inv, inv] := by decide

-- The depth of the stack, on both sides: one item is too few, two are enough.
example : (run []).failed = [.pop] := by decide
example : (run [int32]).failed = [.pop] := by decide
example : (run [int32]).verdict? = some .invalid := by decide
example : (rule true true ⟨[int32]⟩).run.failed = [.pop] := by decide
example : run [int32, int32] = .ok (.fallThrough ⟨[int32]⟩) := by decide

-- An uninitialized this, in either place (F-120). It is an object reference, so the
-- instruction is invalid by the table as well. With operands of other types, only to show the
-- clause alone.
example : (rule true false ⟨[cls, int32]⟩).run.failed = [.initialized, .table] := by decide
example : (rule false true ⟨[int32, cls]⟩).run.failed = [.initialized, .table] := by decide
example : (rule true false ⟨[int32, int32]⟩).run.failed = [.initialized] := by decide
example : (rule false true ⟨[int32, int32]⟩).run.failed = [.initialized] := by decide
example : (rule false true ⟨[int32, int32]⟩).run.verdict? = some .unverifiable := by decide

-- A managed pointer, a controlled-mutability one included: the box is marked ✗ or does not
-- list the instruction. No clause of its own rejects the second.
example : (run [int32, ptr]).failed = [.table] := by decide
example : (run [int32, readonlyPtr]).failed = [.table] := by decide
example : (run [int32, readonlyPtr]).verdict? = some .invalid := by decide

-- An unmanaged pointer kept as its own type counts as a native int (F-122). The ban on pointer
-- arithmetic is on add and sub only (F-123).
example : run [int32, star] = .ok (.fallThrough ⟨[nativeInt]⟩) := by decide

-- A method pointer (F-121), a value type and a typed reference (F-007), and a generic
-- parameter (F-129) have no kind: invalid.
example : (run [int32, ftn]).failed = [.operands] := by decide
example : (run [value, int32]).failed = [.operands] := by decide
example : (run [int32, .typedref]).failed = [.operands] := by decide
example : (run [int32, .param 0]).failed = [.operands] := by decide
example : (run [int32, .param 0]).verdict? = some .invalid := by decide

-- int32 with native int is accepted, against the informative §I.12.1.4 (F-126).
example : run [nativeInt, int32] = .ok (.fallThrough ⟨[nativeInt]⟩) := by decide
example : (run [nativeInt, int32]).restsOn shape = [.unmanagedKind, .genericOperand, .sameType] := by
  decide

-- A bool counts as int32.
example : run [int32, .boolean] = .ok (.fallThrough ⟨[int32]⟩) := by decide


end Examples

end Codicil.Mul
