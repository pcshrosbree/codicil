import Codicil.Families.Numeric

/-!
# shl — shift integer left (§III.3.58)

The rule asks for two operands on the stack, neither of them an uninitialized `this`, each of one
of the six types the operand type tables name, and reads Table III.6. The section's Correctness
and Verifiability paragraph names Table III.5 instead, and the two tables disagree (finding
F-127). No box of Table III.6 is shaded, so no clause on the shading is needed. Every box for a
& is marked ✗, so a controlled-mutability managed pointer is rejected by the table.

What is left out: the value computed. The marks of the uninitialized `this` are inputs.
-/

namespace Codicil.Shl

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
      text := "the stack holds at least two items, value and above it shiftAmount"
      sources :=
        [ .text (std .III [3, 58] "Stack Transition")
        , .text LoadsStores.diagramOfTwo
        , .text LoadsStores.stackHolds ] }
  | .initialized =>
    { kind := requires unverifiable
      text := "neither value nor shiftAmount is an uninitialized this"
      sources := initializedSources
      leftOut := some marksLeftOut }
  | .operands =>
    { kind := requires invalid
      text := "value and shiftAmount each have one of the six types tracked by the CLI (int32, \
               int64, native int, F, &, O); a type of a location counts as the type that loading it gives"
      sources := kindSources }
  | .table =>
    { kind := requires invalid
      text := "the box of Table III.6 for the types of value (To Be Shifted) and shiftAmount \
               (Shift-By) is not marked ✗; it gives the result type"
      sources :=
        [ .text (std .III [3, 58] "Description, sentences 1, 2 and 4 (\"shiftAmount is of type int32 or native int.\"; \"See Table III.6: Shift Operations for details of which operand types are allowed, and their corresponding result type.\")")
        , .text (std .III [3, 58] "Correctness and Verifiability (\"See Table 5: Integer Operations.\")")
        , .text (std .III [1, 5] "the paragraph before Table III.5, sentence 6 (\"The shl and shr instructions return the same type as their first operand, and their second operand shall be of type int32 or native int.\")")
        , .text (std .III [1, 5] "the paragraph before Table III.6 (\"Boxes marked ✗ indicate invalid CIL sequences. All other boxes denote verifiable combinations of operand.\") and Table III.6, printed pages 303-304")
        , .text LoadsStores.controlledUses
        , .finding .shiftTable
        , .finding .sameType ]
      leftOut := some "No box of Table III.6 is shaded, so no clause asks that it be verifiable. The restriction on controlled-mutability managed pointers (§III.1.8.1.2.2) has no clause of its own: \
        every box for a & is marked ✗." }
  | .result =>
    { kind := defines
      text := "value and shiftAmount are popped, the result type is pushed (that of value), and \
               control falls through"
      sources :=
        [ .text (std .III [3, 58] "Stack Transition")
        , .text (std .III [3, 58] "Description, sentence 1")
        , .text (std .III [1, 5] "Table III.6, the result types in the boxes")
        , .text (std .I [8, 7] "Definitions, \"The intermediate type of a type T\", rules 1-3")
        , .text LoadsStores.fallsThrough
        , .finding .shiftTable ]
      leftOut := some ("The value computed, with zeros shifted in. It \"is unspecified if shiftAmount is greater \
        than or equal to the width of value\" (§III.3.58, Description). The paragraph before \
        Table III.6 says so of an operand \"larger than the width\" only (finding F-133). \
        Verification \"does not take advantage of any data values\" (§III.1.8.1.1)." ++ marksAfter) }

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

/-- `topIsUninitThis`: shiftAmount, on top of the stack, is an uninitialized `this`;
`belowIsUninitThis`: value, below it, is one; `s`: the state before the instruction. -/
def rule (topIsUninitThis belowIsUninitThis : Bool) (s : State Ty) :
    Rule Clause (Succ Ty) shape :=
  .bind Clause.pop (top2 s.stack) fun (shiftAmount, value, rest) =>
  .test Clause.initialized (topIsUninitThis = false ∧ belowIsUninitThis = false) <|
  .bind Clause.operands (kindsOf value shiftAmount) fun (a, b) =>
  .bind Clause.table ((shiftTable a b).bind stackType) fun t =>
  .done Clause.result (.fallThrough (s.withStack (t :: rest)))

def family : Family Clause where
  name := "shl"
  forms := ["shl"]
  parameters := "none"
  describedIn := std .III [3, 58] "whole section"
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
      , .shiftTable, .sameType ] = true := by decide

/-- No validity clause of this rule needs a verifiability clause. -/
theorem crossVerdict : shape.crossVerdict = [] := by decide

/-! ## Examples

They run the checker, and Lean's kernel checks each by evaluation. A passing example shows
only that the checker agrees with what its author expected. A stack is written top first:
`[shiftAmount, value, …]`. -/

namespace Examples

open Numeric.Examples

/-- The rule on a stack, with no operand marked as an uninitialized `this`. -/
def run (stack : List Ty) : Result Clause (Succ Ty) := (rule false false ⟨stack⟩).run

-- An accepted shl: the two operands go, and what is beneath them stays.
example : run [int32, int32, .null] = .ok (.fallThrough ⟨[int32, .null]⟩) := by decide

-- Table III.6 as the rule reads it, row by row. Each row is for one type of value, and its
-- six outcomes are for shiftAmount of type int32, int64, native int, F, & and O.
example : row run int32 = [i4, inv, i4, inv, inv, inv] := by decide
example : row run int64 = [i8, inv, i8, inv, inv, inv] := by decide
example : row run nativeInt = [ni, inv, ni, inv, inv, inv] := by decide
example : row run .floating = [inv, inv, inv, inv, inv, inv] := by decide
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

-- Where Table III.5 would answer otherwise (F-127): int32 by native int, int64 by int32, and
-- int64 by int64.
example : run [nativeInt, int32] = .ok (.fallThrough ⟨[int32]⟩) := by decide
example : run [int32, int64] = .ok (.fallThrough ⟨[int64]⟩) := by decide
example : (run [int64, int64]).failed = [.table] := by decide
example : (run [int64, int64]).verdict? = some .invalid := by decide
example : (run [int64, int64]).restsOn shape = [.shiftTable, .sameType] := by decide


end Examples

end Codicil.Shl
