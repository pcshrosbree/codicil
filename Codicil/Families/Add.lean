import Codicil.Family
import Codicil.State
import Codicil.Stack
import Codicil.Tables.Numeric

/-!
# add — add numeric values (§III.3.1)

Written by one reader before the two authors' drafts, and not shown to them. It
is compared with their drafts as a third reading.
-/

namespace Codicil.Add

open Codicil

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## Findings -/

inductive FindingId where
  | untrackedOperand
  deriving DecidableEq, Repr

def FindingId.info : FindingId → Finding
  | .untrackedOperand =>
    { number := 7
      kind := .silent
      about :=
        [ std .III [1, 5] "paragraph 1 and Table III.2"
        , std .I [12, 1] "the sentence beginning \"User-defined value types can appear\""
        , std .I [8, 2, 1, 1] "the paragraph on System.TypedReference, sentence 2"
        , .augment "Ref Fields" "I.8.2.1.1 Managed pointers and related types" .I [8, 2, 1, 1] ]
      summary := "The operand type tables have rows and columns for six types. Neither a \
        user-defined value type nor a typed reference on the stack has a row or column. \
        §I.12.1 says of user-defined value types that \"the only built-in operations on them \
        are those that compute their address and copy them between the stack and memory\", \
        which leaves arithmetic out. But no place says whether an arithmetic instruction \
        applied to such an operand is invalid or only unverifiable. Of a typed reference \
        §I.8.2.1.1 says that \"Typed references have the same restrictions as byrefs\", and \
        the augments document, under \"Ref Fields\", rewords that sentence to call them \
        byref-like types. Neither passage says what arithmetic on a typed reference is."
      workingChoice := "An operand whose type has no row or column in the table makes the \
        instruction invalid, like a cell marked ✗."
      convention := some .C2
      alternatives :=
        [ { reading := "Such an operand makes the instruction unverifiable, and not invalid: \
              the tables mark what is invalid, and they do not mark this."
            effect := .verdictOnly } ] }

instance : Findings FindingId where
  info := FindingId.info
  all := [.untrackedOperand]

/-! ## Clauses -/

inductive Clause where
  | stack | tracked | valid | verifiable | result
  deriving DecidableEq, Repr

private def table : Place := std .III [1, 5] "Table III.2: Binary Numeric Operations"

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo FindingId
  | .stack =>
    { kind := requires invalid
      text := "the stack holds at least two items, value1 and value2"
      sources :=
        [ .text (std .III [3, 1] "Stack Transition")
        , .text (std .III [1, 8] "paragraph 5 (\"Correct CIL generation always requires \
            guaranteeing that the top items on the stack correspond to the types shown in the \
            stack transition diagram.\")") ] }
  | .tracked =>
    { kind := requires invalid
      text := "each operand has one of the six types tracked by the CLI"
      sources :=
        [ .text (std .III [1, 5] "paragraph 1")
        , .text (std .I [12, 1] "the sentence beginning \"User-defined value types can \
            appear\"")
        , .finding .untrackedOperand ] }
  | .valid =>
    { kind := requires invalid
      text := "the cell of Table III.2 for the two operand types is not marked ✗, and is \
               not restricted to instructions other than add"
      sources :=
        [ .text (std .III [3, 1] "Correctness and Verifiability")
        , .text table
        , .text (std .III [1, 5] "paragraph 2 (\"Boxes marked ✗ indicate an invalid CIL \
            instruction.\")") ] }
  | .verifiable =>
    { kind := requires unverifiable
      text := "the cell of Table III.2 for the two operand types is not shaded"
      sources :=
        [ .text (std .III [3, 1] "Correctness and Verifiability")
        , .text table
        , .text (std .III [1, 5] "paragraph 2 (\"Shaded boxes indicate a CIL instruction \
            that is not verifiable.\")") ] }
  | .result =>
    { kind := defines
      text := "both operands are popped and the result type given by Table III.2 is pushed"
      sources := [ .text (std .III [3, 1] "Stack Transition"), .text table ] }

instance : Clauses Clause FindingId where
  info := Clause.info
  all := [.stack, .tracked, .valid, .verifiable, .result]

/-! ## The rule

The rule takes two functions on types: `kind`, giving the type tracked by the CLI
for a stack type, if it is one of the six of §III.1.5; and `ofNum`, giving the
stack type for a numeric type. value2 is on top of the stack, and value1 beneath
it. -/

/-- The types tracked by the CLI for two operands, if both have one. -/
def kinds {Ty : Type} (kind : Ty → Option Kind) (value1 value2 : Ty) : Option (Kind × Kind) :=
  match kind value1, kind value2 with
  | some k1, some k2 => some (k1, k2)
  | _, _ => none

def shape : Shape Clause :=
  .bind .stack <|
  .bind .tracked <|
  .bind .valid <|
  .bind .verifiable <|
  .done .result

def rule {Ty : Type} (kind : Ty → Option Kind) (ofNum : Num → Ty) (s : State Ty) :
    Rule Clause (Succ Ty) shape :=
  .bind Clause.stack (top2 s.stack) fun (value2, value1, rest) =>
  .bind Clause.tracked (kinds kind value1 value2) fun (a, b) =>
  .bind Clause.valid (addCell a b).valid? fun cell =>
  .bind Clause.verifiable cell fun r =>
  .done Clause.result (.fallThrough (s.withStack (ofNum r :: rest)))

def family : Family Clause where
  name := "add"
  forms := ["add"]
  parameters := "none"
  describedIn := std .III [3, 1] "whole section"
  shape := shape
  authorship := .thirdDraft

/-! ## Checks on the form -/

theorem eachClauseOnce : family.eachClauseOnce = true := by decide
theorem noStrayClause : family.noStrayClause = true := by decide
theorem sourced : family.sourced = true := by decide
theorem wellKinded : shape.wellKinded = true := by decide
theorem findingsCited : family.findingsCited = true := by decide
theorem findingsHaveReadings : Codicil.findingsHaveReadings FindingId = true := by decide
theorem rulingsChooseAReading : Codicil.rulingsChooseAReading FindingId = true := by decide

/-- No validity clause of this rule needs a verifiability clause. -/
theorem crossVerdict : shape.crossVerdict = [] := by decide

/-! ## Examples

These run the checker on a toy type system, and Lean's kernel checks each by
evaluation. A passing example shows only that the checker agrees with what its
author expected. -/

namespace Examples

inductive Toy where
  | int32 | int64 | nativeInt | float | object | value | byref
  deriving DecidableEq, Repr

def toyKind : Toy → Option Kind
  | .int32 => some (.num .int32)
  | .int64 => some (.num .int64)
  | .nativeInt => some (.num .nativeInt)
  | .float => some (.num .F)
  | .object => some .obj
  | .byref => some .byref
  | .value => none

def toyOfNum : Num → Toy
  | .int32 => .int32 | .int64 => .int64 | .nativeInt => .nativeInt | .F => .float

/-- The stack is written top first: `run [value2, value1, …]`. -/
def run (stack : List Toy) : Result Clause (Succ Toy) := (rule toyKind toyOfNum ⟨stack⟩).run

example : run [.int32, .int32, .object] = .ok (.fallThrough ⟨[.int32, .object]⟩) := by decide
example : run [.nativeInt, .int32] = .ok (.fallThrough ⟨[.nativeInt]⟩) := by decide

-- int32 and int64: the cell is marked ✗. Whether the cell is shaded is asked only of a
-- cell that admits the instruction, so only the first table clause is reported.
example : (run [.int64, .int32]).failed = [.valid] := by decide
example : (run [.int64, .int32]).verdict? = some .invalid := by decide

-- A managed pointer and an int32: the cell is shaded. Correct CIL, not verifiable.
example : (run [.int32, .byref]).failed = [.verifiable] := by decide
example : (run [.int32, .byref]).verdict? = some .unverifiable := by decide

-- Stack depth, on both sides: two items are needed.
example : (run [.int32]).failed = [.stack] := by decide
example : (run []).failed = [.stack] := by decide

-- A value type has no row in the table.
example : (run [.value, .int32]).failed = [.tracked] := by decide
example : (run [.value, .int32]).restsOn shape = [.untrackedOperand] := by decide

-- A rejection read off the table rests on the text alone.
example : (run [.int64, .int32]).restsOn shape = [] := by decide
example : (run [.int64, .int32]).basis shape = .text := by decide

-- An accepted add rests on the text alone.
example : (run [.int32, .int32]).restsOn shape = [] := by decide

end Examples

end Codicil.Add
