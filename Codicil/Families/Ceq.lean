import Codicil.Families.Numeric

/-!
# ceq — compare equal (§III.3.21)

The rule asks for two operands on the stack, neither of them an uninitialized `this` or a
controlled-mutability managed pointer, each of one of the six types the operand type tables
name. It then reads Table III.4 for `ceq`: a box marked ✗ makes the instruction invalid, and a
shaded one makes it unverifiable. It pushes an int32.

What is left out: the outcome of the comparison. The marks of the uninitialized `this` are
inputs.
-/

namespace Codicil.Ceq

open Codicil Codicil.Types Codicil.Numeric
open Codicil.LoadsStores (controlled)

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## Clauses -/

inductive Clause where
  | pop | initialized | notControlled | operands | table | verifiable | result
  deriving DecidableEq, Repr

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo Numeric.FindingId
  | .pop =>
    { kind := requires invalid
      text := "the stack holds at least two items, value1 and above it value2"
      sources :=
        [ .text (std .III [3, 21] "Stack Transition")
        , .text (std .III [3, 21] "Correctness (\"Correct CIL provides two values on the stack\")")
        , .text LoadsStores.diagramOfTwo
        , .text LoadsStores.stackHolds ] }
  | .initialized =>
    { kind := requires unverifiable
      text := "neither value1 nor value2 is an uninitialized this"
      sources := initializedSources
      leftOut := some marksLeftOut }
  | .notControlled =>
    { kind := requires invalid
      text := "neither value1 nor value2 is a controlled-mutability managed pointer"
      sources := [ .text LoadsStores.controlledUses ] }
  | .operands =>
    { kind := requires invalid
      text := "value1 and value2 each have one of the six types tracked by the CLI (int32, \
               int64, native int, F, &, O); a type of a location counts as the type that loading it gives"
      sources := kindSources ++ objectSources }
  | .table =>
    { kind := requires invalid
      text := "the box of Table III.4 for the types of value1 and value2 is not marked ✗, and is \
               a check mark or lists ceq"
      sources :=
        [ .text (std .III [3, 21] "Correctness (\"Correct CIL provides two values on the stack whose types match those specified in Table 4: Binary Comparison or Branch Operations\")")
        , .text (std .III [3, 21] "Description, paragraph 3")
        , .text (std .III [1, 5] "the paragraph before Table III.4 (\"Boxes marked ✓ indicate that all instructions are valid for that combination of operand types. Boxes marked ✗ indicate invalid CIL sequences.\"; \"Boxes with a list of instructions are valid only for those instructions.\") and Table III.4, printed pages 302-303")
        , .text (std .III [1, 1, 4] "sentence 2 (\"the only comparison operations permitted are equality and inequality between two object references\")")
        , .text (std .I [12, 1, 1, 2] "paragraph 1 (\"references shall only be used on operations that indicate that they operate on reference types (e.g., ceq and ldind.ref)\")")
        , .finding .sameType ]
      leftOut := some "Footnote 1 of the table, on two managed pointers that do not point into \
        the same array, excepts ceq by name. Footnote 2 is about cgt.un (finding F-134)." }
  | .verifiable =>
    { kind := requires unverifiable
      text := "that box of Table III.4 is not shaded"
      sources :=
        [ .text (std .III [1, 5] "the paragraph before Table III.4 (\"Shaded boxes boxes indicate a CIL instruction that is not verifiable.\") and Table III.4, printed pages 302-303")
        , .text (std .III [3, 21] "Verifiability (\"There are no additional verification requirements.\")")
        , .finding .ceqShading ] }
  | .result =>
    { kind := defines
      text := "value1 and value2 are popped, int32 is pushed, and control falls through"
      sources :=
        [ .text (std .III [3, 21] "Stack Transition")
        , .text (std .III [3, 21] "Description, paragraph 1 (\"then 1 (of type int32) is pushed on the stack. Otherwise, 0 (of type int32) is pushed on the stack.\")")
        , .text (std .I [8, 7] "Definitions, \"The intermediate type of a type T\", rule 1")
        , .text LoadsStores.fallsThrough ]
      leftOut := some ("The value computed, 1 or 0. \"For floating-point numbers, ceq will return \
        0 if the numbers are unordered (either or both are NaN). The infinite values are equal \
        to themselves.\" (§III.3.21, Description)" ++ marksAfter) }

instance : Clauses Clause Numeric.FindingId where
  info := Clause.info
  all := [.pop, .initialized, .notControlled, .operands, .table, .verifiable, .result]

/-! ## The rule -/

def shape : Shape Clause :=
  .bind .pop <|
  .test .initialized <|
  .test .notControlled <|
  .bind .operands <|
  .bind .table <|
  .test .verifiable <|
  .done .result

/-- `topIsUninitThis`: value2, on top of the stack, is an uninitialized `this`;
`belowIsUninitThis`: value1, below it, is one; `s`: the state before the instruction. -/
def rule (topIsUninitThis belowIsUninitThis : Bool) (s : State Ty) :
    Rule Clause (Succ Ty) shape :=
  .bind Clause.pop (top2 s.stack) fun (value2, value1, rest) =>
  .test Clause.initialized (topIsUninitThis = false ∧ belowIsUninitThis = false) <|
  .test Clause.notControlled (controlled value1 = false ∧ controlled value2 = false) <|
  .bind Clause.operands (kindsOf value1 value2) fun (a, b) =>
  .bind Clause.table (compareFor .ceq a b) fun box =>
  .test Clause.verifiable (box.shaded = false) <|
  .done Clause.result (.fallThrough (s.withStack (int32 :: rest)))

def family : Family Clause where
  name := "ceq"
  forms := ["ceq"]
  parameters := "none"
  describedIn := std .III [3, 21] "whole section"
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
      , .sameType, .ceqShading ] = true := by decide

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

-- An accepted ceq: the two operands go, and what is beneath them stays.
example : run [.floating, .floating, .null] = .ok (.fallThrough ⟨[int32, .null]⟩) := by decide

-- Table III.4 as the rule reads it, row by row. Each row is for one type of value1, and its
-- six outcomes are for value2 of type int32, int64, native int, F, & and O.
example : row run int32 = [i4, inv, i4, inv, inv, inv] := by decide
example : row run int64 = [inv, i4, inv, inv, inv, inv] := by decide
example : row run nativeInt = [i4, inv, i4, inv, unv, inv] := by decide
example : row run .floating = [inv, inv, inv, i4, inv, inv] := by decide
example : row run ptr = [inv, inv, unv, inv, i4, inv] := by decide
example : row run cls = [inv, inv, inv, inv, inv, i4] := by decide

-- The depth of the stack, on both sides: one item is too few, two are enough.
example : (run []).failed = [.pop] := by decide
example : (run [int32]).failed = [.pop] := by decide
example : (run [int32]).verdict? = some .invalid := by decide
example : (rule true true ⟨[cls]⟩).run.failed = [.pop] := by decide
example : run [int32, int32] = .ok (.fallThrough ⟨[int32]⟩) := by decide

-- An uninitialized this compared with a null, as ldarg.0, ldnull and ceq do in a constructor
-- before the base class constructor is called: unverifiable, by the working choice of finding
-- F-120. Without the mark, which is what its first other reading would come to, it is accepted.
example : (rule false true ⟨[.null, cls]⟩).run.failed = [.initialized] := by decide
example : (rule false true ⟨[.null, cls]⟩).run.verdict? = some .unverifiable := by decide
example : (rule false true ⟨[.null, cls]⟩).run.restsOn shape = [.uninitThis] := by decide
example : (rule true false ⟨[cls, .null]⟩).run.failed = [.initialized] := by decide
example : run [.null, cls] = .ok (.fallThrough ⟨[int32]⟩) := by decide

-- A controlled-mutability managed pointer, in either place: invalid.
example : (run [readonlyPtr, ptr]).failed = [.notControlled] := by decide
example : (run [ptr, readonlyPtr]).failed = [.notControlled] := by decide
example : (run [readonlyPtr, ptr]).verdict? = some .invalid := by decide

-- int32 and &: the box is marked ✗. native int and &: it is shaded (F-128).
example : (run [ptr, int32]).failed = [.table] := by decide
example : (run [ptr, int32]).verdict? = some .invalid := by decide
example : (run [ptr, nativeInt]).failed = [.verifiable] := by decide
example : (run [ptr, nativeInt]).verdict? = some .unverifiable := by decide
example : (run [ptr, nativeInt]).restsOn shape = [.ceqShading] := by decide

-- Two managed pointers may point to different types. An object reference is a class, an
-- interface, an array, a null, or a boxed value or generic parameter.
example : run [.byref int64, ptr] = .ok (.fallThrough ⟨[int32]⟩) := by decide
example : run [.array .vector int32, .named .iface 2 .nil] = .ok (.fallThrough ⟨[int32]⟩) := by
  decide
example : run [.null, .boxed value] = .ok (.fallThrough ⟨[int32]⟩) := by decide
example : run [.null, .boxed (.param 1)] = .ok (.fallThrough ⟨[int32]⟩) := by decide

-- Two method pointers, or one and a native int: invalid (F-121).
example : (run [ftn, ftn]).failed = [.operands] := by decide
example : (run [ftn, ftn]).verdict? = some .invalid := by decide
example : (run [nativeInt, ftn]).failed = [.operands] := by decide
example : (run [ftn, int32]).failed = [.operands] := by decide

-- A generic parameter (F-129), and a value type and a typed reference (F-007): invalid.
example : (run [.null, .param 1]).failed = [.operands] := by decide
example : (run [.null, .param 1]).verdict? = some .invalid := by decide
example : (run [value, value]).failed = [.operands] := by decide
example : (run [.typedref, .typedref]).failed = [.operands] := by decide

-- Two unmanaged pointers kept as their own types count as native int (F-122).
example : run [star, star] = .ok (.fallThrough ⟨[int32]⟩) := by decide

-- A typed reference has no boxed form (R-002), so boxed typedref is not a type the stack
-- holds, and has no kind. Nor has the boxed form of a class.
example : (run [.null, .boxed .typedref]).failed = [.operands] := by decide
example : (run [.null, .boxed .typedref]).verdict? = some .invalid := by decide
example : (run [.null, .boxed cls]).failed = [.operands] := by decide

end Examples

end Codicil.Ceq
