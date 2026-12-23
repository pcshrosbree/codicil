import Codicil.Families.Branches

/-!
# throw — throw an exception (§III.4.31)

The rule asks for an object reference on the stack that is no uninitialized `this`. The null type
and boxed types are among the object references. Its Correctness paragraph says so, and by convention
C-1 any other operand is invalid: a value of a user-defined value type and a typed reference are, and
finding F-201 does not ask the question for `throw`. `throw` may stand anywhere in a method. Control goes
to the exception mechanism, and no instruction of the method follows that the rule can name.

`throw` takes no managed pointer, so the rule has no clause on the controlled-mutability managed
pointer. The mark of the uninitialized `this` is an input.

What is left out: which filter or handler control arrives at, and with what stack.
-/

namespace Codicil.Throw

open Codicil Codicil.Types Codicil.Branches

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## Clauses -/

inductive Clause where
  | anywhere | pop | initialized | operand | result
  deriving DecidableEq, Repr

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo Cited
  | .anywhere =>
    { kind := allows
      text := "throw may stand anywhere in the method, a filter or a handler included"
      sources :=
        [ .text (std .I [12, 4, 2, 8, 2, 1] "source, rule 1, and target, rule 1")
        , .text (std .III [3, 34] "Description, paragraph 3 (\"Control cannot be transferred out of a filter block except through the use of a throw instruction or executing the final endfilter instruction.\")")
        , .text (std .III [3, 35] "Description, paragraph 4 (\"Control cannot be transferred out of a finally (or fault) block except through the use of a throw instruction\")")
        , .finding (.exceptions .finallyLastInstruction) ] }
  | .pop =>
    { kind := requires invalid
      text := "the stack holds an item, the object to throw"
      sources :=
        [ .text (std .III [4, 31] "Stack Transition")
        , .text LoadsStores.diagram
        , .text LoadsStores.stackHolds ] }
  | .initialized =>
    { kind := requires unverifiable
      text := "the object is not an uninitialized this"
      sources := initializedSources
      leftOut := some Numeric.marksLeftOut }
  | .operand =>
    { kind := requires invalid
      text := "the item is an object reference; a null and a boxed value are object references"
      sources :=
        [ .text (std .III [4, 31] "Correctness (\"Correct CIL ensures that object is always either null or an object reference (i.e., of type O).\")")
        , .text (std .III [4, 31] "Description, sentence 1 (\"The throw instruction throws the exception object (type O) on the stack and empties the stack.\")") ]
        ++ kindPlaces ++ objectPlaces ++
        [ .finding (.numeric .genericOperand) ]
      leftOut := some "The note in the Description, that the CLS describes a class that shall be \
        used for language interoperability, is informative, and no condition of the CLI." }
  | .result =>
    { kind := defines
      text := "the stack is emptied, and control goes to the exception mechanism; there is no fall \
        through"
      sources :=
        [ .text (std .III [4, 31] "Description, sentence 1")
        , .text (std .III [1, 8, 1, 1] "the paragraph beginning \"With the exception of the unconditional branch instructions\", sentence 1")
        , .text noFallThrough ]
      leftOut := some "Which filter or handler control arrives at, and with what stack, is for the \
        judgment on control flow in a whole method. The stack transition diagram shows the items \
        beneath the \
        object left on the stack, where the Description says that the stack is emptied. The rule \
        names no successor, so the two do not differ here." }

instance : Clauses Clause Cited where
  info := Clause.info
  all := [.anywhere, .pop, .initialized, .operand, .result]

/-! ## The rule -/

def shape : Shape Clause :=
  .note .anywhere <|
  .bind .pop <|
  .test .initialized <|
  .test .operand <|
  .done .result

/-- `topIsUninitThis`: the object is an uninitialized `this`; `s`: the state before the
instruction. -/
def rule (topIsUninitThis : Bool) (s : State Ty) : Rule Clause (Succ Ty) shape :=
  .note Clause.anywhere <|
  .bind Clause.pop (top1 s.stack) fun (object, _) =>
  .test Clause.initialized (topIsUninitThis = false) <|
  .test Clause.operand (kindIn [.object] object = true) <|
  .done Clause.result exits

def family : Family Clause where
  name := "throw"
  forms := ["throw"]
  parameters := "none"
  describedIn := std .III [4, 31] "whole section"
  shape := shape
  authorship := .blind

/-! ## Checks on the form -/

theorem eachClauseOnce : family.eachClauseOnce = true := by decide
theorem noStrayClause : family.noStrayClause = true := by decide
theorem sourced : family.sourced = true := by decide
theorem wellKinded : shape.wellKinded = true := by decide
theorem findingsCited :
    family.findingsCited
      [ .exceptions .finallyLastInstruction, .own .uninitThis, .numeric .genericOperand ] = true := by decide

/-- No validity clause of this rule needs a verifiability clause. -/
theorem crossVerdict : shape.crossVerdict = [] := by decide

/-! ## Examples

They run the checker, and Lean's kernel checks each by evaluation. A passing example shows
only that the checker agrees with what its author expected. A stack is written top first. -/

namespace Examples

open Codicil.Numeric.Examples (cls ptr readonlyPtr star ftn value columns)
open Branches.Examples

/-- The rule on a stack, with the object not marked as an uninitialized `this`. -/
def run (stack : List Ty) : Result Clause (Succ Ty) := (rule false ⟨stack⟩).run

-- Accepted, whatever is beneath the object: no successor in the method.
example : run [cls] = .ok ⟨none, []⟩ := by decide
example : run [.null, Numeric.int32] = .ok ⟨none, []⟩ := by decide
example : run [.boxed value] = .ok ⟨none, []⟩ := by decide
example : run [.boxed (.param 0)] = .ok ⟨none, []⟩ := by decide
example : run [.array .vector Numeric.int32] = .ok ⟨none, []⟩ := by decide

-- An accepted throw rests on the readings that reject more: that every path through a finally
-- handler end in endfinally, and, though this item is a class, that a boxed generic parameter be no
-- object reference.
example : (run [cls]).restsOn shape
    = [.exceptions .finallyLastInstruction, .numeric .genericOperand] := by decide

-- The depth of the stack, on both sides.
example : (run []).failed = [.pop] := by decide
example : (run []).verdict? = some .invalid := by decide

-- The type of the item, for each of the six kinds, in the order int32, int64, native int, F, & and
-- O: O only.
example : columns.map (fun t => (run [t]).verdict?) = [inv, inv, inv, inv, inv, ok] := by decide
example : (run [ptr]).failed = [.operand] := by decide
example : (run [readonlyPtr]).failed = [.operand] := by decide

-- An uninitialized this: unverifiable, by the working choice of finding F-202. Without the mark it
-- is accepted.
example : (rule true ⟨[cls]⟩).run.failed = [.initialized] := by decide
example : (rule true ⟨[cls]⟩).run.verdict? = some .unverifiable := by decide
example : (rule true ⟨[cls]⟩).run.restsOn shape = [.own .uninitThis] := by decide

-- A generic parameter (F-129), a value type, a typed reference, a method pointer and an unmanaged
-- pointer: invalid.
example : (run [.param 0]).failed = [.operand] := by decide
example : (run [value]).failed = [.operand] := by decide
example : (run [.typedref]).failed = [.operand] := by decide
example : (run [ftn]).failed = [.operand] := by decide
example : (run [star]).failed = [.operand] := by decide
example : (run [.param 0]).restsOn shape = [.numeric .genericOperand] := by decide

end Examples

end Codicil.Throw
