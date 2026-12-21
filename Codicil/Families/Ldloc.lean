import Codicil.Family
import Codicil.State

/-!
# ldloc — load local variable onto the stack (§III.3.43)

This family is the example of the format. It was written by one reader and is
shown to the authors of the other families. It is not the product of two
independent readings.

The module holds everything the family says: its findings, its clauses with
their sources, its shape, its rule and its examples.
-/

namespace Codicil.Ldloc

open Codicil

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## Findings -/

inductive FindingId where
  | definiteAssignment
  deriving DecidableEq, Repr

def FindingId.info : FindingId → Finding
  | .definiteAssignment =>
    { number := 6
      kind := .ambiguous
      about :=
        [ std .III [3, 43] "Verifiability, sentence 1"
        , std .III [1, 8, 1, 1] "paragraph 2 and the rationale after it" ]
      summary := "A verifiable method \"shall have the localsinit bit set\". Yet the \
        rationale says a CLI may accept a method without it, by definite-assignment \
        analysis, and the standard does not define that analysis. So whether a load from a \
        local variable in a method without localsinit is verifiable depends on an analysis \
        the standard leaves to the implementation."
      workingChoice := "No definite-assignment analysis is made. Without localsinit, ldloc \
        is unverifiable."
      alternatives :=
        [ { reading := "Definite-assignment analysis is made. Without localsinit, ldloc is \
              verifiable where the analysis shows that the local variable was assigned on \
              every path to the load."
            effect := .acceptsMore } ] }

instance : Findings FindingId where
  info := FindingId.info
  all := [.definiteAssignment]

/-! ## Clauses -/

inductive Clause where
  | range | init | index | result
  deriving DecidableEq, Repr

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo FindingId
  | .range =>
    { kind := requires invalid
      text := "indx is at most 65534"
      sources := [.text (std .III [3, 43] "Correctness, sentence 2")] }
  | .init =>
    { kind := requires unverifiable
      text := "the method's localsinit flag is set"
      sources :=
        [ .text (std .III [3, 43] "Verifiability, sentence 1")
        , .text (std .III [1, 8, 1, 1]
            "paragraph 2 (\"verifiable methods shall have the localsinit bit set\")")
        , .finding .definiteAssignment ] }
  | .index =>
    { kind := requires invalid
      text := "indx is the index of a local variable of the method"
      sources := [.text (std .III [3, 43] "Correctness, sentence 1")] }
  | .result =>
    { kind := defines
      text := "the intermediate type of the local variable's type is pushed"
      sources :=
        [ .text (std .III [3, 43] "Stack Transition")
        , .text (std .III [3, 43] "Verifiability, sentence 2") ] }

instance : Clauses Clause FindingId where
  info := Clause.info
  all := [.range, .init, .index, .result]

/-! ## The rule

Read from the top, one clause to a line. The rule takes exactly what it reads:
the function giving the intermediate type of a type (§I.8.7), the types of the
method's local variables, its `localsinit` flag, the index `indx`, and the state
before the instruction. -/

def shape : Shape Clause :=
  .test .range <|
  .test .init <|
  .bind .index <|
  .done .result

def rule {Ty : Type} (intermediate : Ty → Ty) (locals : List Ty) (localsInit : Bool)
    (indx : Nat) (s : State Ty) : Rule Clause (Succ Ty) shape :=
  .test Clause.range (indx ≤ 65534) <|
  .test Clause.init (localsInit = true) <|
  .bind Clause.index locals[indx]? fun t =>
  .done Clause.result (.fallThrough (s.push (intermediate t)))

def family : Family Clause where
  name := "ldloc"
  forms := ["ldloc indx", "ldloc.s indx", "ldloc.0", "ldloc.1", "ldloc.2", "ldloc.3"]
  parameters := "the index of the local variable"
  describedIn := std .III [3, 43] "whole section"
  shape := shape
  authorship := .example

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
evaluation. They show that the checker computes, and what its answers look
like. They do not show that the rule reads the standard correctly: a passing
example shows only that the checker agrees with what its author expected. -/

namespace Examples

/-- Two toy types. The intermediate type of each is itself. -/
inductive Toy where
  | int32 | object
  deriving DecidableEq, Repr

/-- A method with two locals, `int32` and `object`, and an empty stack. -/
def run (localsInit : Bool) (indx : Nat) : Result Clause (Succ Toy) :=
  (rule id [Toy.int32, Toy.object] localsInit indx ⟨[]⟩).run

example : run true 1 = .ok (.fallThrough ⟨[.object]⟩) := by decide

-- An index past the last local is invalid.
example : (run true 2).failed = [.index] := by decide
example : (run true 2).verdict? = some .invalid := by decide

-- The limit on the index, on both sides: 65534 is in range, 65535 and 65536 are not.
example : (run true 65534).failed = [.index] := by decide
example : (run true 65535).failed = [.range, .index] := by decide
example : (run true 65536).failed = [.range, .index] := by decide

-- Without localsinit the load is unverifiable, not invalid.
example : (run false 0).failed = [.init] := by decide
example : (run false 0).verdict? = some .unverifiable := by decide

-- Both at once: every failed clause is reported, and invalid wins.
example : (run false 2).failed = [.init, .index] := by decide
example : (run false 2).verdict? = some .invalid := by decide

-- What each outcome rests on. The rejection for want of localsinit rests on the
-- finding about definite assignment, and so on a working choice.
example : (run false 0).restsOn shape = [.definiteAssignment] := by decide
example : (run false 0).basis shape = .workingChoice := by decide

-- The rejection for a bad index rests on the text alone.
example : (run true 2).restsOn shape = [] := by decide
example : (run true 2).basis shape = .text := by decide

-- An accepted load rests on the text alone: no reading of the finding would
-- reject a load in a method that has localsinit.
example : (run true 1).restsOn shape = [] := by decide
example : (run true 1).basis shape = .text := by decide

end Examples

end Codicil.Ldloc
