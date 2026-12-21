import Codicil.Family
import Codicil.State
import Codicil.Stack

/-!
# stloc — pop value from stack to local variable (§III.3.63)

Written by one reader before the two authors' drafts, and not shown to them. It
is compared with their drafts as a third reading.
-/

namespace Codicil.Stloc

open Codicil

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## Findings -/

inductive FindingId where
  | shallMatch
  deriving DecidableEq, Repr

def FindingId.info : FindingId → Finding
  | .shallMatch =>
    { number := 21
      kind := .ambiguous
      about :=
        [ std .III [3, 63] "Description, paragraph 1, sentence 2"
        , std .III [3, 63] "Verifiability"
        , std .III [1, 8] "paragraph 5" ]
      summary := "The Description of stloc says that \"The type of value shall match the type \
        of the local variable as specified in the current method’s locals signature.\" It \
        does not say what it is for two types to match, or whether a mismatch makes the \
        instruction invalid. The Verifiability paragraph states a condition of its own, with \
        verifier-assignable-to."
      workingChoice := "\"Shall match\" creates no condition of validity. The only condition \
        on the type of value is the one in the Verifiability paragraph, and a value that \
        fails it makes the instruction unverifiable."
      convention := some .C1
      alternatives :=
        [ { reading := "\"Shall match\" is a condition of validity, and a type matches the \
              type of the local variable at least wherever it is verifier-assignable-to it. \
              A value whose type does not match, in a sense of match that the standard \
              leaves undefined, makes the instruction invalid."
            effect := .verdictOnly }
        , { reading := "\"Shall match\" is a condition of validity, and match is narrower \
              than verifier-assignable-to: for example, the two types must be the same. A \
              value whose type is verifier-assignable-to the type of the local variable \
              without matching it then makes the instruction invalid, where the working \
              choice accepts it. Against this reading, §III.1.8 says that verification tests \
              the requirements for correct CIL as well, and the Verifiability paragraph of \
              stloc tests only verifier-assignable-to."
            effect := .rejectsMore } ] }

instance : Findings FindingId where
  info := FindingId.info
  all := [.shallMatch]

/-! ## Clauses -/

inductive Clause where
  | range | stack | index | assignable | result
  deriving DecidableEq, Repr

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo FindingId
  | .range =>
    { kind := requires invalid
      text := "indx is at most 65534"
      sources := [.text (std .III [3, 63] "Correctness, sentence 2")] }
  | .stack =>
    { kind := requires invalid
      text := "the stack holds at least one item, value"
      sources :=
        [ .text (std .III [3, 63] "Stack Transition")
        , .text (std .III [1, 8] "paragraph 5 (\"Correct CIL generation always requires \
            guaranteeing that the top items on the stack correspond to the types shown in the \
            stack transition diagram.\")") ] }
  | .index =>
    { kind := requires invalid
      text := "indx is the index of a local variable of the method"
      sources := [.text (std .III [3, 63] "Correctness, sentence 1")] }
  | .assignable =>
    { kind := requires unverifiable
      text := "the type of value is verifier-assignable-to the type of the local variable"
      sources :=
        [ .text (std .III [3, 63] "Verifiability")
        , .finding .shallMatch ] }
  | .result =>
    { kind := defines
      text := "value is popped"
      sources := [.text (std .III [3, 63] "Stack Transition")] }

instance : Clauses Clause FindingId where
  info := Clause.info
  all := [.range, .stack, .index, .assignable, .result]

/-! ## The rule

The rule takes the relation verifier-assignable-to (§III.1.8.1.2.3), the types of
the method's local variables, the index `indx`, and the state before the
instruction. -/

def shape : Shape Clause :=
  .test .range <|
  .bind .stack <|
  .bind .index <|
  .test .assignable <|
  .done .result

def rule {Ty : Type} (VerifierAssignableTo : Ty → Ty → Prop) [DecidableRel VerifierAssignableTo]
    (locals : List Ty) (indx : Nat) (s : State Ty) : Rule Clause (Succ Ty) shape :=
  .test Clause.range (indx ≤ 65534) <|
  .bind Clause.stack (top1 s.stack) fun (value, rest) =>
  .bind Clause.index locals[indx]? fun t =>
  .test Clause.assignable (VerifierAssignableTo value t) <|
  .done Clause.result (.fallThrough (s.withStack rest))

def family : Family Clause where
  name := "stloc"
  forms := ["stloc indx", "stloc.s indx", "stloc.0", "stloc.1", "stloc.2", "stloc.3"]
  parameters := "the index of the local variable"
  describedIn := std .III [3, 63] "whole section"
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

/-! ## The rule restated as an inference rule

A tree can be restated in the usual form, premises above and conclusion below,
and the restatement proved. -/

theorem accepts_iff {Ty : Type} {VA : Ty → Ty → Prop} [DecidableRel VA] {locals : List Ty}
    {indx : Nat} {s : State Ty} {σ : Succ Ty} :
    (rule VA locals indx s).Accepts σ ↔
      ∃ value rest t,
        indx ≤ 65534
        ∧ s.stack = value :: rest
        ∧ locals[indx]? = some t
        ∧ VA value t
        ∧ σ = .fallThrough (s.withStack rest) := by
  simp only [rule, Rule.Accepts]
  constructor
  · rintro ⟨h1, ⟨value, rest⟩, h2, t, h3, h4, h5⟩
    refine ⟨value, rest, t, h1, ?_, h3, h4, h5⟩
    cases hs : s.stack with
    | nil => simp [hs, top1] at h2
    | cons a as =>
      simp only [hs, top1, Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      rfl
  · rintro ⟨value, rest, t, h1, h2, h3, h4, h5⟩
    exact ⟨h1, (value, rest), by simp [h2, top1], t, h3, h4, h5⟩

/-! ## Examples

These run the checker on a toy type system, and Lean's kernel checks each by
evaluation. A passing example shows only that the checker agrees with what its
author expected. -/

namespace Examples

inductive Toy where
  | int32 | object | string
  deriving DecidableEq, Repr

/-- A toy relation: a type to itself, and `string` to `object`. It is not a
reading of verifier-assignable-to. -/
def ToyAssignable (t u : Toy) : Prop := t = u ∨ (t = .string ∧ u = .object)

instance : DecidableRel ToyAssignable := fun t u => by unfold ToyAssignable; infer_instance

/-- A method with two locals, `int32` and `object`. -/
def run (indx : Nat) (stack : List Toy) : Result Clause (Succ Toy) :=
  (rule ToyAssignable [Toy.int32, Toy.object] indx ⟨stack⟩).run

example : run 1 [.string, .int32] = .ok (.fallThrough ⟨[.int32]⟩) := by decide

example : (run 0 [.string]).failed = [.assignable] := by decide
example : (run 0 [.string]).verdict? = some .unverifiable := by decide

example : (run 0 []).failed = [.stack] := by decide

-- The limit on the index, on both sides.
example : (run 65534 [.int32]).failed = [.index] := by decide
example : (run 65535 [.int32]).failed = [.range, .index] := by decide

-- On an empty stack a bad index is not reported: the index line needs the stack line.
example : (run 2 []).failed = [.stack] := by decide

-- A rejection for the type of value rests on the finding about "shall match".
example : (run 0 [.string]).restsOn shape = [.shallMatch] := by decide
example : (run 0 [.string]).basis shape = .workingChoice := by decide

-- An accepted store rests on the finding too. Under one of its readings, "match" is
-- narrower than verifier-assignable-to, and a string stored to an object local is
-- invalid.
example : (run 1 [.string, .int32]).restsOn shape = [.shallMatch] := by decide
example : (run 1 [.string, .int32]).basis shape = .workingChoice := by decide

end Examples

end Codicil.Stloc
