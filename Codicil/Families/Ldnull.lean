import Codicil.Families.LoadsStores

/-!
# ldnull — load a null pointer (§III.3.45)

The rule pushes the null type, and the instruction is always verifiable. The section has a
Correctness heading with no text under it.

What is left out: what a value of the null type may be stored to. That is stated by the
relations of `Codicil/Types/Relations.lean`.
-/

namespace Codicil.Ldnull

open Codicil Codicil.Types

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## Clauses -/

inductive Clause where
  | verifiable | result
  deriving DecidableEq, Repr

open ClauseKind in
def Clause.info : Clause → ClauseInfo LoadsStores.FindingId
  | .verifiable =>
    { kind := allows
      text := "the instruction is always verifiable"
      sources :=
        [ .text (std .III [3, 45] "Verifiability (\"The ldnull instruction is always verifiable\")") ] }
  | .result =>
    { kind := defines
      text := "the null type is pushed, and control falls through"
      sources :=
        [ .text (std .III [3, 45] "Stack Transition")
        , .text (std .III [3, 45] "Verifiability (\"produces a value of the null type (§III.1.8.1.2)\")")
        , .text (std .III [1, 8, 1, 2, 1] "paragraph 3 (\"to have the special null type when it results from a ldnull instruction\")")
        , .text LoadsStores.fallsThrough ]
      leftOut := some "The Verifiability paragraph adds that the null type \"is assignable-to \
        (§I.8.7.3)any other reference type\". What the null type is related to is stated by the \
        relations, in rule 9 of verifier-assignable-to, and not by this rule. That the sentence \
        is read as speaking of verifier-assignable-to is part of finding F-031." }

instance : Clauses Clause LoadsStores.FindingId where
  info := Clause.info
  all := [.verifiable, .result]

/-! ## The rule -/

def shape : Shape Clause :=
  .note .verifiable <|
  .done .result

/-- `s`: the state before the instruction. -/
def rule (s : State Ty) : Rule Clause (Succ Ty) shape :=
  .note Clause.verifiable <|
  .done Clause.result (.fallThrough (s.push .null))

def family : Family Clause where
  name := "ldnull"
  forms := ["ldnull"]
  parameters := "none"
  describedIn := std .III [3, 45] "whole section"
  shape := shape
  authorship := .blind

/-! ## Checks on the form -/

theorem eachClauseOnce : family.eachClauseOnce = true := by decide
theorem noStrayClause : family.noStrayClause = true := by decide
theorem sourced : family.sourced = true := by decide
theorem wellKinded : shape.wellKinded = true := by decide

/-- This family cites no finding. -/
theorem findingsCited : family.findingsCited [] = true := by decide
theorem crossVerdict : shape.crossVerdict = [] := by decide

/-! ## Examples

No clause of this rule can fail. -/

namespace Examples

example : (rule ⟨[]⟩).run = .ok (.fallThrough ⟨[.null]⟩) := by decide
example : (rule ⟨[.floating]⟩).run = .ok (.fallThrough ⟨[.null, .floating]⟩) := by decide
example : (rule ⟨[]⟩).run.restsOn shape = [] := by decide

end Examples

end Codicil.Ldnull
