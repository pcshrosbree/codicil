import Codicil.Families.LoadsStores

/-!
# nop — no operation (§III.3.51)

The rule leaves the state as it is, and the instruction is always verifiable. The section
has a Correctness heading with no text under it.
-/

namespace Codicil.Nop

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
        [ .text (std .III [3, 51] "Verifiability (\"The nop instruction is always verifiable.\")") ] }
  | .result =>
    { kind := defines
      text := "the state is unchanged, and control falls through"
      sources :=
        [ .text (std .III [3, 51] "Stack Transition")
        , .text (std .III [3, 51] "Description, sentence 1 (\"The nop instruction does nothing.\")")
        , .text LoadsStores.fallsThrough ] }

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
  .done Clause.result (.fallThrough s)

def family : Family Clause where
  name := "nop"
  forms := ["nop"]
  parameters := "none"
  describedIn := std .III [3, 51] "whole section"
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

example : (rule ⟨[]⟩).run = .ok (.fallThrough ⟨[]⟩) := by decide
example : (rule ⟨[.null, .floating]⟩).run = .ok (.fallThrough ⟨[.null, .floating]⟩) := by decide
example : (rule ⟨[]⟩).run.restsOn shape = [] := by decide

end Examples

end Codicil.Nop
