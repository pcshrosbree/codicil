import Codicil.Families.LoadsStores

/-!
# ldc.i4 — load a 4-byte integer constant (§III.3.40)

Every form pushes an int32, and the instruction is always verifiable. The rule does not take
the constant: verification uses "only type assignments" and no data values (§III.1.8.1.1).
Which constants each form can carry is a matter of decoding.
-/

namespace Codicil.LdcI4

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
        [ .text (std .III [3, 40] "Verifiability (\"The ldc instruction is always verifiable.\")") ] }
  | .result =>
    { kind := defines
      text := "int32 is pushed, and control falls through"
      sources :=
        [ .text (std .III [3, 40] "the table of forms, the rows of the ldc.i4 forms, printed page 365")
        , .text (std .III [3, 40] "Stack Transition")
        , .text (std .III [3, 40] "Description, paragraph 1, sentence 3 (\"All short encodings push 4-byte integers on the stack.\")")
        , .text (std .III [1, 8, 1, 1] "the paragraph beginning \"The verification algorithm shall simulate all possible control flow paths\", sentence 2")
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
  .done Clause.result (.fallThrough (s.push (.integer .w32 false)))

def family : Family Clause where
  name := "ldc.i4"
  forms :=
    [ "ldc.i4 num", "ldc.i4.s num", "ldc.i4.m1", "ldc.i4.M1", "ldc.i4.0", "ldc.i4.1", "ldc.i4.2"
    , "ldc.i4.3", "ldc.i4.4", "ldc.i4.5", "ldc.i4.6", "ldc.i4.7", "ldc.i4.8" ]
  parameters := "none: the constant is not read"
  describedIn := std .III [3, 40] "whole section"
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

example : (rule ⟨[]⟩).run = .ok (.fallThrough ⟨[.integer .w32 false]⟩) := by decide
example : (rule ⟨[.null]⟩).run = .ok (.fallThrough ⟨[.integer .w32 false, .null]⟩) := by decide
example : (rule ⟨[]⟩).run.restsOn shape = [] := by decide

end Examples

end Codicil.LdcI4
