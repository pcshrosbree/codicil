import Codicil.Families.LoadsStores

/-!
# dup — duplicate the top value of the stack (§III.3.33)

The rule asks that the stack hold a value, and pushes the value's type again. It rejects a
controlled-mutability managed pointer and an uninitialized `this`; the mark for the second
is an input.

What is left out: the sequence `dup`, `ldvirtftn`, `newobj` that builds a delegate
(§III.4.21) is a condition on a sequence, and belongs to `newobj`.
-/

namespace Codicil.Dup

open Codicil Codicil.Types
open Codicil.LoadsStores (controlled)

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## Clauses -/

inductive Clause where
  | early | stack | notControlled | result
  deriving DecidableEq, Repr

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo LoadsStores.FindingId
  | .early =>
    { kind := requires unverifiable
      text := "the value is not an uninitialized this"
      sources := [ .text LoadsStores.uninitThis, .finding .stackUninitThis ]
      leftOut := some "That the value is an uninitialized this is an input of the rule. The \
        state does not carry it: a stack slot would have to be marked when ldarg loads one." }
  | .stack =>
    { kind := requires invalid
      text := "the stack holds a value"
      sources :=
        [ .text (std .III [3, 33] "Stack Transition")
        , .text LoadsStores.diagram
        , .text LoadsStores.stackHolds ] }
  | .notControlled =>
    { kind := requires invalid
      text := "the value is not a controlled-mutability managed pointer"
      sources := [ .text LoadsStores.controlledUses, .finding .controlledUse ] }
  | .result =>
    { kind := defines
      text := "the type of the value is pushed again, and control falls through"
      sources :=
        [ .text (std .III [3, 33] "Stack Transition")
        , .text (std .III [3, 33] "Description")
        , .text (std .III [3, 33] "Correctness and Verifiability (\"No additional requirements.\")")
        , .text LoadsStores.fallsThrough ]
      leftOut := some "If the state recorded where a value came from (that it is this, loaded \
        from argument 0, or which slot an address points to), the copy would have to carry the \
        same record." }

instance : Clauses Clause LoadsStores.FindingId where
  info := Clause.info
  all := [.early, .stack, .notControlled, .result]

/-! ## The rule -/

def shape : Shape Clause :=
  .test .early <|
  .bind .stack <|
  .test .notControlled <|
  .done .result

/-- `topIsUninitThis`: the value on top of the stack is an uninitialized `this`; `s`: the
state before the instruction. -/
def rule (topIsUninitThis : Bool) (s : State Ty) : Rule Clause (Succ Ty) shape :=
  .test Clause.early (s.stack = [] ∨ topIsUninitThis = false) <|
  .bind Clause.stack s.stack.head? fun v =>
  .test Clause.notControlled (controlled v = false) <|
  .done Clause.result (.fallThrough (s.push v))

def family : Family Clause where
  name := "dup"
  forms := ["dup"]
  parameters := "none"
  describedIn := std .III [3, 33] "whole section"
  shape := shape
  authorship := .blind

/-! ## Checks on the form -/

theorem eachClauseOnce : family.eachClauseOnce = true := by decide
theorem noStrayClause : family.noStrayClause = true := by decide
theorem sourced : family.sourced = true := by decide
theorem wellKinded : shape.wellKinded = true := by decide
theorem findingsCited : family.findingsCited [.controlledUse, .stackUninitThis] = true := by decide

/-- No validity clause of this rule needs a verifiability clause. -/
theorem crossVerdict : shape.crossVerdict = [] := by decide

/-! ## Examples

They run the checker, and Lean's kernel checks each by evaluation. A passing example shows
only that the checker agrees with what its author expected. -/

namespace Examples

/-- A class. -/
def c : Ty := .named .classType 5 .nil

example : (rule false ⟨[.floating, .null]⟩).run
    = .ok (.fallThrough ⟨[.floating, .floating, .null]⟩) := by decide

-- An empty stack: invalid, whatever the mark says.
example : (rule false ⟨[]⟩).run.failed = [.stack] := by decide
example : (rule true ⟨[]⟩).run.failed = [.stack] := by decide
example : (rule false ⟨[]⟩).run.verdict? = some .invalid := by decide

-- An uninitialized this: unverifiable, by the working choice of finding F-117. Without the
-- mark, which is what its first other reading would come to, dup is accepted.
example : (rule true ⟨[c]⟩).run.failed = [.early] := by decide
example : (rule true ⟨[c]⟩).run.verdict? = some .unverifiable := by decide
example : (rule true ⟨[c]⟩).run.restsOn shape = [.stackUninitThis] := by decide
example : (rule false ⟨[c]⟩).run = .ok (.fallThrough ⟨[c, c]⟩) := by decide

-- A controlled-mutability managed pointer: invalid, by the working choice of finding F-116.
example : (rule false ⟨[.controlled .boolean]⟩).run.failed = [.notControlled] := by decide
example : (rule false ⟨[.controlled .boolean]⟩).run.verdict? = some .invalid := by decide
example : (rule false ⟨[.controlled .boolean]⟩).run.restsOn shape = [.controlledUse] := by decide

-- An accepted dup rests on the text alone.
example : (rule false ⟨[c]⟩).run.restsOn shape = [] := by decide

end Examples

end Codicil.Dup
