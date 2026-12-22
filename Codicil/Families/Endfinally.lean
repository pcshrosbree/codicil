import Codicil.Families.Branches

/-!
# endfinally — end the finally or fault clause of an exception block (§III.3.35)

`endfault` is a further name of the same instruction. The rule asks that the innermost block that
holds the instruction be a finally handler or a fault handler. Either name may stand in either kind
of handler. The stack is not read, whatever it holds. Control goes back to the exception mechanism.
-/

namespace Codicil.Endfinally

open Codicil Codicil.Types Codicil.Branches

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## Clauses -/

inductive Clause where
  | innermost | result
  deriving DecidableEq, Repr

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo Cited
  | .innermost =>
    { kind := requires invalid
      text := "the innermost protected block, filter or handler that holds the instruction is a \
        finally handler or a fault handler"
      sources :=
        [ .text (std .I [12, 4, 2, 8, 2, 6] "source, rule 1, and the note after it (\"endfinally and endfault are aliases for the same CIL opcode.\")")
        , .text (std .III [3, 35] "Description, paragraph 3 (\"An endfinally instruction can only appear lexically within a finally block.\"; \"These same restrictions apply to the endfault instruction and the fault block, mutatis mutandis.\")")
        , .text (std .III [3, 35] "Correctness (\"Correct CIL guarantees the control transfer restrictions specified above.\")")
        , .finding (.exceptions .innermost), .finding (.exceptions .sharedEnds) ]
      leftOut := some "That control does not fall out of a finally or a fault handler (Description, \
        paragraph 4) is a condition on the method, and not on this instruction." }
  | .result =>
    { kind := defines
      text := "the stack is emptied, and control goes back to the exception mechanism; there is no \
        fall through"
      sources :=
        [ .text (std .III [3, 35] "Stack Transition")
        , .text (std .III [3, 35] "Description, last sentence (\"endfinally empties the evaluation stack as a side-effect.\")")
        , .text (std .III [3, 35] "Description, paragraph 2, sentence 2 (\"The endfinally or endfault instruction transfers control back to the CLI exception mechanism.\")")
        , .text (std .III [3, 35] "Verifiability (\"There are no additional verification requirements.\")")
        , .text (std .I [12, 4, 2, 8, 2, 6] "target, rule 1")
        , .text noFallThrough
        , .finding (.own .noPathAfter) ] }

instance : Clauses Clause Cited where
  info := Clause.info
  all := [.innermost, .result]

/-! ## The rule -/

def shape : Shape Clause :=
  .test .innermost <|
  .done .result

/-- `table`: the method's exception table; `address`: that of the instruction. The state is not
read. -/
def rule {Tok : Type} (table : Exceptions.Table Tok) (address : Nat) :
    Rule Clause (Succ Ty) shape :=
  .test Clause.innermost (Exceptions.endfinallySource table address = true) <|
  .done Clause.result exits

def family : Family Clause where
  name := "endfinally"
  forms := ["endfinally", "endfault"]
  parameters := "none"
  describedIn := std .III [3, 35] "whole section"
  shape := shape
  authorship := .blind

/-! ## Checks on the form -/

theorem eachClauseOnce : family.eachClauseOnce = true := by decide
theorem noStrayClause : family.noStrayClause = true := by decide
theorem sourced : family.sourced = true := by decide
theorem wellKinded : shape.wellKinded = true := by decide
theorem findingsCited :
    family.findingsCited
      [ .exceptions .innermost, .exceptions .sharedEnds, .own .noPathAfter ] = true := by decide

/-- No validity clause of this rule needs a verifiability clause. -/
theorem crossVerdict : shape.crossVerdict = [] := by decide

/-! ## Examples

They run the checker, and Lean's kernel checks each by evaluation. A passing example shows
only that the checker agrees with what its author expected. -/

namespace Examples

/-- A protected block over 0 and 1 with a finally handler over 2 to 6. Within that handler: a
protected block at 3 with a catch handler at 4. After it: a protected block at 7 with a fault
handler at 8. -/
def table : Exceptions.Table Nat :=
  [⟨3, 1, 4, 1, .catch 0⟩, ⟨0, 2, 2, 5, .finally⟩, ⟨7, 1, 8, 1, .fault⟩]

/-- The rule at an address. -/
def run (address : Nat) : Result Clause (Succ Ty) := (rule table address).run

-- Accepted: in a finally handler, at its first and last instruction, and in a fault handler.
example : run 2 = .ok ⟨none, []⟩ := by decide
example : run 6 = .ok ⟨none, []⟩ := by decide
example : run 8 = .ok ⟨none, []⟩ := by decide

-- In a protected block, and in no block: invalid.
example : (run 1).failed = [.innermost] := by decide
example : (run 9).failed = [.innermost] := by decide
example : (run 1).verdict? = some .invalid := by decide

-- In a protected block or a catch handler within the finally handler: the innermost block is not
-- the finally handler. Invalid.
example : (run 3).failed = [.innermost] := by decide
example : (run 4).failed = [.innermost] := by decide

-- The readings of finding F-075 differ only on a table that §I.12.4.2.7 forbids, as it does this
-- one. The finally handler over 2 to 5 and the protected block over 4 to 7 overlap, and neither
-- lies within the other. At 4 there is no innermost block: rejected. The other reading would accept.
example : (rule (Tok := Nat) [⟨0, 2, 2, 4, .finally⟩, ⟨4, 4, 8, 2, .catch 0⟩] 4).run.failed
    = [.innermost] := by decide

-- An accepted endfinally rests on two readings that reject more: that a block within another leave a
-- margin at both ends, and that there be a path to the next instruction.
example : (run 2).restsOn shape = [.exceptions .sharedEnds, .own .noPathAfter] := by decide

end Examples

end Codicil.Endfinally
