import Codicil.Families.Branches

/-!
# rethrow — rethrow the current exception (§III.4.24)

The rule asks that `rethrow` be within a catch handler, that some catch handler hold it without
another handler between the two, and that no filter within the catch handler hold it. The three
conditions are those of `Codicil/Exceptions/Flow.lean`. A filtered handler is no catch handler here
(finding F-074). The third condition is the working choice of finding F-061, under convention C-3.

The stack is not read. Control goes to the exception mechanism.
-/

namespace Codicil.Rethrow

open Codicil Codicil.Types Codicil.Branches

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## Clauses -/

inductive Clause where
  | inCatch | notEmbedded | notInFilter | result
  deriving DecidableEq, Repr

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo Cited
  | .inCatch =>
    { kind := requires invalid
      text := "the instruction is within a catch handler; a filtered handler is not one"
      sources :=
        [ .text (std .I [12, 4, 2, 8, 2, 2] "source, rule 1 (\"Shall be enclosed in a catch handler\")")
        , .text (std .III [4, 24] "Description, sentence 1 (\"The rethrow instruction is only permitted within the body of a catch handler\")")
        , .text correctness
        , .finding (.exceptions .rethrowFilteredHandler), .finding (.exceptions .undefinedResults) ]
      leftOut := some "The Correctness paragraph goes on: \"If a rethrow occurs elsewhere, an \
        exception will be thrown, but precisely which exception, is undefined\". It says what \
        happens when such code runs, and does not make the code correct (finding F-080)." }
  | .notEmbedded =>
    { kind := requires invalid
      text := "a catch handler holds the instruction, and no other handler within that catch \
        handler does"
      sources :=
        [ .text correctness
        , .text (std .I [12, 4, 2, 8, 2, 2] "the note after source, rule 1, informative (\"the rethrow may be within a finally that is within a catch\")")
        , .finding (.exceptions .rethrowEmbeddedHandler)
        , .finding (.exceptions .rethrowFilteredHandler), .finding (.exceptions .undefinedResults)
        , .finding (.exceptions .sharedEnds) ]
      leftOut := some "The note says the contrary for a finally handler within a catch handler. The \
        Correctness paragraph governs, by the working choice of finding F-060." }
  | .notInFilter =>
    { kind := requires invalid
      text := "no filter within a catch handler that holds the instruction holds it too"
      sources :=
        [ .text correctness
        , .text (std .III [4, 24] "Description, sentence 1")
        , .text (std .III [3, 34] "Description, paragraph 3 (\"Control cannot be transferred out of a filter block except through the use of a throw instruction or executing the final endfilter instruction.\")")
        , .finding (.exceptions .rethrowFilterInCatch)
        , .finding (.exceptions .rethrowFilteredHandler), .finding (.exceptions .undefinedResults)
        , .finding (.exceptions .sharedEnds) ] }
  | .result =>
    { kind := defines
      text := "control goes to the exception mechanism; there is no fall through"
      sources :=
        [ .text (std .III [4, 24] "Stack Transition")
        , .text (std .III [4, 24] "Description, sentence 2 (\"It throws the same exception that was caught by this handler.\")")
        , .text (std .III [4, 24] "Verifiability (\"There are no additional verification requirements.\")")
        , .text (std .I [12, 4, 2, 8, 2, 2] "target, rule 1")
        , .text (std .III [1, 8, 1, 1] "the paragraph beginning \"With the exception of the unconditional branch instructions\", sentence 1")
        , .text noFallThrough ]
      leftOut := some "Which filter or handler control arrives at is for the judgment on control \
        flow in a whole method; so is whether a path of the method may end with a rethrow (finding \
        F-222)." }
where
  correctness : Place :=
    std .III [4, 24] "Correctness (\"Correct CIL uses this instruction only within the body of a catch handler (not of any exception handlers embedded within that catch handler).\")"

instance : Clauses Clause Cited where
  info := Clause.info
  all := [.inCatch, .notEmbedded, .notInFilter, .result]

/-! ## The rule -/

def shape : Shape Clause :=
  .test .inCatch <|
  .test .notEmbedded <|
  .test .notInFilter <|
  .done .result

/-- `table`: the method's exception table; `address`: that of the instruction. The state is not
read. -/
def rule {Tok : Type} (table : Exceptions.Table Tok) (address : Nat) :
    Rule Clause (Succ Ty) shape :=
  .test Clause.inCatch (Exceptions.rethrowSource table address = true) <|
  .test Clause.notEmbedded (Exceptions.rethrowNotInEmbeddedHandler table address = true) <|
  .test Clause.notInFilter (Exceptions.rethrowNotInFilterWithinCatch table address = true) <|
  .done Clause.result exits

def family : Family Clause where
  name := "rethrow"
  forms := ["rethrow"]
  parameters := "none"
  describedIn := std .III [4, 24] "whole section"
  shape := shape
  authorship := .blind

/-! ## Checks on the form -/

theorem eachClauseOnce : family.eachClauseOnce = true := by decide
theorem noStrayClause : family.noStrayClause = true := by decide
theorem sourced : family.sourced = true := by decide
theorem wellKinded : shape.wellKinded = true := by decide
/-- The rule depends on findings of the shared definitions on exception handling only. -/
theorem findingsCited :
    family.findingsCited
      [ .exceptions .rethrowEmbeddedHandler, .exceptions .rethrowFilterInCatch
      , .exceptions .rethrowFilteredHandler, .exceptions .undefinedResults
      , .exceptions .sharedEnds ] = true := by decide

/-- No validity clause of this rule needs a verifiability clause. -/
theorem crossVerdict : shape.crossVerdict = [] := by decide

/-! ## Examples

They run the checker, and Lean's kernel checks each by evaluation. A passing example shows
only that the checker agrees with what its author expected. -/

namespace Examples

/-- A protected block over 0 and 1 with a catch handler over 2 to 9. Within that handler: a
protected block over 3 and 4 with a finally handler at 5; and a protected block at 6 with a filter
at 7 and its handler at 8. After it: a protected block at 10 with a filter at 11 and its handler at
12. -/
def table : Exceptions.Table Nat :=
  [ ⟨0, 2, 2, 8, .catch 0⟩, ⟨3, 2, 5, 1, .finally⟩, ⟨6, 1, 8, 1, .filtered 7⟩
  , ⟨10, 1, 12, 1, .filtered 11⟩ ]

/-- The rule at an address. -/
def run (address : Nat) : Result Clause (Succ Ty) := (rule table address).run

-- Accepted: in the catch handler, at its first and last instruction, and in a protected block
-- within it.
example : run 2 = .ok ⟨none, []⟩ := by decide
example : run 9 = .ok ⟨none, []⟩ := by decide
example : run 3 = .ok ⟨none, []⟩ := by decide

-- In a protected block, in no block, and in a filtered handler: invalid. With no catch handler
-- around it, the second condition fails as well.
example : (run 1).failed = [.inCatch, .notEmbedded] := by decide
example : (run 13).failed = [.inCatch, .notEmbedded] := by decide
example : (run 12).failed = [.inCatch, .notEmbedded] := by decide
example : (run 1).verdict? = some .invalid := by decide

-- In a finally handler and in a filtered handler within the catch handler: invalid.
example : (run 5).failed = [.notEmbedded] := by decide
example : (run 8).failed = [.notEmbedded] := by decide
example : (run 5).verdict? = some .invalid := by decide

-- In a filter within the catch handler: invalid, by the working choice of finding F-061.
example : (run 7).failed = [.notInFilter] := by decide
example : (run 7).verdict? = some .invalid := by decide
example : (run 7).restsOn shape
    = [ .exceptions .rethrowFilterInCatch, .exceptions .rethrowFilteredHandler
      , .exceptions .undefinedResults, .exceptions .sharedEnds ] := by decide

-- An accepted rethrow rests on the readings that reject more: that the innermost block be the catch
-- handler, and that a block within another leave a margin at both ends.
example : (run 2).restsOn shape
    = [.exceptions .rethrowEmbeddedHandler, .exceptions .sharedEnds] := by decide

end Examples

end Codicil.Rethrow
