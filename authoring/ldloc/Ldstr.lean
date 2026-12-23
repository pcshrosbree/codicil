import Codicil.Family
import Codicil.State
import Codicil.Types.Types

/-!
# ldstr — load a literal string (§III.4.16)

This family is the example of the format for the authors of one batch. It is a copy of the
rule the library has for `ldstr` (`Codicil/Families/Ldstr.lean` in the library), which was
reconciled from the drafts of two authors who did not see each other's draft. In the library
the two findings and one of the places cited below stand in a module that several families
share. Here they are copied into this file, word for word, so that it stands alone.

The rule asks that the operand be a valid string literal token, and pushes the class
System.String. It takes two facts as input: which tokens are valid string literal tokens of
the module, and the name the program gives System.String.

What the first input must hold is not stated by the rule. A valid token has 0x70 as its most
significant byte (§III.1.9), and its other three bytes are the offset of a string in the user
string heap (§II.24.2.4). Whether offset 0 can be such an offset is finding F-119.
-/

namespace Codicil.Ldstr

open Codicil Codicil.Types

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## Findings -/

inductive FindingId where
  | ldstrType
  | stringOffsetZero
  deriving DecidableEq, Repr

def FindingId.info : FindingId → Finding
  | .ldstrType =>
    { number := 118
      kind := .silent
      about :=
        [ std .III [4, 16] "Description, paragraph 1"
        , std .III [4, 16] "Stack Transition and Verifiability"
        , std .I [8, 2, 2] "Table I.1, row string" ]
      summary := "What type does verification track for the value ldstr pushes? The section \
        says that the instruction \"pushes a new string object\", and says nothing of the type \
        in the stack state."
      workingChoice := "The class System.String."
      alternatives :=
        [ { reading := "An object reference of no more exact type, System.Object. Every later \
              use of the value that needs a System.String is then rejected."
            effect := .rejectsMore } ] }
  | .stringOffsetZero =>
    { number := 119
      kind := .ambiguous
      about :=
        [ std .II [24, 2, 4] "last two paragraphs"
        , std .III [1, 9] "paragraph 1"
        , std .III [4, 16] "Correctness" ]
      summary := "Can a token with offset 0 in the user string heap name a string literal? \
        §III.1.9 says that \"offsets in the heap are numbered zero upwards\". §II.24.2.4 says \
        that the first entry of the heap \"is the empty 'blob' that consists of the single byte \
        0x00\", and that every string has \"an additional terminal byte (so all byte counts are \
        odd, not even)\", which the empty blob, with a byte count of zero, has not."
      workingChoice := "The empty blob at offset 0 is not a string, and a token with offset \
        0 is not a valid string literal token. An empty string is a blob of one byte."
      alternatives :=
        [ { reading := "The empty blob stands for the empty string, and a token with offset 0 \
              names it."
            effect := .acceptsMore } ]
      pending := some "The rule for ldstr takes as input which tokens are valid string literal \
        tokens. This finding is about what that input must hold, and no clause states it." }

instance : Findings FindingId where
  info := FindingId.info
  all := [.ldstrType, .stringOffsetZero]

/-! ## A place cited -/

/-- The path from an instruction to the next. -/
def fallsThrough : Place :=
  std .III [1, 8, 1, 1] "the paragraph beginning \"With the exception of the unconditional branch \
    instructions\", sentence 1"

/-! ## Clauses -/

inductive Clause where
  | token | noMore | result
  deriving DecidableEq, Repr

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo FindingId
  | .token =>
    { kind := requires invalid
      text := "string is a valid string literal token"
      sources :=
        [ .text (std .III [4, 16] "Correctness")
        , .text (std .III [1, 9] "paragraph 1 (\"a value of 0x70 specifies the User String heap\")")
        , .text (std .II [24, 2, 4] "last paragraph, on the strings in the user string heap") ]
      leftOut := some "Which tokens are valid is an input. The rule does not check the token's \
        most significant byte, or that its offset is that of a string in the user string heap." }
  | .noMore =>
    { kind := allows
      text := "verification asks nothing more"
      sources :=
        [ .text (std .III [4, 16] "Verifiability (\"There are no additional verification requirements.\")") ] }
  | .result =>
    { kind := defines
      text := "the class System.String is pushed, and control falls through"
      sources :=
        [ .text (std .III [4, 16] "Stack Transition")
        , .text (std .III [4, 16] "Description, paragraph 1")
        , .text (std .I [8, 2, 2] "Table I.1, row string")
        , .text fallsThrough
        , .finding .ldstrType ]
      leftOut := some "String interning (Description, paragraph 2), which decides whether two \
        loads give the same object, is a matter of execution, not of types." }

instance : Clauses Clause FindingId where
  info := Clause.info
  all := [.token, .noMore, .result]

/-! ## The rule -/

def shape : Shape Clause :=
  .test .token <|
  .note .noMore <|
  .done .result

/-- `stringLiteral`: which tokens are valid string literal tokens of the module; `stringName`:
the name the program gives System.String; `tok`: the operand; `s`: the state before the
instruction. -/
def rule (stringLiteral : Nat → Bool) (stringName : Nat) (tok : Nat) (s : State Ty) :
    Rule Clause (Succ Ty) shape :=
  .test Clause.token (stringLiteral tok = true) <|
  .note Clause.noMore <|
  .done Clause.result (.fallThrough (s.push (.named .classType stringName .nil)))

def family : Family Clause where
  name := "ldstr"
  forms := ["ldstr string"]
  parameters := "the metadata token"
  describedIn := std .III [4, 16] "whole section"
  shape := shape
  authorship := .blind

/-! ## Checks on the form -/

theorem eachClauseOnce : family.eachClauseOnce = true := by decide
theorem noStrayClause : family.noStrayClause = true := by decide
theorem sourced : family.sourced = true := by decide
theorem wellKinded : shape.wellKinded = true := by decide
theorem findingsCited : family.findingsCited [.ldstrType] = true := by decide
theorem findingsHaveReadings : Codicil.findingsHaveReadings FindingId = true := by decide
theorem crossVerdict : shape.crossVerdict = [] := by decide

/-! ## Examples

They run the checker, and Lean's kernel checks each by evaluation. A passing example shows
only that the checker agrees with what its author expected. -/

namespace Examples

/-- A module whose user string heap holds one string, at offset 1. -/
def literal (tok : Nat) : Bool := tok == 0x70000001

def run (tok : Nat) : Result Clause (Succ Ty) := (rule literal 8 tok ⟨[.null]⟩).run

example : run 0x70000001 = .ok (.fallThrough ⟨[.named .classType 8 .nil, .null]⟩) := by decide

-- A token of the TypeDef table, and one whose offset is not that of a string: invalid.
example : (run 0x02000007).failed = [.token] := by decide
example : (run 0x02000007).verdict? = some .invalid := by decide
example : (run 0x70000002).failed = [.token] := by decide

-- Offset 0 (finding F-119). The input decides: this module's input follows the working
-- choice, and an input that follows the other reading has the token accepted.
example : (run 0x70000000).failed = [.token] := by decide
example : (rule (· == 0x70000000) 8 0x70000000 ⟨[]⟩).run
    = .ok (.fallThrough ⟨[.named .classType 8 .nil]⟩) := by decide

-- An accepted load rests on finding F-118, whose other reading makes later uses of the
-- value fail.
example : (run 0x70000001).restsOn shape = [.ldstrType] := by decide

end Examples

end Codicil.Ldstr
