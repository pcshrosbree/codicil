import Codicil.Families.Branches

/-!
# br — unconditional branch (§III.3.15)

The rule asks that the offset be one the form can hold, and that the target be an instruction of the
method, outside any sequence that creates a delegate but for its start, and one that a branch may
reach by the rules on exception handling. Control goes to the target only, with the stack as it was.
The stack is not read, so nothing is hidden when the target is bad.

What is left out: the merge of states at the target, and what is asked of the stack at the
instruction after the branch (finding F-219).
-/

namespace Codicil.Br

open Codicil Codicil.Types Codicil.Branches

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-- The section, for the clauses this family shares with others. -/
private def page : Page := { sect := [3, 15], name := "br" }

/-! ## Clauses -/

inductive Clause where
  | offset | target | delegate | source | protectedTarget | handlerTarget | result
  deriving DecidableEq, Repr

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo Cited
  | .offset => offsetInfo page
  | .target => targetInfo page
  | .delegate => delegateInfo
  | .source => sourceInfo page
  | .protectedTarget => protectedTargetInfo page
  | .handlerTarget => handlerTargetInfo page
  | .result =>
    { kind := defines
      text := "control goes to the target, with the stack as it was; there is no fall through"
      sources :=
        [ page.at "Stack Transition"
        , page.at "Description, sentence 1 (\"The br instruction unconditionally transfers control to target.\")"
        , .text (std .III [1, 8, 1, 1] "the paragraph beginning \"With the exception of the unconditional branch instructions\"")
        , .text noFallThrough ]
      leftOut := some "The merge of the states that arrive at the target, the \"type-consistency of \
        the stack, locals and arguments\" that Verifiability asks for, is for the judgment on \
        control flow in a whole method (§III.1.8.1.3). So is the demand of §I.12.4, item 5, on the \
        stack at the \
        instruction after the branch (finding F-219)." }

instance : Clauses Clause Cited where
  info := Clause.info
  all := [.offset, .target, .delegate, .source, .protectedTarget, .handlerTarget, .result]

/-! ## The rule -/

def shape : Shape Clause :=
  .test .offset <|
  .bind .target <|
  .test .delegate <|
  .test .source <|
  .test .protectedTarget <|
  .test .handlerTarget <|
  .done .result

/-- `form`: the long or the short form; `offset`: the operand; `site`: the method's instructions and
exception table, and the place of the branch; `s`: the state before the instruction. -/
def rule {Tok : Type} (form : OffsetForm) (offset : Int) (site : Site Tok) (s : State Ty) :
    Rule Clause (Succ Ty) shape :=
  .test Clause.offset (Fits form offset) <|
  .bind Clause.target (validTarget site.code site.next offset) fun target =>
  .test Clause.delegate (target ∉ site.interior) <|
  .test Clause.source (Exceptions.branchSource site.table site.address target = true) <|
  .test Clause.protectedTarget (Exceptions.branchTarget1 site.table site.address target = true) <|
  .test Clause.handlerTarget (Exceptions.branchTarget2 site.table site.address target = true) <|
  .done Clause.result (.branchTo target s)

def family : Family Clause where
  name := "br"
  forms := ["br target", "br.s target"]
  parameters := "the offset of the target, and the form (long or short)"
  describedIn := std .III [3, 15] "whole section"
  shape := shape
  authorship := .blind

/-! ## Checks on the form -/

theorem eachClauseOnce : family.eachClauseOnce = true := by decide
theorem noStrayClause : family.noStrayClause = true := by decide
theorem sourced : family.sourced = true := by decide
theorem wellKinded : shape.wellKinded = true := by decide
theorem findingsCited : family.findingsCited [ .own .targetVerdict
      , .exceptions .branchToTryStartStack, .exceptions .branchIntoTry ] = true := by decide

/-- No validity clause of this rule needs a verifiability clause. -/
theorem crossVerdict : shape.crossVerdict = [] := by decide

/-! ## Examples

They run the checker, and Lean's kernel checks each by evaluation. A passing example shows
only that the checker agrees with what its author expected. The method is that of
`Branches.Examples`: instructions at the addresses 0 to 11, a protected block over 3 and 4 with a
catch handler over 5 and 6, and the address 8 within a sequence that creates a delegate. The branch
is at the address 0 unless another is given, so an offset of 8 names the address 9. -/

namespace Examples

open Branches.Examples

/-- The rule on a stack that holds a null and an F beneath it. -/
def run (offset : Int) (address : Nat := 0) (form : OffsetForm := .long) :
    Result Clause (Succ Ty) := (rule form offset (site address) ⟨[.null, .floating]⟩).run

-- An accepted br: the stack is as it was, and control does not fall through.
example : run 8 = .ok (.branchTo 9 ⟨[.null, .floating]⟩) := by decide
example : run 8 (form := .short) = .ok (.branchTo 9 ⟨[.null, .floating]⟩) := by decide
example : (rule .long 8 (site 0) ⟨[]⟩).run = .ok (.branchTo 9 ⟨[]⟩) := by decide

-- The limits of the offset, on both sides, for each form. An offset within the limits that names no
-- instruction fails on the target.
example : (run 127 (form := .short)).failed = [.target] := by decide
example : (run 128 (form := .short)).failed = [.offset, .target] := by decide
example : (run (-128) (form := .short)).failed = [.target] := by decide
example : (run (-129) (form := .short)).failed = [.offset, .target] := by decide
example : (run 128).failed = [.target] := by decide
example : (run 2147483647).failed = [.target] := by decide
example : (run 2147483648).failed = [.offset, .target] := by decide
example : (run 2147483648).verdict? = some .invalid := by decide

-- An offset out of the limits of the short form whose sum is an instruction: the offset alone fails.
example : (rule .short 128 ⟨⟨[0, 2, 130], 131⟩, table, [], 0, 2⟩ ⟨[]⟩).run.failed = [.offset] := by
  decide

-- The next address as the length of the instruction gives it. br.s is one byte of opcode and one of
-- offset, so the next instruction is at 2; br has four bytes of offset, and the next one is at 5.
-- Each branches over one instruction of one byte.
example : (rule .short 1 ⟨⟨[0, 2, 3], 4⟩, [], [], 0, 2⟩ (Tok := Nat) ⟨[]⟩).run = .ok (.branchTo 3 ⟨[]⟩) := by
  decide
example : (rule .long 1 ⟨⟨[0, 5, 6], 7⟩, [], [], 0, 5⟩ (Tok := Nat) ⟨[]⟩).run
    = .ok (.branchTo 6 ⟨[]⟩) := by decide

-- The target: a branch back to the address 0, to itself, and one past the last instruction.
example : run (-1) = .ok (.branchTo 0 ⟨[.null, .floating]⟩) := by decide
example : (run (-2)).failed = [.target] := by decide
example : (run 11).failed = [.target] := by decide
example : (run 11).verdict? = some .invalid := by decide
example : (run 11).restsOn shape = [.own .targetVerdict] := by decide

-- To an address within a sequence that creates a delegate: unverifiable.
example : (run 7).failed = [.delegate] := by decide
example : (run 7).verdict? = some .unverifiable := by decide

-- Exception handling. To the first instruction of a protected block: accepted. To its second
-- instruction, into its handler, and out of either: invalid. Within either: accepted.
example : run 2 = .ok (.branchTo 3 ⟨[.null, .floating]⟩) := by decide
example : (run 3).failed = [.protectedTarget] := by decide
example : (run 3).verdict? = some .invalid := by decide
example : (run 4).failed = [.handlerTarget] := by decide
example : (run 4).verdict? = some .invalid := by decide
example : (run 5 (address := 3)).failed = [.source] := by decide
example : (run 3 (address := 5)).failed = [.source] := by decide
example : (run 5 (address := 3)).verdict? = some .invalid := by decide
example : run 0 (address := 3) = .ok (.branchTo 4 ⟨[.null, .floating]⟩) := by decide
example : run 0 (address := 5) = .ok (.branchTo 6 ⟨[.null, .floating]⟩) := by decide

end Examples

end Codicil.Br
