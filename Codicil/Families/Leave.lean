import Codicil.Families.Branches

/-!
# leave — exit a protected region of code (§III.3.46)

The rule asks that the offset be one the form can hold; that the target be an instruction of the
method, outside any sequence that creates a delegate but for its start; and the five conditions of
§I.12.4.2.8.2.8, over the method's exception table. Those are the definitions `leaveSource1` to
`leaveTarget2` of `Codicil/Exceptions/Flow.lean`, each written there twice, with a proof that the two
forms agree. Control goes to the target only, with an empty stack.

The rule was reconciled from the drafts of two authors, and compared with a third draft, written
before theirs and not shown to them, whose place it takes. The third draft had its own exception
table and its own form of the five conditions, took the target as an address, and had no clause on
the offset or on the creation of a delegate. Author 1's draft had none on the latter either. The
three drafts give the same answer on findings F-004, F-005, F-010 and F-020, which keep the numbers
that the third draft gave them. The texts of F-004 and F-005 were corrected after the rules were read.

The rule reads no type, and is stated over any type of types.

What is left out: the finally handlers that run on the way to the target, and the merge of states
there.
-/

namespace Codicil.Leave

open Codicil
open Codicil.Branches (OffsetForm Fits Site validTarget Page offsetInfo targetInfo delegateInfo
  noFallThrough)

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## Findings -/

inductive FindingId where
  | noVerifiability | disjointFromWhat | exitFilter | withinHandler
  deriving DecidableEq, Repr

def FindingId.info : FindingId → Finding
  | .noVerifiability =>
    { number := 4
      kind := .silent
      about :=
        [ std .III [3, 46] "Verifiability"
        , std .III [1, 8] "whole section"
        , std .I [12, 4, 2, 8, 2] "the sentence beginning \"If all rules are satisfied\"" ]
      summary := "The Verifiability paragraph of leave says only \"See §III.1.8 for details\", \
        and §III.1.8 does not mention leave. The conditions on leave are in §I.12.4.2.8.2.8. \
        The subclause above it, §I.12.4.2.8.2, says that an instruction which satisfies all \
        such rules is valid with respect to exception handling."
      workingChoice := "Every condition of §I.12.4.2.8.2.8 is a validity condition. The finding is \
        about these alone. leave has one condition of verifiability beside them, on the \
        sequences of instructions that create a delegate (§III.1.8.1.5), which is under finding \
        F-218."
      alternatives :=
        [ { reading := "The conditions of §I.12.4.2.8.2.8 are what the Verifiability paragraph \
              of leave refers to: a leave that fails one is unverifiable, and not invalid. \
              Against this reading, §I.12.4.2.8.2 states its rules as rules of validity, and \
              the reference to §III.1.8 gives no ground to set that aside."
            effect := .verdictOnly } ] }
  | .disjointFromWhat =>
    { number := 5
      kind := .ambiguous
      about := [ std .I [12, 4, 2, 8, 2, 8] "source, rules 2 and 3" ]
      summary := "The phrase \"the first instruction of a disjoint protected block\" does \
        not say what the block is disjoint from. In source rule 2 of §I.12.4.2.8.2.8, the block is \
        presumably disjoint from the protected block that contains the source, the leave \
        instruction. In source rule 3 the source is in a handler, and the candidates are \
        that handler, its associated protected block, or the whole exception entry. \
        §I.12.4.2.7 defines \"disjoint\" for pairs of exception entries, not for pairs of \
        blocks. The candidates give different results only for a protected block that \
        overlaps the handler, or its associated protected block, without lying within it. \
        §I.12.4.2.7 allows no such block. By its rules for pairs of exception entries, a \
        protected block that shares an address with one of those two regions lies within \
        it, or is the associated protected block itself, or encloses the whole entry. In \
        the first two cases the target is within the handler or within the associated \
        protected block, which rule 3 allows in any case; in the third no candidate calls \
        the block disjoint. So the candidates agree on every exception table that \
        §I.12.4.2.7 allows. That is argued here; it is not a theorem of the library. The \
        rule takes the exception table as given and does not check it against §I.12.4.2.7, \
        so on a table that subclause forbids the candidates can differ. Whether such a table is \
        valid is finding F-068."
      workingChoice := "The protected block in that phrase is disjoint from the block that \
        contains the source: in rule 2 the protected block that contains it, and in rule 3 the \
        handler that contains it. Two blocks are disjoint when they share no address."
      alternatives :=
        [ { reading := "In rule 3 the block is disjoint from the handler's associated \
              protected block. The reading changes the answer both ways, on tables that \
              §I.12.4.2.7 forbids. It accepts a leave from the handler to the first \
              instruction of a protected block that overlaps the handler, starts before it and \
              shares no address with the associated protected block. It rejects a leave from \
              the handler to the first instruction of a protected block that overlaps the \
              associated protected block, starts before it and shares no address with the \
              handler."
            effect := .rejectsMore }
        , { reading := "In rule 3 the block is disjoint from the whole exception entry: from \
              the handler and from its associated protected block. On a table that \
              §I.12.4.2.7 forbids, a leave from the handler to the first instruction of a \
              protected block that overlaps the associated protected block, starts before \
              it and shares no address with the handler is then rejected."
            effect := .rejectsMore } ] }
  | .exitFilter =>
    { number := 10
      kind := .conflict
      about :=
        [ std .III [3, 46] "Description, paragraph 2"
        , std .I [12, 4, 2, 8, 2, 8] "source, rule 1, and the note after it" ]
      summary := "According to its description, leave \"can be used to exit a try, filter, or \
        catch block\". Partition I disagrees. Its §I.12.4.2.8.2.8 says that if the source is \
        within a filter the target shall be within the same filter. The note that follows \
        says control \"cannot be transferred out of a filter, fault handler, or finally \
        handler via the leave(.s) instruction\"."
      workingChoice := "Follow §I.12.4.2.8.2.8, which states the rule: leave cannot exit a \
        filter."
      alternatives :=
        [ { reading := "Follow the description of leave in Partition III: leave can exit a \
              filter."
            effect := .acceptsMore } ] }
  | .withinHandler =>
    { number := 20
      kind := .conflict
      about :=
        [ std .III [3, 34] "Description, the sentence beginning \"In particular\""
        , std .III [3, 35] "Description, the sentence beginning \"In particular\""
        , std .I [12, 4, 2, 8, 2, 8] "source, rule 1"
        , std .I [12, 4, 2, 8, 2] "the sentence in parentheses beginning \"Obviously\"" ]
      summary := "The description of endfilter says that \"it is not valid to execute a ret or \
        leave instruction within a filter block\", and that of endfinally that it is not \
        valid \"to execute a ret or leave instruction within a finally (or fault) block\". \
        Yet source rule 1 of §I.12.4.2.8.2.8 allows a leave whose source is within a filter, \
        fault handler or finally handler, if its target is within the same one. \
        §I.12.4.2.8.2 says that an instruction its rules allow \"shall still follow all other \
        validity rules\". Read together, these passages say that no leave within such a \
        region is valid, even one that source rule 1 allows."
      workingChoice := "The rule written so far follows source rule 1 alone: it accepts a \
        leave within a filter, fault handler or finally handler whose target is within the \
        same one. That accepts what the descriptions of endfilter and endfinally call not \
        valid."
      alternatives :=
        [ { reading := "The descriptions of endfilter and endfinally govern as well: a leave \
              whose source is within a filter, a fault handler or a finally handler is \
              invalid, wherever its target is."
            effect := .rejectsMore } ] }

instance : Findings FindingId where
  info := FindingId.info
  all := [.noVerifiability, .disjointFromWhat, .exitFilter, .withinHandler]

/-- The findings that a clause of `leave` may cite: those above, and those that the branches
share. -/
abbrev Cited := WithGroup Branches.Cited FindingId

/-! ## Clauses -/

/-- The section, for the clause on the offset. -/
private def page : Page := { sect := [3, 46], name := "leave" }

inductive Clause where
  | offset | target | delegate | srcSealed | srcProtected | srcCatch | tgtHandler | tgtProtected
  | result
  deriving DecidableEq, Repr

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo Cited
  | .offset => (offsetInfo page).map .group
  | .target =>
    { kind := requires invalid
      text := "the target, the address of the next instruction plus the offset, is the first byte \
        of an instruction of the method; for an instruction with prefixes that is its first prefix"
      sources :=
        [ .text (std .III [3, 46] "Description, paragraph 1 (\"from the beginning of the instruction following the current instruction\")")
        , .text (std .III [3, 46] "Description, last paragraph (\"If an instruction has one or more prefix codes, control can only be transferred to the first of these prefixes.\")")
        , .text (std .III [3, 46] "Correctness (\"Correct CIL requires the computed destination lie within the current method.\")")
        , .text (std .III [1, 7, 6] "whole section")
        , .text (std .III [1, 7, 2] "paragraphs 1-2")
        , .text (std .III [1, 7, 1] "the paragraph beginning \"Instruction prefixes extend\"")
        , .text (std .III [2] "paragraph 1 (\"It is not valid CIL to branch to the instruction following the prefix, but the prefix itself is a valid branch target.\")")
        , .finding (.group (.own .targetVerdict)) ] }
  | .delegate =>
    let shared := delegateInfo.map .group
    { shared with
      sources := shared.sources ++
        [ .text (std .III [3, 46] "Description, paragraph 2 (\"The leave instruction is similar to the br instruction\")")
        , .finding (.group (.own .delegateLeave)) ] }
  | .srcSealed =>
    { kind := requires invalid
      text := "if the source is within a filter, fault handler or finally handler, the \
               target is within the same one"
      sources :=
        [ .text (std .I [12, 4, 2, 8, 2, 8] "source, rule 1")
        , .text (std .III [3, 46] "Description, paragraph 3 (\"It is not valid to use a leave instruction to exit a finally block.\")")
        , .finding (.own .exitFilter), .finding (.own .withinHandler)
        , .finding (.own .noVerifiability)
        , .finding (.group (.exceptions .associatedTryPermission)) ]
      leftOut := some "That a leave within a filter, a finally handler or a fault handler is not \
        valid wherever it goes, as §III.3.34 and §III.3.35 have it, is not stated: the working \
        choice of finding F-020." }
  | .srcProtected =>
    { kind := requires invalid
      text := "if the source is within a protected block, the target is within the same \
               protected block, within an enclosing protected block, the first instruction \
               of a disjoint protected block, or not within any protected block"
      sources :=
        [ .text (std .I [12, 4, 2, 8, 2, 8] "source, rule 2")
        , .text (std .III [3, 46] "Description, paragraph 4 (\"The leave instruction can be used to exit multiple nested blocks\")")
        , .finding (.own .noVerifiability)
        , .finding (.group (.exceptions .enclosingProtectedBlock))
        , .finding (.group (.exceptions .associatedTryPermission))
        , .finding (.group (.exceptions .sharedEnds)) ] }
  | .srcCatch =>
    { kind := requires invalid
      text := "if the source is within a catch handler or filtered handler, the target is \
               within the same handler, within the associated protected block, within a \
               protected block that encloses the handler, the first instruction of a \
               disjoint protected block, or not within any protected block"
      sources :=
        [ .text (std .I [12, 4, 2, 8, 2, 8] "source, rule 3")
        , .text (std .III [3, 46] "Description, paragraph 3 (\"it is valid from within a catch block to use a leave instruction to transfer control to any instruction within the associated try block\")")
        , .text (std .I [12, 4, 2, 8, 2, 9] "Examples 3 and 4")
        , .finding (.own .disjointFromWhat), .finding (.own .noVerifiability)
        , .finding (.group (.exceptions .associatedTryPermission))
        , .finding (.group (.exceptions .sharedEnds)) ] }
  | .tgtHandler =>
    { kind := requires invalid
      text := "if the target is within a filter or handler, the source is within the same one"
      sources :=
        [ .text (std .I [12, 4, 2, 8, 2, 8] "target, rule 1"), .finding (.own .noVerifiability)
        , .finding (.group (.exceptions .associatedTryPermission)) ] }
  | .tgtProtected =>
    { kind := requires invalid
      text := "if the target is within a protected block and is not its first instruction, \
               the source is within the same protected block or within its associated catch \
               handler or filtered handler"
      sources :=
        [ .text (std .I [12, 4, 2, 8, 2, 8] "target, rule 2, and the notes after it")
        , .text (std .I [12, 4, 2, 8, 2, 9] "Examples 3 and 4")
        , .finding (.own .noVerifiability)
        , .finding (.group (.exceptions .associatedHandler))
        , .finding (.group (.exceptions .associatedTryPermission)) ] }
  | .result =>
    { kind := defines
      text := "control goes to target with an empty stack; there is no fall-through"
      sources :=
        [ .text (std .III [3, 46] "Description, paragraphs 1 and 2 (\"The leave instruction empties the evaluation stack and ensures that the appropriate surrounding finally blocks are executed.\")")
        , .text (std .I [12, 4, 2, 8, 2, 8] "the note after source, rule 3 (\"a leave from outside of exception handling acts like a branch, with the side-effect of emptying the evaluation stack\")")
        , .text noFallThrough
        , .finding (.group (.own .noPathAfter)) ]
      leftOut := some "The finally handlers that run on the way are entered by the exception \
        mechanism, and not by this instruction. The merge of the states that arrive at the target \
        is for the judgment on control flow in a whole method (§III.1.8.1.3)." }

instance : Clauses Clause Cited where
  info := Clause.info
  all :=
    [.offset, .target, .delegate, .srcSealed, .srcProtected, .srcCatch, .tgtHandler, .tgtProtected,
     .result]

/-! ## The rule -/

def shape : Shape Clause :=
  .test .offset <|
  .bind .target <|
  .test .delegate <|
  .test .srcSealed <|
  .test .srcProtected <|
  .test .srcCatch <|
  .test .tgtHandler <|
  .test .tgtProtected <|
  .done .result

/-- `form`: the long or the short form; `offset`: the operand; `site`: the method's instructions and
exception table, and the place of the `leave`, whose address is its source; `s`: the state before the
instruction. The stack is not read, so nothing is hidden when the target is bad. -/
def rule {Tok Ty : Type} (form : OffsetForm) (offset : Int) (site : Site Tok) (s : State Ty) :
    Rule Clause (Succ Ty) shape :=
  .test Clause.offset (Fits form offset) <|
  .bind Clause.target (validTarget site.code site.next offset) fun target =>
  .test Clause.delegate (target ∉ site.interior) <|
  .test Clause.srcSealed (Exceptions.leaveSource1 site.table site.address target = true) <|
  .test Clause.srcProtected (Exceptions.leaveSource2 site.table site.address target = true) <|
  .test Clause.srcCatch (Exceptions.leaveSource3 site.table site.address target = true) <|
  .test Clause.tgtHandler (Exceptions.leaveTarget1 site.table site.address target = true) <|
  .test Clause.tgtProtected (Exceptions.leaveTarget2 site.table site.address target = true) <|
  .done Clause.result (.branchTo target (s.withStack []))

def family : Family Clause where
  name := "leave"
  forms := ["leave target", "leave.s target"]
  parameters := "the offset of the target, and the form (long or short)"
  describedIn := std .III [3, 46] "whole section"
  shape := shape
  authorship := .blind

/-! ## Checks on the form -/

theorem eachClauseOnce : family.eachClauseOnce = true := by decide
theorem noStrayClause : family.noStrayClause = true := by decide
theorem sourced : family.sourced = true := by decide
theorem wellKinded : shape.wellKinded = true := by decide
theorem findingsCited :
    family.findingsCited
      ((Findings.all (F := FindingId)).map .own ++
        [ .group (.own .targetVerdict), .group (.own .delegateLeave), .group (.own .noPathAfter)
        , .group (.exceptions .enclosingProtectedBlock), .group (.exceptions .associatedHandler)
        , .group (.exceptions .associatedTryPermission), .group (.exceptions .sharedEnds) ])
      = true := by decide
theorem findingsHaveReadings : Codicil.findingsHaveReadings FindingId = true := by decide
theorem rulingsChooseAReading : Codicil.rulingsChooseAReading FindingId = true := by decide

/-- No validity clause of this rule needs a verifiability clause. -/
theorem crossVerdict : shape.crossVerdict = [] := by decide

/-! ## Examples

These run the checker on small exception tables, and Lean's kernel checks each by
evaluation. They cover each arrangement of exception entries the standard defines
(§I.12.4.2.7): nested, disjoint and mutually protecting. A passing example shows
only that the checker agrees with what its author expected. A block is written by its first and last
address; an entry gives the start and the length of each. -/

namespace Examples

open Codicil.Exceptions (Table)

/-- One entry: a protected block over 4 to 7 with a finally handler over 8 to 11. -/
def single : Table Nat := [⟨4, 4, 8, 4, .finally⟩]

/-- The same with a fault handler. -/
def fault : Table Nat := [⟨4, 4, 8, 4, .fault⟩]

/-- **Mutually protecting:** two catch handlers, over 8 to 11 and 12 to 15, on one protected block
over 4 to 7. -/
def twoHandlers : Table Nat := [⟨4, 4, 8, 4, .catch 0⟩, ⟨4, 4, 12, 4, .catch 1⟩]

/-- **Nested:** an inner protected block over 4 to 7 with a finally handler over 8 to 11, inside an
outer one over 2 to 19 with a catch handler over 20 to 23. -/
def nested : Table Nat := [⟨4, 4, 8, 4, .finally⟩, ⟨2, 18, 20, 4, .catch 0⟩]

/-- **Disjoint:** a protected block over 4 to 7 with a catch handler over 8 to 11, and one over 16 to
19 with a catch handler over 20 to 23. -/
def disjoint : Table Nat := [⟨4, 4, 8, 4, .catch 0⟩, ⟨16, 4, 20, 4, .catch 0⟩]

/-- A filtered handler: a protected block over 4 to 7, a filter over 8 to 11, its handler over 12 to
15. -/
def filtered : Table Nat := [⟨4, 4, 12, 4, .filtered 8⟩]

/-- A table that §I.12.4.2.7 forbids: the second protected block, 10 to 13, overlaps
the catch handler of the first entry, 12 to 15, and starts before it. -/
def overlapsHandler : Table Nat := [⟨4, 4, 12, 4, .catch 0⟩, ⟨10, 4, 20, 4, .catch 0⟩]

/-- Another table that §I.12.4.2.7 forbids: the second protected block, 4 to 7, overlaps
the protected block of the first entry, 6 to 9, and starts before it. -/
def overlapsProtected : Table Nat := [⟨6, 4, 12, 4, .catch 0⟩, ⟨4, 4, 20, 4, .catch 0⟩]

/-- **Nested in a catch handler:** an inner protected block over 12 to 17 with a catch handler over 18
to 21, inside the catch handler, over 12 to 23, of an outer protected block over 0 to 7. -/
def withinCatch : Table Nat := [⟨12, 6, 18, 4, .catch 0⟩, ⟨0, 8, 12, 12, .catch 0⟩]

/-- **Nested in the protected block of a catch handler:** an inner entry, a protected block over 2 to 3
with a catch handler over 4 to 5, inside an outer protected block over 0 to 7 with a catch handler
over 12 to 23. -/
def handlerWithinTry : Table Nat := [⟨2, 2, 4, 2, .catch 0⟩, ⟨0, 8, 12, 12, .catch 0⟩]

/-- **Nested in a catch handler:** an inner protected block over 13 to 14 with a finally handler over
15 to 17, inside the catch handler, over 12 to 23, of an outer protected block over 0 to 7. -/
def finallyWithinCatch : Table Nat := [⟨13, 2, 15, 3, .finally⟩, ⟨0, 8, 12, 12, .catch 0⟩]

/-- An instruction at `address`, in a method with one at every address below 40. The address 33 is
within a sequence that creates a delegate. -/
def site (table : Table Nat) (address : Nat) : Site Nat :=
  ⟨⟨List.range 40, 40⟩, table, [33], address, address + 1⟩

/-- A leave at `address` to `target`, with one item on the stack. -/
def run (table : Table Nat) (address target : Nat) (form : OffsetForm := .long) :
    Result Clause (Succ Unit) :=
  (rule form ((target : Int) - (address + 1 : Nat)) (site table address) ⟨[()]⟩).run

-- Out of a protected block to an address in no protected block. The stack is emptied.
example : run single 5 30 = .ok (.branchTo 30 ⟨[]⟩) := by decide
example : run single 5 30 (form := .short) = .ok (.branchTo 30 ⟨[]⟩) := by decide

-- Outside every block, forward and back.
example : run [] 5 30 = .ok (.branchTo 30 ⟨[]⟩) := by decide
example : run [] 5 0 = .ok (.branchTo 0 ⟨[]⟩) := by decide

-- The limits of the offset, on both sides, for each form.
example : (rule .short 127 (site [] 0) (⟨[]⟩ : State Unit)).run.failed = [.target] := by decide
example : (rule .short 128 (site [] 0) (⟨[]⟩ : State Unit)).run.failed = [.offset, .target] := by
  decide
example : (rule .long 128 (site [] 0) (⟨[]⟩ : State Unit)).run.failed = [.target] := by decide
example : (rule .long 2147483648 (site [] 0) (⟨[]⟩ : State Unit)).run.failed
    = [.offset, .target] := by decide
example : (rule .long 2147483648 (site [] 0) (⟨[]⟩ : State Unit)).run.verdict?
    = some .invalid := by decide

-- The target must be an instruction: 39 is, 40 is not.
example : (run single 5 39).failed = [] := by decide
example : (run single 5 40).failed = [.target] := by decide
example : (run single 5 40).verdict? = some .invalid := by decide

-- To an address within a sequence that creates a delegate: unverifiable (finding F-218).
example : (run single 5 33).failed = [.delegate] := by decide
example : (run single 5 33).verdict? = some .unverifiable := by decide
example : (run single 5 33).restsOn shape = [.group (.own .delegateLeave)] := by decide

-- Out of a finally handler: not allowed. Its last address is 11; 12 is outside.
example : (run single 11 30).failed = [.srcSealed] := by decide
example : (run single 11 30).verdict? = some .invalid := by decide
example : (run single 12 30).failed = [] := by decide

-- Out of a fault handler: not allowed. Within a finally handler: allowed, by the working choice of
-- finding F-020.
example : (run fault 9 30).failed = [.srcSealed] := by decide
example : (run single 9 11).failed = [] := by decide

-- Into a handler from outside: not allowed.
example : (run single 5 9).failed = [.tgtHandler] := by decide
example : (run single 5 9).verdict? = some .invalid := by decide

-- Into a try block: its first instruction, 4, is allowed; 5 is not.
example : (run single 30 4).failed = [] := by decide
example : (run single 30 5).failed = [.tgtProtected] := by decide
example : (run single 30 5).verdict? = some .invalid := by decide

-- Mutually protecting: from either catch handler back into the shared try block.
example : (run twoHandlers 9 5).failed = [] := by decide
example : (run twoHandlers 13 5).failed = [] := by decide

-- Nested: from the inner try to the enclosing try is allowed.
example : (run nested 5 15).failed = [] := by decide
-- From the outer try into the inner one, other than at its first instruction, is not.
example : (run nested 15 5).failed = [.tgtProtected] := by decide
example : (run nested 15 4).failed = [] := by decide

-- Disjoint: from one try to the first instruction of the other, 16, is allowed;
-- to its second instruction, 17, is not.
example : (run disjoint 5 16).failed = [] := by decide
example : (run disjoint 5 17).failed = [.srcProtected, .tgtProtected] := by decide
example : (run disjoint 5 17).verdict? = some .invalid := by decide

-- From a catch handler to the first instruction of a disjoint protected block.
example : (run disjoint 9 16).failed = [] := by decide
-- From a catch handler into the middle of a protected block that is not its own.
example : (run disjoint 9 17).failed = [.srcCatch, .tgtProtected] := by decide

-- From a protected block within a catch handler into the middle of the protected block associated
-- with that handler: source rule 3 and the target rules allow it, and source rule 2 does not. The
-- reading of finding F-078 that gives the permission of §III.3.46 priority would accept it. The table
-- meets the conditions of the library on tables.
example : Exceptions.wellFormed (site withinCatch 0).code (fun _ => false) withinCatch = true := by decide
example : (run withinCatch 13 2).failed = [.srcProtected] := by decide
example : (run withinCatch 13 2).restsOn shape
    = [ .own .noVerifiability, .group (.exceptions .enclosingProtectedBlock)
      , .group (.exceptions .associatedTryPermission), .group (.exceptions .sharedEnds) ] := by decide

-- Two more leaves that this reading would accept, each on a table that meets those conditions. From a
-- catch handler into a handler nested in its associated protected block: target rule 1 alone rejects.
example : Exceptions.wellFormed (site handlerWithinTry 0).code (fun _ => false) handlerWithinTry = true := by decide
example : (run handlerWithinTry 13 5).failed = [.tgtHandler] := by decide
example : (run handlerWithinTry 13 5).restsOn shape
    = [.own .noVerifiability, .group (.exceptions .associatedTryPermission)] := by decide
-- Out of a finally handler nested in a catch handler, to the protected block associated with the catch
-- handler: source rule 1 alone rejects.
example : Exceptions.wellFormed (site finallyWithinCatch 0).code (fun _ => false) finallyWithinCatch = true := by decide
example : (run finallyWithinCatch 16 2).failed = [.srcSealed] := by decide
example : (run finallyWithinCatch 16 2).restsOn shape
    = [ .own .exitFilter, .own .withinHandler, .own .noVerifiability
      , .group (.exceptions .associatedTryPermission) ] := by decide

-- The readings of "disjoint" in finding F-005 can differ only on a table that
-- §I.12.4.2.7 forbids. The rule follows the working choice: the block is disjoint from
-- the handler. From the first handler to the first instruction of the block that
-- overlaps it: rejected. The reading "disjoint from the associated protected block"
-- would accept this leave.
example : (run overlapsHandler 15 10).failed = [.srcCatch] := by decide
example : (run overlapsHandler 15 10).verdict? = some .invalid := by decide
-- From the handler to the first instruction of the block that overlaps the associated
-- protected block: accepted. Both other readings would reject this leave.
example : (run overlapsProtected 13 4).failed = [] := by decide

-- The readings of finding F-076 differ only on a table that §I.12.4.2.7 forbids, as it does this
-- one. From 7, which is within both protected blocks, to 8, which is within the first alone, and
-- the first does not enclose the second: rejected. The other reading would accept this leave, since
-- the first block encloses its source.
example : (run overlapsProtected 7 8).failed = [.srcProtected] := by decide

-- Out of a filter: not allowed, by the working choice of a finding.
example : (run filtered 9 30).failed = [.srcSealed] := by decide
example :
    (run filtered 9 30).restsOn shape
      = [ .own .exitFilter, .own .withinHandler, .own .noVerifiability
        , .group (.exceptions .associatedTryPermission) ] := by decide

-- An accepted leave rests on the findings that have a reading which would reject
-- more: the ones about a leave within a handler, about blocks that share a start or an end, about
-- "disjoint", about the handlers of a shared protected block, and about a path to the next
-- instruction. The list is made from the clauses of the rule, so it names the first
-- although this leave's source is in no handler.
example :
    (run single 5 30).restsOn shape
      = [ .own .withinHandler, .group (.exceptions .sharedEnds), .own .disjointFromWhat
        , .group (.exceptions .associatedHandler), .group (.own .noPathAfter) ] := by decide

end Examples

end Codicil.Leave
