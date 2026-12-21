import Codicil.Family
import Codicil.State

/-!
# leave — exit a protected region of code (§III.3.46)

The conditions on `leave` are those of §I.12.4.2.8.2.8, over the method's
exception table. Each is written twice, as a proposition that follows the
standard's wording and as a function to `Bool`, with a proof that the two agree.

Written by one reader before the two authors' drafts, and not shown to them. It
is compared with their drafts as a third reading.
-/

namespace Codicil.Leave

open Codicil

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## The exception table, as input

One exception entry is one record: its protected block, its handler, and what
kind of handler it is. So which handler goes with which protected block is read
off the record and is not a search. -/

/-- A run of addresses: `start` is the address of the first instruction and
`stop` the address just past the last. -/
structure Region where
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

/-- The address is within the region. "An instruction is considered to be within a
block even if the source of the instruction is at the very start of that block"
(§I.12.4.2.8.2). -/
def Region.has (r : Region) (a : Nat) : Bool := r.start ≤ a && a < r.stop

/-- `q.encloses r`: every address of `r` is an address of `q`. -/
def Region.encloses (q r : Region) : Bool := q.start ≤ r.start && r.stop ≤ q.stop

/-- The two regions share no address. -/
def Region.disjoint (q r : Region) : Bool := q.stop ≤ r.start || r.stop ≤ q.start

/-- The kinds of handler (§I.12.4.2.7, last paragraph). A filtered handler has a
filter, which is a block of its own. -/
inductive HandlerKind where
  | catch
  | filtered (filter : Region)
  | finally
  | fault
  deriving DecidableEq, Repr

/-- One exception entry (§I.12.4.2.7). `protected` is the protected block, "also
called a try block". -/
structure Entry where
  «protected» : Region
  handler : Region
  kind : HandlerKind
  deriving DecidableEq, Repr

/-- Is the handler a catch handler or a filtered handler? -/
def Entry.catching (e : Entry) : Bool :=
  match e.kind with
  | .catch | .filtered _ => true
  | _ => false

/-- The blocks of the entry that `leave` cannot exit: its filter, if it has one,
and its handler, if that is a fault handler or a finally handler. -/
def Entry.sealed (e : Entry) : List Region :=
  match e.kind with
  | .catch => []
  | .filtered f => [f]
  | .finally | .fault => [e.handler]

/-- The filter, if any, and the handler of the entry. -/
def Entry.filterAndHandler (e : Entry) : List Region :=
  match e.kind with
  | .filtered f => [f, e.handler]
  | _ => [e.handler]

/-- **Associated.** The handler of `e` is associated with the protected block `b`
when it is a catch handler or filtered handler and `b` is the protected block of
`e`. Two entries can have the same protected block ("they mutually protect",
§I.12.4.2.7); the handlers of both are then associated with it. This is the one
definition of the word; both rules that use it use this. -/
def Entry.AssociatedWith (e : Entry) (b : Region) : Prop :=
  e.catching = true ∧ e.protected = b

def Entry.associatedWith (e : Entry) (b : Region) : Bool :=
  e.catching && decide (e.protected = b)

theorem Entry.associatedWith_iff (e : Entry) (b : Region) :
    e.associatedWith b = true ↔ e.AssociatedWith b := by
  simp [Entry.associatedWith, Entry.AssociatedWith]

/-! ## The conditions of §I.12.4.2.8.2.8

"For the source and each target of an instruction, consider each protected block,
filter, or handler that encloses that address" (§I.12.4.2.8.2). Each condition
therefore ranges over every entry of the table. -/

/-- The address is not within any protected block. -/
def InNoProtected (entries : List Entry) (a : Nat) : Prop :=
  ∀ q ∈ entries, q.protected.has a = false

/-- Source, rule 1: if the source is within a filter, fault handler or finally
handler, the target is within the same one. -/
def SrcSealed (entries : List Entry) (src tgt : Nat) : Prop :=
  ∀ e ∈ entries, ∀ r ∈ e.sealed, r.has src = true → r.has tgt = true

/-- Source, rule 2: if the source is within a protected block, the target is
within the same protected block, within an enclosing protected block, the first
instruction of a disjoint protected block, or not within any protected block. -/
def SrcProtected (entries : List Entry) (src tgt : Nat) : Prop :=
  ∀ e ∈ entries, e.protected.has src = true →
      e.protected.has tgt = true
    ∨ (∃ q ∈ entries, q.protected.encloses e.protected = true ∧ q.protected.has tgt = true)
    ∨ (∃ q ∈ entries, q.protected.disjoint e.protected = true ∧ q.protected.start = tgt)
    ∨ InNoProtected entries tgt

/-- Source, rule 3: if the source is within a catch handler or filtered handler,
the target is within the same handler, within the associated protected block,
within a protected block that encloses the handler, the first instruction of a
disjoint protected block, or not within any protected block. -/
def SrcCatch (entries : List Entry) (src tgt : Nat) : Prop :=
  ∀ e ∈ entries, e.catching = true → e.handler.has src = true →
      e.handler.has tgt = true
    ∨ (∃ q ∈ entries, e.AssociatedWith q.protected ∧ q.protected.has tgt = true)
    ∨ (∃ q ∈ entries, q.protected.encloses e.handler = true ∧ q.protected.has tgt = true)
    ∨ (∃ q ∈ entries, q.protected.disjoint e.handler = true ∧ q.protected.start = tgt)
    ∨ InNoProtected entries tgt

/-- Target, rule 1: if the target is within a filter or handler, the source is
within the same one. -/
def TgtHandler (entries : List Entry) (src tgt : Nat) : Prop :=
  ∀ e ∈ entries, ∀ r ∈ e.filterAndHandler, r.has tgt = true → r.has src = true

/-- Target, rule 2: if the target is within a protected block and is not its
first instruction, the source is within the same protected block or within its
associated catch handler or filtered handler. -/
def TgtProtected (entries : List Entry) (src tgt : Nat) : Prop :=
  ∀ e ∈ entries, e.protected.has tgt = true → tgt ≠ e.protected.start →
      e.protected.has src = true
    ∨ (∃ h ∈ entries, h.AssociatedWith e.protected ∧ h.handler.has src = true)

/-! ### The same conditions, computed -/

def inNoProtected (entries : List Entry) (a : Nat) : Bool :=
  entries.all fun q => !q.protected.has a

def srcSealed (entries : List Entry) (src tgt : Nat) : Bool :=
  entries.all fun e => e.sealed.all fun r => !r.has src || r.has tgt

def srcProtected (entries : List Entry) (src tgt : Nat) : Bool :=
  entries.all fun e =>
    !e.protected.has src
    || e.protected.has tgt
    || entries.any (fun q => q.protected.encloses e.protected && q.protected.has tgt)
    || entries.any (fun q => q.protected.disjoint e.protected && decide (q.protected.start = tgt))
    || inNoProtected entries tgt

def srcCatch (entries : List Entry) (src tgt : Nat) : Bool :=
  entries.all fun e =>
    !(e.catching && e.handler.has src)
    || e.handler.has tgt
    || entries.any (fun q => e.associatedWith q.protected && q.protected.has tgt)
    || entries.any (fun q => q.protected.encloses e.handler && q.protected.has tgt)
    || entries.any (fun q => q.protected.disjoint e.handler && decide (q.protected.start = tgt))
    || inNoProtected entries tgt

def tgtHandler (entries : List Entry) (src tgt : Nat) : Bool :=
  entries.all fun e => e.filterAndHandler.all fun r => !r.has tgt || r.has src

def tgtProtected (entries : List Entry) (src tgt : Nat) : Bool :=
  entries.all fun e =>
    !(e.protected.has tgt && decide (tgt ≠ e.protected.start))
    || e.protected.has src
    || entries.any (fun h => h.associatedWith e.protected && h.handler.has src)

theorem inNoProtected_iff {entries : List Entry} {a : Nat} :
    inNoProtected entries a = true ↔ InNoProtected entries a := by
  simp [inNoProtected, InNoProtected]

theorem srcSealed_iff {entries : List Entry} {src tgt : Nat} :
    srcSealed entries src tgt = true ↔ SrcSealed entries src tgt := by
  simp [srcSealed, SrcSealed]
  grind

theorem srcProtected_iff {entries : List Entry} {src tgt : Nat} :
    srcProtected entries src tgt = true ↔ SrcProtected entries src tgt := by
  simp [srcProtected, SrcProtected, inNoProtected_iff]
  grind

theorem srcCatch_iff {entries : List Entry} {src tgt : Nat} :
    srcCatch entries src tgt = true ↔ SrcCatch entries src tgt := by
  simp [srcCatch, SrcCatch, inNoProtected_iff, Entry.associatedWith_iff]
  grind

theorem tgtHandler_iff {entries : List Entry} {src tgt : Nat} :
    tgtHandler entries src tgt = true ↔ TgtHandler entries src tgt := by
  simp [tgtHandler, TgtHandler]
  grind

theorem tgtProtected_iff {entries : List Entry} {src tgt : Nat} :
    tgtProtected entries src tgt = true ↔ TgtProtected entries src tgt := by
  simp [tgtProtected, TgtProtected, Entry.associatedWith_iff]
  grind

instance (entries : List Entry) (src tgt : Nat) : Decidable (SrcSealed entries src tgt) :=
  decidable_of_iff _ srcSealed_iff
instance (entries : List Entry) (src tgt : Nat) : Decidable (SrcProtected entries src tgt) :=
  decidable_of_iff _ srcProtected_iff
instance (entries : List Entry) (src tgt : Nat) : Decidable (SrcCatch entries src tgt) :=
  decidable_of_iff _ srcCatch_iff
instance (entries : List Entry) (src tgt : Nat) : Decidable (TgtHandler entries src tgt) :=
  decidable_of_iff _ tgtHandler_iff
instance (entries : List Entry) (src tgt : Nat) : Decidable (TgtProtected entries src tgt) :=
  decidable_of_iff _ tgtProtected_iff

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
      workingChoice := "Every condition of §I.12.4.2.8.2.8 is a validity condition; leave has \
        no further verifiability condition."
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
        so on a table that subclause forbids the candidates can differ."
      workingChoice := "The protected block in that phrase is disjoint from the block that \
        contains the source: in rule 2 the protected block that contains it, and in rule 3 the \
        handler that contains it. Two blocks are disjoint when they share no address."
      alternatives :=
        [ { reading := "In rule 3 the block is disjoint from the handler's associated \
              protected block. On a table that §I.12.4.2.7 forbids, a leave from the handler \
              to the first instruction of a protected block that overlaps the handler, \
              starts before it and shares no address with the associated protected block is \
              then accepted."
            effect := .acceptsMore }
        , { reading := "In rule 3 the block is disjoint from the handler's associated \
              protected block; this is the reading above, with its other effect. On a table \
              that §I.12.4.2.7 forbids, a leave from the handler to the first instruction of \
              a protected block that overlaps the associated protected block, starts before \
              it and shares no address with the handler is then rejected."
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

/-! ## Clauses -/

inductive Clause where
  | target | srcSealed | srcProtected | srcCatch | tgtHandler | tgtProtected | result
  deriving DecidableEq, Repr

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo FindingId
  | .target =>
    { kind := requires invalid
      text := "target is the first byte of an instruction of the method"
      sources :=
        [ .text (std .III [3, 46] "Correctness")
        , .text (std .III [1, 7, 6] "whole section")
        , .text (std .III [1, 7, 2] "paragraph 1") ] }
  | .srcSealed =>
    { kind := requires invalid
      text := "if the source is within a filter, fault handler or finally handler, the \
               target is within the same one"
      sources :=
        [ .text (std .I [12, 4, 2, 8, 2, 8] "source, rule 1")
        , .finding .exitFilter, .finding .withinHandler, .finding .noVerifiability ] }
  | .srcProtected =>
    { kind := requires invalid
      text := "if the source is within a protected block, the target is within the same \
               protected block, within an enclosing protected block, the first instruction \
               of a disjoint protected block, or not within any protected block"
      sources :=
        [ .text (std .I [12, 4, 2, 8, 2, 8] "source, rule 2")
        , .finding .disjointFromWhat, .finding .noVerifiability ] }
  | .srcCatch =>
    { kind := requires invalid
      text := "if the source is within a catch handler or filtered handler, the target is \
               within the same handler, within the associated protected block, within a \
               protected block that encloses the handler, the first instruction of a \
               disjoint protected block, or not within any protected block"
      sources :=
        [ .text (std .I [12, 4, 2, 8, 2, 8] "source, rule 3")
        , .finding .disjointFromWhat, .finding .noVerifiability ] }
  | .tgtHandler =>
    { kind := requires invalid
      text := "if the target is within a filter or handler, the source is within the same one"
      sources :=
        [ .text (std .I [12, 4, 2, 8, 2, 8] "target, rule 1"), .finding .noVerifiability ] }
  | .tgtProtected =>
    { kind := requires invalid
      text := "if the target is within a protected block and is not its first instruction, \
               the source is within the same protected block or within its associated catch \
               handler or filtered handler"
      sources :=
        [ .text (std .I [12, 4, 2, 8, 2, 8] "target, rule 2"), .finding .noVerifiability ] }
  | .result =>
    { kind := defines
      text := "control goes to target with an empty stack; there is no fall-through"
      sources :=
        [ .text (std .III [3, 46] "Description, paragraphs 1 and 2")
        , .text (std .I [12, 4, 2, 8, 1] "the note beginning \"Most instructions can allow \
            control to fall through\"") ] }

instance : Clauses Clause FindingId where
  info := Clause.info
  all := [.target, .srcSealed, .srcProtected, .srcCatch, .tgtHandler, .tgtProtected, .result]

/-! ## The rule

`isInstr` says whether an address is the first byte of an instruction of the
method. `entries` is the exception table. `pc` is the address of the `leave`
instruction, its source, and `target` the address it names. -/

def shape : Shape Clause :=
  .test .target <|
  .test .srcSealed <|
  .test .srcProtected <|
  .test .srcCatch <|
  .test .tgtHandler <|
  .test .tgtProtected <|
  .done .result

def rule {Ty : Type} (isInstr : Nat → Bool) (entries : List Entry) (pc target : Nat)
    (s : State Ty) : Rule Clause (Succ Ty) shape :=
  .test Clause.target (isInstr target = true) <|
  .test Clause.srcSealed (SrcSealed entries pc target) <|
  .test Clause.srcProtected (SrcProtected entries pc target) <|
  .test Clause.srcCatch (SrcCatch entries pc target) <|
  .test Clause.tgtHandler (TgtHandler entries pc target) <|
  .test Clause.tgtProtected (TgtProtected entries pc target) <|
  .done Clause.result (.branchTo target (s.withStack []))

def family : Family Clause where
  name := "leave"
  forms := ["leave target", "leave.s target"]
  parameters := "the target address"
  describedIn := std .III [3, 46] "whole section"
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

/-! ## Examples

These run the checker on small exception tables, and Lean's kernel checks each by
evaluation. They cover each arrangement of exception entries the standard defines
(§I.12.4.2.7): nested, disjoint and mutually protecting. A passing example shows
only that the checker agrees with what its author expected. -/

namespace Examples

/-- One entry: a try block over addresses 4–8 with a finally handler over 8–12. -/
def single : List Entry := [⟨⟨4, 8⟩, ⟨8, 12⟩, .finally⟩]

/-- **Mutually protecting:** two catch handlers, 8–12 and 12–16, on one try block
4–8. -/
def twoHandlers : List Entry := [⟨⟨4, 8⟩, ⟨8, 12⟩, .catch⟩, ⟨⟨4, 8⟩, ⟨12, 16⟩, .catch⟩]

/-- **Nested:** an inner try 4–8 with a finally 8–12, inside an outer try 2–20 with
a catch handler 20–24. -/
def nested : List Entry := [⟨⟨4, 8⟩, ⟨8, 12⟩, .finally⟩, ⟨⟨2, 20⟩, ⟨20, 24⟩, .catch⟩]

/-- **Disjoint:** a try 4–8 with a catch 8–12, and a try 16–20 with a catch 20–24. -/
def disjoint : List Entry := [⟨⟨4, 8⟩, ⟨8, 12⟩, .catch⟩, ⟨⟨16, 20⟩, ⟨20, 24⟩, .catch⟩]

/-- A filtered handler: try 4–8, filter 8–12, handler 12–16. -/
def filtered : List Entry := [⟨⟨4, 8⟩, ⟨12, 16⟩, .filtered ⟨8, 12⟩⟩]

/-- A table that §I.12.4.2.7 forbids: the second protected block, 10–14, overlaps
the catch handler of the first entry, 12–16, and starts before it. -/
def overlapsHandler : List Entry := [⟨⟨4, 8⟩, ⟨12, 16⟩, .catch⟩, ⟨⟨10, 14⟩, ⟨20, 24⟩, .catch⟩]

/-- Another table that §I.12.4.2.7 forbids: the second protected block, 4–8, overlaps
the protected block of the first entry, 6–10, and starts before it. -/
def overlapsProtected : List Entry := [⟨⟨6, 10⟩, ⟨12, 16⟩, .catch⟩, ⟨⟨4, 8⟩, ⟨20, 24⟩, .catch⟩]

/-- Every address below 40 is an instruction. -/
def run (entries : List Entry) (pc target : Nat) : Result Clause (Succ Unit) :=
  (rule (fun a => a < 40) entries pc target ⟨[]⟩).run

-- Out of a try block to an address in no protected block.
example : run single 5 30 = .ok (.branchTo 30 ⟨[]⟩) := by decide

-- The target must be an instruction: 39 is, 40 is not.
example : (run single 5 39).failed = [] := by decide
example : (run single 5 40).failed = [.target] := by decide

-- Out of a finally handler: not allowed. Its last address is 11; 12 is outside.
example : (run single 11 30).failed = [.srcSealed] := by decide
example : (run single 12 30).failed = [] := by decide

-- Into a handler from outside: not allowed.
example : (run single 5 9).failed = [.tgtHandler] := by decide

-- Into a try block: its first instruction, 4, is allowed; 5 is not.
example : (run single 30 4).failed = [] := by decide
example : (run single 30 5).failed = [.tgtProtected] := by decide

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

-- From a catch handler to the first instruction of a disjoint protected block.
example : (run disjoint 9 16).failed = [] := by decide

-- The readings of "disjoint" in finding F-005 can differ only on a table that
-- §I.12.4.2.7 forbids. The rule follows the working choice: the block is disjoint from
-- the handler. From the first handler to the first instruction of the block that
-- overlaps it: rejected. The reading "disjoint from the associated protected block"
-- would accept this leave.
example : (run overlapsHandler 15 10).failed = [.srcCatch] := by decide
-- From the handler to the first instruction of the block that overlaps the associated
-- protected block: accepted. Both other readings would reject this leave.
example : (run overlapsProtected 13 4).failed = [] := by decide

-- Out of a filter: not allowed, by the working choice of a finding.
example : (run filtered 9 30).failed = [.srcSealed] := by decide
example :
    (run filtered 9 30).restsOn shape
      = [.exitFilter, .withinHandler, .noVerifiability] := by decide

-- An accepted leave rests on the findings that have a reading which would reject
-- more: the one about a leave within a handler, and the one about "disjoint". The
-- list is made from the clauses of the rule, so it names the first although this
-- leave's source is in no handler.
example :
    (run single 5 30).restsOn shape = [.withinHandler, .disjointFromWhat] := by decide

end Examples

end Codicil.Leave
