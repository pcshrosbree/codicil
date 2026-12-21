/-!
# Sources, findings and clauses

Every clause of every rule carries, as data, the place it comes from. This file
defines that data: places in the admitted texts, findings, conventions, rulings
and clauses. It contains no reading of the standard.

A clause cites places in the standard and in the augments document. Where the
texts do not settle what the clause says, it cites a *finding* as well. The
finding states the question once, with the working choice, each other reading
the texts allow, the convention the working choice applies if any, and the
ruling once there is one.
-/

namespace Codicil

/-- The partitions of ECMA-335 admitted as authority. -/
inductive Partition where
  | I | II | III
  deriving DecidableEq, Repr

/-- The partition's Roman numeral. -/
def Partition.numeral : Partition → String
  | .I => "I" | .II => "II" | .III => "III"

/-- A section number as it is written, for example `§III.3.43`. -/
def sectionName (p : Partition) (sect : List Nat) : String :=
  "§" ++ p.numeral ++ String.join (sect.map fun n => "." ++ toString n)

/-- A place in the admitted texts. -/
inductive Place where
  /-- ECMA-335, 6th edition (June 2012): a partition, a section number within it,
  and a locator for the paragraph, table or list item within that section. -/
  | standard (partition : Partition) (sect : List Nat) (paragraph : String)
  /-- The ECMA-335 augments document: the feature area, the heading the text
  appears under, and the section of the standard that the text amends. -/
  | augment (area : String) (heading : String) (partition : Partition) (sect : List Nat)
  /-- A heading of the augments document, cited for what the text under it says
  and not as an amendment of a section. -/
  | augmentHeading (area : String) (heading : String)
  deriving DecidableEq, Repr

/-- The place as it is written in documentation, for example
`§III.3.43, Correctness, sentence 1`. -/
def Place.cite : Place → String
  | .standard p sect para => sectionName p sect ++ ", " ++ para
  | .augment area heading p sect =>
    "Augments, " ++ area ++ ", “" ++ heading ++ "”, amending " ++ sectionName p sect
  | .augmentHeading area heading => "Augments, " ++ area ++ ", “" ++ heading ++ "”"

/-- The two ways an instruction can be rejected. They are never merged.

* `invalid`: the code is not correct CIL; the standard leaves its behaviour
  unspecified (§III.1.8).
* `unverifiable`: the code is correct CIL that falls outside the verifiable
  subset (§III.1.8). -/
inductive Verdict where
  | invalid | unverifiable
  deriving DecidableEq, Repr

/-! ## Conventions

A convention is a working rule for a whole class of findings. It is in force
until it is changed, and it is not a ruling: each clause that applies it stays
under an open finding, which is ruled on singly. -/

/-- The conventions in force. -/
inductive Convention where
  /-- A wrong operand type: invalid, or only unverifiable? -/
  | C1
  /-- The sources are silent: accept, or reject? -/
  | C2
  /-- The text gives no ground to choose between two readings, and one accepts
  more than the other: which is the working choice? -/
  | C3
  deriving DecidableEq, Repr

def Convention.name : Convention → String
  | .C1 => "C-1" | .C2 => "C-2" | .C3 => "C-3"

/-- The convention's text. -/
def Convention.statement : Convention → String
  | .C1 =>
    "A condition on the type of an operand makes an instruction invalid where the standard \
     says so: in a Correctness paragraph; in an operand type table; or in normative text \
     that names the type, among those tracked by the CLI, that an operand must have. Every \
     other condition on an operand's type, and in particular every one stated with \
     verifier-assignable-to or assignable-to in a Verifiability paragraph, makes it \
     unverifiable."
  | .C2 =>
    "Where the admitted sources do not say what a use means or whether it is allowed, it is \
     invalid. Each application of this convention is a clause or shared definition that \
     cites a finding, and the finding names C-2. The convention is about uses the standard \
     leaves undefined: it does not apply where the standard defines a use and is silent \
     only about some further condition."
  | .C3 =>
    "Where the text gives no ground to choose between two readings of a finding, and one \
     reading accepts everything the other accepts and more, the working choice is the \
     reading that accepts less. The convention applies only where the project's advisor \
     has read the passages independently and agrees that the text gives no ground. Each \
     application names C-3, and stays open for a ruling of its own. The convention does \
     not apply where each reading accepts something the other rejects, or where both \
     readings reject the same code and differ only in how they class the rejection."

/-- The text of the standard a convention rests on. -/
def Convention.restsOn : Convention → List Place
  | .C1 =>
    [ .standard .III [1, 8] "paragraph 5"
    , .standard .III [1, 5] "paragraph 1, and the sentences on Table III.2" ]
  | .C2 =>
    [ .standard .III [1, 8] "paragraph 2"
    , .standard .III [1, 8, 1] "paragraph 2"
    , .standard .I [8, 8] "\"Verification is necessarily conservative\"" ]
  | .C3 =>
    [ .standard .III [1, 8] "paragraph 2"
    , .standard .I [8, 8] "\"Verification is necessarily conservative\"" ]

/-! ## Findings and rulings -/

/-- How the admitted sources fall short at one place. -/
inductive FindingKind where
  /-- The sources say nothing. -/
  | silent
  /-- The sources can be read in more than one way. -/
  | ambiguous
  /-- Two places in the sources disagree. -/
  | conflict
  /-- A law the project was asked to prove does not hold of the text as written. -/
  | failedLaw
  deriving DecidableEq, Repr

/-- What another reading would change, compared with the working choice. -/
inductive Effect where
  /-- It accepts something the working choice rejects. -/
  | acceptsMore
  /-- It rejects something the working choice accepts. -/
  | rejectsMore
  /-- It changes only the verdict of a rejection. -/
  | verdictOnly
  /-- Its effect on a verdict is not established: it has not been worked out, or
  it is none for the rules written so far. No clause may cite a finding that has
  such a reading (`cited_findings_have_established_effects` in
  `Codicil/Registry.lean`). -/
  | notEstablished
  deriving DecidableEq, Repr

/-- A reading of the sources other than the working choice. -/
structure Alternative where
  reading : String
  effect : Effect
  deriving Repr

/-- What a ruling rests on. -/
inductive RulingBasis where
  /-- It follows the text. -/
  | text
  /-- It follows an observed behaviour. -/
  | observed
  /-- It is a choice, where the sources are silent. -/
  | choice
  deriving DecidableEq, Repr

/-- A ruling on a finding. It is recorded in the finding it rules on. -/
structure Ruling where
  /-- The ruling's number: ruling 1 is written R-001. -/
  number : Nat
  /-- The date, as year-month-day. -/
  date : String
  /-- The reading chosen: 0 for the working choice, `n` for the `n`-th
  alternative. -/
  chosen : Nat
  basis : RulingBasis
  /-- The identifier of the observation cited, when the basis is an observed
  behaviour. -/
  observation : Option String := none
  note : String := ""
  deriving Repr

/-- A place where the admitted sources are silent, ambiguous or in conflict. -/
structure Finding where
  /-- The finding's number: finding 6 is written F-006. -/
  number : Nat
  kind : FindingKind
  /-- The places in the sources that the finding is about. -/
  about : List Place
  /-- The question, stated once. -/
  summary : String
  /-- What this project does meanwhile. -/
  workingChoice : String
  /-- The convention the working choice applies, if any. -/
  convention : Option Convention := none
  /-- Every other reading the sources allow, each with its effect. -/
  alternatives : List Alternative
  ruling : Option Ruling := none
  /-- If no clause cites the finding yet: why not. -/
  pending : Option String := none
  deriving Repr

private def pad3 (n : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (3 - s.length) '0') ++ s

/-- The finding's identifier, for example `F-006`. -/
def Finding.id (f : Finding) : String := "F-" ++ pad3 f.number

/-- The ruling's identifier, for example `R-001`. -/
def Ruling.id (r : Ruling) : String := "R-" ++ pad3 r.number

/-- Does some reading of the finding reject something the working choice
accepts? Only then does an acceptance rest on the finding. A reading whose effect
is not established counts, on the side of caution; no clause can cite a finding
that has one, so none reaches an outcome today. -/
def Finding.couldReject (f : Finding) : Bool :=
  f.alternatives.any fun a => a.effect == .rejectsMore || a.effect == .notEstablished

/-- Is the effect of every other reading of the finding established? -/
def Finding.effectsEstablished (f : Finding) : Bool :=
  f.alternatives.all fun a => a.effect != .notEstablished

/-- How firm the ground under a clause or an outcome is. -/
inductive Basis where
  /-- The text of the standard or of the augments document. -/
  | text
  /-- A ruling, with what the ruling rests on. -/
  | ruling (basis : RulingBasis)
  /-- A working choice under an open finding. -/
  | workingChoice
  deriving DecidableEq, Repr

/-- Weaker bases have higher ranks. -/
def Basis.rank : Basis → Nat
  | .text => 0
  | .ruling .text => 1
  | .ruling .observed => 2
  | .ruling .choice => 3
  | .workingChoice => 4

/-- The weaker of two bases. -/
def Basis.weaker (a b : Basis) : Basis := if a.rank < b.rank then b else a

/-- The weakest of a list of bases; `text` for the empty list. -/
def Basis.weakest (bs : List Basis) : Basis := bs.foldl Basis.weaker .text

def Basis.describe : Basis → String
  | .text => "the text"
  | .ruling .text => "a ruling that follows the text"
  | .ruling .observed => "a ruling that follows an observed behaviour"
  | .ruling .choice => "a ruling that is a choice where the sources are silent"
  | .workingChoice => "a working choice under an open finding"

/-- The basis a finding gives: its ruling's basis, or a working choice while it
is open. -/
def Finding.basis (f : Finding) : Basis :=
  match f.ruling with
  | some r => .ruling r.basis
  | none => .workingChoice

/-- The findings of one family of rules. `F` is the type of their identifiers,
so that a clause can cite a finding only if it exists. -/
class Findings (F : Type) where
  info : F → Finding
  /-- Every finding of the family, in order. -/
  all : List F

/-- The findings a family may cite when its rule uses a group of clauses shared
with other families: those of the group, and its own. A finding of the group
then has one identifier, whichever family cites it. -/
inductive WithGroup (G F : Type) where
  | group (g : G)
  | own (f : F)
  deriving DecidableEq, Repr

/-- What `WithGroup G F` becomes when the group's findings and the family's own
are each given a place in a larger type. -/
def WithGroup.elim {G F H : Type} (onGroup : G → H) (onOwn : F → H) : WithGroup G F → H
  | .group g => onGroup g
  | .own f => onOwn f

instance {G F : Type} [Findings G] [Findings F] : Findings (WithGroup G F) where
  info := WithGroup.elim Findings.info Findings.info
  all := (Findings.all (F := G)).map .group ++ (Findings.all (F := F)).map .own

/-! ## Clauses -/

/-- Where a clause comes from: a place in the texts, or a finding. -/
inductive Source (F : Type) where
  | text (place : Place)
  | finding (f : F)
  deriving DecidableEq, Repr

/-- What a clause does in a rule. -/
inductive ClauseKind where
  /-- A condition. `onFail` is the verdict when it does not hold. -/
  | requires (onFail : Verdict)
  /-- Defines part of the result (the stack after, a successor). It cannot fail. -/
  | defines
  /-- Records that something is accepted. It cannot fail. It exists so that a
  choice to accept is a clause with a source like any other. -/
  | allows
  deriving DecidableEq, Repr

/-- The data attached to one clause. -/
structure ClauseInfo (F : Type) where
  kind : ClauseKind
  /-- A one-line statement of the clause in English. The formal statement is the
  line of the rule that carries the clause; this line is for the reader, and Lean
  does not check that the two agree. -/
  text : String
  /-- Where the clause comes from. Never empty. -/
  sources : List (Source F)
  /-- If the clause states less than its sources do: what is left out, and why. -/
  leftOut : Option String := none
  deriving Repr

/-- A source with its finding renamed. -/
def Source.map {F G : Type} (g : F → G) : Source F → Source G
  | .text place => .text place
  | .finding f => .finding (g f)

/-- A clause's data with its findings renamed. A clause of a shared group is
given to a family in this way. -/
def ClauseInfo.map {F G : Type} (g : F → G) (i : ClauseInfo F) : ClauseInfo G :=
  { kind := i.kind, text := i.text, sources := i.sources.map (Source.map g), leftOut := i.leftOut }

/-- The clauses of one family of rules, or of one group of clauses shared by
several families. `C` is the type of their identifiers and `F` that of the
findings they may cite. -/
class Clauses (C : Type) (F : outParam Type) where
  info : C → ClauseInfo F
  /-- Every clause, in order. -/
  all : List C

/-- The verdict when the clause fails. -/
def Clauses.onFail {C F : Type} [Clauses C F] (c : C) : Verdict :=
  match (Clauses.info c).kind with
  | .requires v => v
  | _ => .invalid

/-- The findings a clause cites. -/
def Clauses.findingsOf {C F : Type} [Clauses C F] (c : C) : List F :=
  (Clauses.info c).sources.filterMap fun
    | .finding f => some f
    | .text _ => none

/-- The basis of a clause: the weakest among its sources. -/
def Clauses.basis {C F : Type} [Clauses C F] [Findings F] (c : C) : Basis :=
  Basis.weakest ((Clauses.findingsOf c).map fun f => (Findings.info f).basis)

/-- "Only valid programs shall be verifiable" (§III.1.8.1, last paragraph): if
any failed clause is a validity condition the verdict is `invalid`. -/
def verdictOf {C F : Type} [Clauses C F] (failed : List C) : Verdict :=
  if failed.any (fun c => decide (Clauses.onFail c = .invalid)) then .invalid else .unverifiable

end Codicil
