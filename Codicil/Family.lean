import Codicil.Tree

/-!
# Families of rules, and the checks on their form

A rule covers a *family* of instructions: every encoding of one operation, and
every value of its parameter. Each family is one module, holding its findings,
its clauses with their data, its shape, its rule and its examples.

This file gives what every family module states about itself, and the checks on
its form. Each family proves the checks of itself, as theorems, so the library
does not build if one fails.
-/

namespace Codicil

/-- How a family's rule came to be written. -/
inductive Authorship where
  /-- Reconciled from the drafts of two authors, each of whom worked from the
  sources without seeing the other's draft. -/
  | blind
  /-- Written by one reader and shown to the authors as an example of the
  format. It is not the product of two independent readings. -/
  | example
  /-- Written by one reader before the authors' drafts, and not shown to them.
  It is compared with their drafts as a third reading. -/
  | thirdDraft
  /-- Written by the reader who reconciled the two authors' drafts, after those
  drafts, to carry out a decision of the maintainer. It is not the product of two
  independent readings. -/
  | afterDecision
  /-- Written by the reader who reconciled the two authors' drafts, to join what
  the two drafts state. It adds no reading of the sources: what it states is
  proved from the drafts. It is not the product of two independent readings. -/
  | joined
  /-- Drafted by one of the two authors, who worked from the sources without seeing
  the other's draft. The other author drafted something different for the same
  purpose, and both are kept. It is not the product of two independent readings. -/
  | oneDraft
  deriving DecidableEq, Repr

/-- One family of instructions. -/
structure Family (C : Type) where
  /-- The family's name, which is also the name of its page. -/
  name : String
  /-- The assembly forms the rule covers. -/
  forms : List String
  /-- What the rule is parameterised by. -/
  parameters : String
  /-- The section of the standard that describes the family. -/
  describedIn : Place
  /-- The clauses of the family's rule, in rule order. -/
  shape : Shape C
  authorship : Authorship

/-- A shared definition: a named predicate, table or function that rules use and
that is more than a lookup of input data. It records every place in the sources
it is written from, so that an amendment of any of them is not overlooked. -/
structure Definition where
  /-- The full name of the Lean declaration, or of the first of a group of
  declarations. -/
  name : String
  /-- What it defines, in one line. -/
  defines : String
  /-- The places in the sources it is written from. Never empty. -/
  cites : List Place
  authorship : Authorship
  /-- The full names of the other Lean declarations it covers, if any. -/
  others : List String := []
  /-- The numbers of the findings its statement depends on. -/
  findings : List Nat := []
  /-- For a condition: what a failure makes the code. -/
  onFail : Option Verdict := none
  /-- If it states less than its sources do: what is left out, and why. -/
  leftOut : Option String := none

/-- What one shared definition rests on, written beside the definition in its
own module, with the findings named in the module's own type of finding. Most
records are of definitions reconciled from two drafts; `authorship` says where
one is not. -/
structure Stated (F : Type) where
  /-- The full names of the Lean declarations the record covers, the main one
  first. Never empty. -/
  declarations : List String
  /-- What it defines, in one line. -/
  defines : String
  /-- The places in the sources it is written from. Never empty. -/
  cites : List Place
  /-- The findings its statement depends on. -/
  findings : List F := []
  /-- The numbers of the findings it depends on that another module of the library
  states. The registry checks that each names a finding. -/
  elsewhere : List Nat := []
  /-- For a condition: what a failure makes the code. -/
  onFail : Option Verdict := none
  /-- If it states less than its sources do: what is left out, and why. -/
  leftOut : Option String := none
  /-- How the record's declarations came to be written: by two blind authors,
  unless the record says otherwise. -/
  authorship : Authorship := .blind
  deriving Repr

/-- The record as a shared definition of the library, with the authorship the
record gives. -/
def Stated.toDefinition {F : Type} [Findings F] (s : Stated F) : Definition :=
  { name := s.declarations.headD ""
    defines := s.defines
    cites := s.cites
    authorship := s.authorship
    others := s.declarations.drop 1
    findings := s.elsewhere ++ s.findings.map fun f => (Findings.info f).number
    onFail := s.onFail
    leftOut := s.leftOut }

/-- Every record names a declaration and cites at least one place. -/
def Stated.allSourced {F : Type} (l : List (Stated F)) : Bool :=
  l.all fun s => !s.declarations.isEmpty && !s.cites.isEmpty

section
variable {C F : Type} [Clauses C F] [Findings F] [DecidableEq C] [DecidableEq F]

/-- Every clause of the family stands on exactly one line of its rule. -/
def Family.eachClauseOnce (f : Family C) : Bool :=
  (Clauses.all (C := C)).all fun c => f.shape.clauses.count c == 1

/-- Every line of the rule carries a clause of the family. -/
def Family.noStrayClause (f : Family C) : Bool :=
  f.shape.clauses.all fun c => (Clauses.all (C := C)).contains c

/-- Every clause has a source. -/
def Family.sourced (_f : Family C) : Bool :=
  (Clauses.all (C := C)).all fun c => !(Clauses.info c).sources.isEmpty

/-- Every finding of the family is cited by a clause, or says why none cites it.
A family that uses a group of shared clauses gives its own findings as
`required`: whether the group's findings are cited is checked across the whole
library, since a family need not use every clause of the group. -/
def Family.findingsCited (_f : Family C) (required : List F := Findings.all (F := F)) : Bool :=
  required.all fun x =>
    ((Clauses.all (C := C)).any fun c => (Clauses.findingsOf c).contains x)
      || (Findings.info x).pending.isSome

end

/-- Every finding gives at least one reading other than the working choice. -/
def findingsHaveReadings (F : Type) [Findings F] : Bool :=
  (Findings.all (F := F)).all fun x => !(Findings.info x).alternatives.isEmpty

/-- A ruling chooses a reading the finding lists. -/
def rulingsChooseAReading (F : Type) [Findings F] : Bool :=
  (Findings.all (F := F)).all fun x =>
    match (Findings.info x).ruling with
    | some r => r.chosen ≤ (Findings.info x).alternatives.length
    | none => true

end Codicil
