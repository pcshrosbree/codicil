/-!
# Sources, verdicts and clauses

Every clause of every rule carries, as data, the place it comes from. This file
defines that data. It contains no reading of the standard.
-/

namespace Codicil

/-- The partitions of ECMA-335 admitted as authority. -/
inductive Partition where
  | I | II | III
  deriving DecidableEq, Repr

/-- Where a clause comes from. -/
inductive Source where
  /-- ECMA-335, 6th edition (June 2012): a partition, a section number within it,
  and a locator for the paragraph, table or list item within that section. -/
  | standard (partition : Partition) (sect : List Nat) (paragraph : String)
  /-- The ECMA-335 augments document: the feature area, the heading the text
  appears under, and the section of the standard that the text amends. The
  headings are transcribed in `Codicil.Augments`, and every citation is checked
  against that table. -/
  | augment (area : String) (heading : String) (partition : Partition) (sect : List Nat)
  /-- A ruling made for this project, by its identifier in `RULINGS.md`. -/
  | ruling (id : String)
  /-- The admitted sources are silent. The clause is this project's working
  choice, and the string is the open question it raises. -/
  | convention (question : String)
  deriving DecidableEq, Repr

/-- The partition's Roman numeral. -/
def Partition.numeral : Partition → String
  | .I => "I" | .II => "II" | .III => "III"

/-- The source as it is written in documentation, for example
`§III.3.43, Correctness, sentence 1`. -/
def Source.cite : Source → String
  | .standard p sect para =>
    "§" ++ p.numeral ++ String.join (sect.map fun n => "." ++ toString n) ++ ", " ++ para
  | .augment area heading p sect =>
    "Augments, " ++ area ++ ", “" ++ heading ++ "”, amending §" ++ p.numeral
      ++ String.join (sect.map fun n => "." ++ toString n)
  | .ruling id => "Ruling " ++ id
  | .convention question => "A choice the sources do not make. Open question: " ++ question

/-- The two ways an instruction can be rejected. They are never merged.

* `invalid`: the code is not correct CIL; the standard leaves its behaviour
  unspecified (§III.1.8).
* `unverifiable`: the code is correct CIL that falls outside the verifiable
  subset (§III.1.8). -/
inductive Verdict where
  | invalid | unverifiable
  deriving DecidableEq, Repr

/-- What a clause does in a rule. -/
inductive ClauseKind where
  /-- A condition. `onFail` is the verdict when it does not hold. -/
  | requires (onFail : Verdict)
  /-- Defines part of the result (the stack after, a successor). It cannot fail. -/
  | defines
  /-- Records that something is accepted. It cannot fail. It exists so that a
  choice to accept, where the sources are silent, is a clause with a source like
  any other, and an accepted instruction can report that it rests on it. -/
  | allows
  deriving DecidableEq, Repr

/-- The data attached to one clause. -/
structure ClauseInfo where
  kind : ClauseKind
  /-- A one-line statement of the clause in English. The formal statement is the
  premise of the rule that carries the clause; this line is for the reader. -/
  text : String
  /-- Where the clause comes from. Never empty. -/
  sources : List Source
  /-- If the clause states less than its sources do: what is left out, and why.
  A clause that cites a source it does not yet fully follow says so here. -/
  leftOut : Option String := none
  deriving Repr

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

/-- A place where the admitted sources are silent, ambiguous or in conflict.
`Clause` is the type of clause identifiers of the rules the finding bears on. -/
structure Finding (Clause : Type) where
  id : String
  kind : FindingKind
  /-- The places in the sources that the finding is about. -/
  about : List Source
  summary : String
  /-- What this project does meanwhile. -/
  workingChoice : String
  /-- The clauses in which the working choice is made. -/
  clauses : List Clause
  /-- If no clause carries the working choice yet, why not. -/
  pending : Option String := none
  deriving Repr

end Codicil
