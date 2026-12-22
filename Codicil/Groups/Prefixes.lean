import Codicil.Family

/-!
# The list of prefixes on an instruction

An instruction and its prefixes are one instruction (§III.1.7.1). What the
standard asks of the list of prefixes is stated here once, as clauses with
sources, for every prefix: that each prefix stands on an instruction it may
precede, that no prefix is repeated, and that two different prefixes stand
together only where the standard says they may. The rule for any prefixed
instruction begins with these lines.

On the order of prefixes the standard says one thing: "The unaligned. and
volatile. prefixes can be combined in either order" (§III.2.6). No line here
reads the order in which prefixes stand. Each reads only how often a prefix
appears, and the line for two different prefixes asks whether the standard says
that the two can be combined. Of the prefixes written so far it says so of no
two, so no question of order arises yet. Finding F-026 records what the standard
leaves unsaid about other pairs and their order.

Two prefixes are written so far: `volatile.` and `constrained.`.

Written by one reader before the two authors' drafts, and not shown to them.
-/

namespace Codicil.Prefixes

open Codicil

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-- The prefixes written so far. -/
inductive Kind where
  | volatile | constrained
  deriving DecidableEq, Repr

def Kind.name : Kind → String
  | .volatile => "volatile."
  | .constrained => "constrained."

/-! ## Findings -/

inductive FindingId where
  | shallOrShould | repeated | together | diagram
  deriving DecidableEq, Repr

def FindingId.info : FindingId → Finding
  | .shallOrShould =>
    { number := 2
      kind := .conflict
      about :=
        [ std .III [2, 6] "Description, paragraph 2"
        , std .III [2, 6] "Correctness and Verifiability"
        , std .III [2, 5] "Correctness and Verifiability"
        , std .III [2] "paragraph 1" ]
      summary := "For volatile., the Description says the prefix \"shall immediately precede\" \
        one of the listed instructions, while the Correctness and Verifiability paragraph \
        says it \"should be followed immediately by one of the instructions listed above\". \
        The same paragraph for unaligned. says \"shall\"."
      workingChoice := "Read \"should\" as \"shall\": volatile. before an instruction that is \
        not in the list is invalid, as §III.2, paragraph 1, says of every prefix."
      alternatives :=
        [ { reading := "\"Should\" is a recommendation: volatile. before an instruction that \
              is not in the list is not rejected on this ground. Against this reading, the \
              Description's \"shall immediately precede\" and §III.2, paragraph 1, still \
              stand: the reading has to give the Correctness and Verifiability paragraph \
              priority over both."
            effect := .acceptsMore } ] }
  | .repeated =>
    { number := 3
      kind := .ambiguous
      about :=
        [ std .III [2] "paragraph 1"
        , std .III [2, 6] "Description, paragraph 2"
        , std .III [1, 7, 1] "paragraph 4" ]
      summary := "The standard never says whether the same prefix may appear twice on one \
        instruction (volatile. volatile. ldind.i4). Two places lean towards forbidding it: \
        §III.2 says a prefix must be immediately followed \"by one of the instructions it is \
        permitted to precede\", and §III.2.6 names only unaligned. as a prefix that volatile. \
        may be combined with. One place leaves room for it: §III.1.7.1 treats an instruction \
        and its prefixes as one instruction."
      workingChoice := "A repeated prefix is invalid."
      convention := some .C2
      alternatives :=
        [ { reading := "A repeated prefix is accepted: the instruction with its prefixes is \
              still one instruction, and repeating volatile. changes nothing. This reading \
              does not say what two constrained. prefixes with different type tokens would \
              mean; that part of it is left open."
            effect := .acceptsMore } ] }
  | .together =>
    { number := 26
      kind := .silent
      about :=
        [ std .III [2, 6] "Description, paragraph 2, sentence 1"
        , std .III [2] "paragraph 1" ]
      summary := "The standard says of one pair of prefixes that they may stand together: \
        \"The unaligned. and volatile. prefixes can be combined in either order.\" It does \
        not say whether any other two prefixes may stand on one instruction, or in which \
        order."
      workingChoice := "Two different prefixes on one instruction are invalid unless the \
        standard says that they can be combined."
      convention := some .C2
      alternatives :=
        [ { reading := "Two different prefixes may stand together, in any order, wherever \
              each alone is permitted on the instruction. No instruction with a rule so far \
              may carry two different prefixes even so: volatile. is permitted on ldind, \
              stind, ldobj, stfld and ldsfld, and constrained. only on callvirt. The rule \
              for an instruction with its prefixes covers callvirt of these, and not yet the \
              others. The effect is for instructions yet to be written."
            effect := .acceptsMore } ] }
  | .diagram =>
    { number := 12
      kind := .conflict
      about :=
        [ std .III [2, 6] "Stack Transition"
        , std .III [2, 6] "Description, paragraph 2, last sentence" ]
      summary := "The stack transition of volatile. shows an addr on the stack before and \
        after. The Description also allows the prefix on ldsfld and stsfld, which take no \
        address from the stack."
      workingChoice := "The diagram is read as saying that the prefix itself leaves the stack \
        unchanged, whatever the instruction that follows takes from it."
      alternatives :=
        [ { reading := "The diagram is a condition: the instruction that follows must take \
              an address from the stack. volatile. on ldsfld or stsfld then fails that \
              condition."
            effect := .rejectsMore } ]
      pending := some "While volatile. may precede only the instructions the standard lists \
        (the working choice of finding F-002), this finding bears on ldsfld and stsfld \
        only. ldsfld has a rule, but the rule for an instruction with its prefixes does not \
        cover it yet, and stsfld has none. No reading of it changes what is \
        accepted for an instruction that takes an address." }

instance : Findings FindingId where
  info := FindingId.info
  all := [.shallOrShould, .repeated, .together, .diagram]

/-! ## Clauses -/

inductive Clause where
  /-- The prefix stands on an instruction it may precede. -/
  | permitted (k : Kind)
  /-- The prefix appears only once. -/
  | once (k : Kind)
  /-- Two different prefixes stand together only where the standard says so. -/
  | together
  /-- A prefix that leaves the instruction's stack transition as it is. -/
  | transparent
  deriving DecidableEq, Repr

private def everyPrefix : Place :=
  std .III [2] "paragraph 1 (\"It is not valid CIL to have a prefix without immediately \
    following it by one of the instructions it is permitted to precede.\")"

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo FindingId
  | .permitted .volatile =>
    { kind := requires invalid
      text := "the instruction is one that volatile. may precede"
      sources :=
        [ .text (std .III [2, 6] "Description, paragraph 2")
        , .text (std .III [2, 6] "Correctness and Verifiability")
        , .text everyPrefix
        , .finding .shallOrShould ] }
  | .permitted .constrained =>
    { kind := requires invalid
      text := "the instruction is a callvirt"
      sources :=
        [ .text (std .III [2, 1] "Correctness, sentence 1")
        , .text (std .III [2, 1] "Description, sentence 1")
        , .text everyPrefix
        , .text (.augment "Static Interface Methods"
            "III.2.1, constrained. - (prefix) invoke a member on a value of a variable type \
              (page 316)" .III [2, 1]) ]
      leftOut := some "This clause accepts only callvirt. Under the heading cited, the \
        augments document replaces both sentences of §III.2.1 cited here, and also permits \
        the prefix on call and ldftn. Those two forms apply to a virtual static method of an \
        interface. They need the rules for call and ldftn as the augments document amends \
        them, and those rules are not written yet. Until they are, constrained. call is \
        rejected here as invalid, and that is not what the sources say; constrained. ldftn \
        cannot be written, since ldftn is not among the instructions written so far." }
  | .once k =>
    { kind := requires invalid
      text := "the " ++ k.name ++ " prefix appears only once on the instruction"
      sources := [ .text everyPrefix, .finding .repeated ] }
  | .together =>
    { kind := requires invalid
      text := "if the instruction has two different prefixes, they are ones the standard \
               says can be combined, in an order it allows"
      sources :=
        [ .text (std .III [2, 6] "Description, paragraph 2, sentence 1")
        , .finding .together ] }
  | .transparent =>
    { kind := defines
      text := "the prefixed instruction has the stack transition of the instruction without \
               the prefix"
      sources :=
        [ .text (std .III [2, 6] "Stack Transition")
        , .text (std .III [1, 7, 1] "paragraph 4 (a prefixed instruction is one instruction)") ] }

instance : Clauses Clause FindingId where
  info := Clause.info
  all :=
    [ .permitted .volatile, .once .volatile, .permitted .constrained, .once .constrained
    , .together, .transparent ]

/-! ## The lines that state these clauses -/

section
variable {D σ : Type}

/-- The shape of `kindLines`. -/
def kindShape (emb : Clause → D) (k : Kind) (rest : Shape D) : Shape D :=
  .test (emb (.permitted k)) <|
  .test (emb (.once k)) <|
  rest

/-- The two lines for one prefix that is on the instruction: it stands on an
instruction it may precede, and it appears only once. `permitted` says whether
the instruction is one the prefix may precede, and `count` how many times the
prefix appears. -/
def kindLines (emb : Clause → D) (k : Kind) (permitted : Bool) (count : Nat) {rest : Shape D}
    (next : Rule D σ rest) : Rule D σ (kindShape emb k rest) :=
  .test (emb (.permitted k)) (permitted = true) <|
  .test (emb (.once k)) (count ≤ 1) <|
  next

/-- The line for an instruction with two different prefixes. `combinable` says
whether the standard says the two can be combined in the order they stand in. -/
def togetherLine (emb : Clause → D) (combinable : Bool) {rest : Shape D}
    (next : Rule D σ rest) : Rule D σ (.test (emb .together) rest) :=
  .test (emb .together) (combinable = true) next

/-- The line for a prefix that leaves the stack transition as it is. -/
def transparentLine (emb : Clause → D) {rest : Shape D} (next : Rule D σ rest) :
    Rule D σ (.note (emb .transparent) rest) :=
  .note (emb .transparent) next

end

/-! ## Checks on the form -/

theorem findingsHaveReadings : Codicil.findingsHaveReadings FindingId = true := by decide

/-- Every clause of the group has a source. -/
theorem sourced :
    ((Clauses.all (C := Clause)).all fun c => !(Clauses.info c).sources.isEmpty) = true := by
  decide

end Codicil.Prefixes
