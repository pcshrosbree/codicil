import Codicil.Source

/-!
# The headings of the augments document

The augments document says how ECMA-335 is to be changed. This file transcribes,
once, every heading of the pinned copy of that document, with the sections of the
standard that the text under the heading amends. It contains no reading of what
the amendments mean.

The copy transcribed is the one whose commit and SHA-256 are given in
`SOURCES.md`. `line` is the line of the heading in that file, so that each entry
can be checked against it.

A heading *amends* a section when the text directly under that heading, down to
the next heading, changes the section's text or says that the section is wrong.
Where a heading states a problem and a heading under it, "Proposed specification
change", gives the change, the sections are listed once, under the heading that
gives the change, and the heading that states the problem lists none. A section
the document adds is listed under its own new number. A section that is only
referred to is not listed.
-/

namespace Codicil

/-- A section the text under a heading amends. -/
structure Amended where
  partition : Partition
  /-- The number of the section meant. -/
  sect : List Nat
  deriving DecidableEq, Repr

/-- A reference to a section that the document prints wrongly.

The test for how a misprint is recorded: read the printed reference as it stands,
taking its letters as the partition and its numbers in order. If that names the
partition and the numbers of the section meant, the misprint is one of
punctuation or spacing only; nothing has to be inferred, and a note records it.
Otherwise the printed reference names another section, or none, and which
section is meant has to be inferred from the text; that is recorded as a finding.
`misprints_recorded_by_the_test` checks that every entry follows the test. -/
structure Misprint where
  /-- The reference as printed. -/
  printed : String
  /-- The letters of the printed reference. -/
  printedPartition : String
  /-- The numbers of the printed reference, in order. -/
  printedNumbers : List Nat
  /-- The section meant. -/
  partition : Partition
  sect : List Nat
  /-- The number of the finding that records the misprint, when it names another
  section. -/
  finding : Option Nat := none
  deriving DecidableEq, Repr

/-- Does the printed reference, read as it stands, name the section meant? -/
def Misprint.namesTheSection (m : Misprint) : Bool :=
  m.printedPartition == m.partition.numeral && m.printedNumbers == m.sect

/-- One heading of the augments document. -/
structure Augment where
  /-- The line of the heading in the pinned copy. -/
  line : Nat
  /-- The feature area: the second-level heading the text comes under. -/
  area : String
  /-- The headings between the area and this heading, outermost first. -/
  under : List String := []
  /-- The heading, as printed. For the heading of an area it is the area. -/
  heading : String
  /-- The sections amended by the text directly under this heading. -/
  amends : List Amended
  /-- The references to sections that the heading, or the text directly under it,
  prints wrongly. -/
  misprints : List Misprint := []
  /-- What a reader checking the entry should know. -/
  note : String := ""
  deriving Repr

/-- The heading with the headings it is under, as a citation gives it. -/
def Augment.title (a : Augment) : String :=
  " › ".intercalate (a.under ++ [a.heading])

private def s (partition : Partition) (sect : List Nat) : Amended := { partition, sect }

private def psc : String := "Proposed specification change"

private def sig1 : String := "1. `(CLASS | VALUETYPE)` cannot be followed by TypeSpec in practice"
private def sig2 : String := "2. `(CMOD_OPT | CMOD_REQ) <TypeSpec>` is invalid"
private def sig3 : String := "3. Custom modifiers can go in more places than specified"
private def sig4 : String := "4. BYREF can come before custom modifiers"
private def sig5 : String := "5. TypeSpecs can encode more than specified"

/-- Items 3 and 5 under "Signatures" both print II.23.21.12 for the grammar of
Type, which is §II.23.2.12. -/
private def typeGrammar : Misprint :=
  { printed := "II.23.21.12", printedPartition := "II", printedNumbers := [23, 21, 12]
    partition := .II, sect := [23, 2, 12], finding := some 16 }

/-- Every heading of the augments document, in the order of the document. -/
def augments : List Augment :=
  [ { line := 1, area := "ECMA-335 CLI Specification Addendum"
      heading := "ECMA-335 CLI Specification Addendum", amends := []
      note := "The title of the document." }
  , { line := 5, area := "Changes by feature area", heading := "Changes by feature area"
      amends := [], note := "A list of the feature areas." }
  -- Signatures
  , { line := 32, area := "Signatures", heading := "Signatures", amends := []
      note := "Introduces the five numbered items that follow." }
  , { line := 58, area := "Signatures", heading := sig1, amends := []
      note := "States the issue. The change is under the next heading." }
  , { line := 78, area := "Signatures", under := [sig1], heading := psc
      amends := [s .II [23, 2, 8], s .II [23, 2, 12], s .II [23, 2, 14]] }
  , { line := 143, area := "Signatures", under := [sig1], heading := "Rationale of the proposal"
      amends := [] }
  , { line := 151, area := "Signatures", heading := sig2, amends := []
      note := "States the issue. The change is under the next heading." }
  , { line := 167, area := "Signatures", under := [sig2], heading := psc
      amends := [s .II [23, 2, 7]] }
  , { line := 182, area := "Signatures", heading := sig3, amends := []
      misprints := [typeGrammar]
      note := "States the issue. The change is under the next heading. The text prints \
        II.23.21.12 for II.23.2.12." }
  , { line := 192, area := "Signatures", under := [sig3], heading := psc
      amends :=
        [ s .II [23, 2, 4], s .II [23, 2, 5], s .II [23, 2, 6], s .II [23, 2, 10]
        , s .II [23, 2, 11], s .II [23, 2, 12], s .II [23, 2, 14] ] }
  , { line := 272, area := "Signatures", heading := sig4, amends := []
      note := "States the issue." }
  , { line := 287, area := "Signatures", under := [sig4], heading := psc, amends := []
      note := "Says the change is already made under item 3." }
  , { line := 291, area := "Signatures"
      heading := sig5
      amends := [s .II [23, 2, 14]]
      misprints := [typeGrammar]
      note := "Proposes no change of text: it says the grammar of II.23.2.14 is narrower \
        than what is used. The text prints II.23.21.12 for II.23.2.12." }
  -- Heap sizes
  , { line := 317, area := "Heap sizes", heading := "Heap sizes", amends := []
      note := "Names Partition II and no section." }
  , { line := 321, area := "Heap sizes", heading := psc, amends := []
      note := "Proposes a limit on heap sizes; names no section." }
  , { line := 325, area := "Heap sizes", heading := "Rationale of the proposal", amends := [] }
  -- Metadata
  , { line := 333, area := "Metadata merging", heading := "Metadata merging"
      amends := [s .II [10, 8]] }
  , { line := 358, area := "Metadata logical format", heading := "Metadata logical format"
      amends := [s .II [22]] }
  , { line := 372, area := "DeclSecurity binary permission-set encoding"
      heading := "DeclSecurity binary permission-set encoding"
      amends := [s .II [22, 11]] }
  -- Module Initializer
  , { line := 404, area := "Module Initializer", heading := "Module Initializer", amends := []
      note := "Adds a definition. It refers to II.10.5.3 and II.10.8 and amends neither." }
  , { line := 410, area := "Module Initializer", heading := "Module Initialization Guarantees"
      amends := [], note := "Adds guarantees; names no section." }
  -- Default Interface Methods
  , { line := 420, area := "Default Interface Methods", heading := "Default Interface Methods"
      amends := [], note := "Introduction. The changes are under the next heading." }
  , { line := 434, area := "Default Interface Methods", heading := psc
      amends :=
        [ s .I [8, 5, 3, 2], s .I [8, 9, 5], s .II [12], s .II [12, 1], s .II [12, 2]
        , s .III [2, 1], s .III [4, 2], s .III [4, 18] ] }
  -- Static Interface Methods
  , { line := 474, area := "Static Interface Methods", heading := "Static Interface Methods"
      amends := [], note := "Introduction. The changes are under the headings that follow." }
  , { line := 481, area := "Static Interface Methods", heading := "I.8.4.4, Virtual Methods"
      amends := [s .I [8, 4, 4]] }
  , { line := 490, area := "Static Interface Methods"
      heading := "II.9.7, Validity of member signatures", amends := [s .II [9, 7]] }
  , { line := 499, area := "Static Interface Methods"
      heading := "II.9.9, Inheritance and Overriding", amends := [s .II [9, 9]] }
  , { line := 510, area := "Static Interface Methods"
      heading := "II.9.11, Constraints on Generic Parameters", amends := [s .II [9, 11]] }
  , { line := 528, area := "Static Interface Methods"
      heading := "II.10.3 Introducing and overriding virtual methods"
      amends := [s .II [10, 3]] }
  , { line := 537, area := "Static Interface Methods"
      heading := "II.10.3.2 The .override directive", amends := [s .II [10, 3, 2]] }
  , { line := 558, area := "Static Interface Methods"
      heading := "II.12 Semantics of Interfaces", amends := [s .II [12]] }
  , { line := 564, area := "Static Interface Methods"
      heading := "II.12.2 Implementing virtual methods on interfaces"
      amends := [s .II [12, 2]] }
  , { line := 603, area := "Static Interface Methods"
      heading := "II.12.2.1, Interface implementation examples (page 159)"
      amends := [s .II [12, 2, 1]] }
  , { line := 771, area := "Static Interface Methods"
      heading := "II.15.2 Static, Instance and Virtual Methods (page 177)"
      amends := [s .II [15, 2]] }
  , { line := 780, area := "Static Interface Methods"
      heading := "II.22.26, MethodDef: 0x06", amends := [s .II [22, 26]] }
  , { line := 791, area := "Static Interface Methods"
      heading := "II.22.27, MethodImpl: 0x19", amends := [s .II [22, 27]] }
  , { line := 802, area := "Static Interface Methods"
      heading := "III.2.1, constrained. - (prefix) invoke a member on a value of a variable \
        type (page 316)"
      amends := [s .III [2, 1]] }
  , { line := 846, area := "Static Interface Methods"
      heading := "III.3.19, call - call a method (page 342)", amends := [s .III [3, 19]] }
  -- Covariant Return Types
  , { line := 863, area := "Covariant Return Types", heading := "Covariant Return Types"
      amends := [], note := "Introduction. The changes are under the headings that follow." }
  , { line := 892, area := "Covariant Return Types"
      heading := "I.8.7.1 Assignment compatibility for signature types"
      amends := [s .I [8, 7, 1]] }
  , { line := 901, area := "Covariant Return Types"
      heading := "II.10.3.2 The .override directive (page 147)", amends := [s .II [10, 3, 2]] }
  , { line := 905, area := "Covariant Return Types"
      heading := "II.10.3.4 Impact of overrides on derived classes"
      amends := [s .II [10, 3, 4]] }
  , { line := 948, area := "Covariant Return Types", heading := "II.22.27"
      amends := [s .II [22, 27]] }
  -- Function Pointer Type Identity
  , { line := 951, area := "Function Pointer Type Identity"
      heading := "Function Pointer Type Identity", amends := []
      note := "States the change. The text changed is under the next heading." }
  , { line := 955, area := "Function Pointer Type Identity"
      heading := "I.8.7 Assignment compatibility", amends := [s .I [8, 7]] }
  -- Unsigned data conversion with overflow detection
  , { line := 961, area := "Unsigned data conversion with overflow detection"
      heading := "Unsigned data conversion with overflow detection", amends := []
      note := "States the issue. The change is under the next heading." }
  , { line := 979, area := "Unsigned data conversion with overflow detection"
      heading := "III.3.19, conv.ovf.to type.un (page 354)"
      amends := [s .III [3, 29]]
      misprints :=
        [ { printed := "III.3.19", printedPartition := "III", printedNumbers := [3, 19]
            partition := .III, sect := [3, 29], finding := some 15 } ]
      note := "The heading prints III.3.19, which is call. The instruction named, and page \
        354, are those of III.3.29." }
  -- Ref Fields
  , { line := 991, area := "Ref Fields", heading := "Ref Fields", amends := []
      note := "Introduction. The changes are under the headings that follow. The list of \
        feature areas calls this area \"Ref fields support\"." }
  , { line := 1000, area := "Ref Fields"
      heading := "I.8.2.1.1 Managed pointers and related types", amends := [s .I [8, 2, 1, 1]] }
  , { line := 1006, area := "Ref Fields", heading := "I.8.6.1.1", amends := [s .I [8, 6, 1, 1]] }
  , { line := 1011, area := "Ref Fields", heading := "I.8.6.1.2", amends := [s .I [8, 6, 1, 2]] }
  , { line := 1015, area := "Ref Fields", heading := "I.8.6.1.3", amends := [s .I [8, 6, 1, 3]] }
  , { line := 1019, area := "Ref Fields", heading := "I.8.7", amends := [s .I [8, 7]]
      misprints :=
        [ { printed := "I8.6.1.2", printedPartition := "I", printedNumbers := [8, 6, 1, 2]
            partition := .I, sect := [8, 6, 1, 2] } ]
      note := "The text prints I8.6.1.2 for I.8.6.1.2." }
  , { line := 1022, area := "Ref Fields", heading := "I.8.9.2", amends := [s .I [8, 9, 2]] }
  , { line := 1025, area := "Ref Fields", heading := "II.14.4.2", amends := [s .II [14, 4, 2]] }
  , { line := 1030, area := "Ref Fields", heading := "II.23.2.10", amends := [s .II [23, 2, 10]] }
  , { line := 1033, area := "Ref Fields", heading := "II.23.2.11", amends := [s .II [23, 2, 11]] }
  , { line := 1036, area := "Ref Fields", heading := "II.23.2.12", amends := [s .II [23, 2, 12]] }
  , { line := 1039, area := "Ref Fields", heading := "III.1.1.5.2"
      amends := [s .III [1, 1, 5, 2]] }
  , { line := 1046, area := "Ref Fields", heading := "III.1.7.7 Opt-in restrictions"
      amends := [s .III [1, 7, 7]]
      note := "A new section, added under III.1.7." }
  , { line := 1053, area := "Ref Fields", under := ["III.1.7.7 Opt-in restrictions"]
      heading := "III.1.7.7.1 (Version 11 and above) Escaping `this` from value type instance \
        methods"
      amends := [s .III [1, 7, 7, 1]]
      note := "A new section." }
  -- ByRefLike types in generics
  , { line := 1062, area := "ByRefLike types in generics"
      heading := "<a name=\"byreflike-generics\"></a> ByRefLike types in generics"
      amends := [], note := "Introduction. The heading carries an anchor, transcribed as \
        printed. The changes are under the headings that follow." }
  , { line := 1066, area := "ByRefLike types in generics", heading := "II.10.1.7"
      amends := [s .II [10, 1, 7]] }
  , { line := 1069, area := "ByRefLike types in generics", heading := "II.23.1.7"
      amends := [s .II [23, 1, 7]] }
  , { line := 1078, area := "ByRefLike types in generics", heading := "III.2.1"
      amends := [s .III [2, 1]] }
  -- The remaining areas have no headings beneath them.
  , { line := 1087, area := "Rules for IL Rewriters", heading := "Rules for IL Rewriters"
      amends := [], note := "Refers to II.10.7 and amends no section." }
  , { line := 1096, area := "Checked user-defined operators"
      heading := "Checked user-defined operators"
      amends := [s .I [10, 3, 1], s .I [10, 3, 2], s .I [10, 3, 3]] }
  , { line := 1153, area := "Atomic reads and writes", heading := "Atomic reads and writes"
      amends := [s .I [12, 6, 6]] }
  , { line := 1159, area := "Backward branch constraints"
      heading := "Backward branch constraints"
      amends := [s .III [1, 7, 5]]
      misprints :=
        [ { printed := "II.1.7.5", printedPartition := "II", printedNumbers := [1, 7, 5]
            partition := .III, sect := [1, 7, 5], finding := some 14 } ]
      note := "The text prints II.1.7.5. The section titled \"Backward branch constraints\" \
        is III.1.7.5." }
  , { line := 1163, area := "Transient pointers", heading := "Transient pointers"
      amends := [s .I [12, 3, 2, 1], s .III [3, 39], s .III [3, 44]] }
  , { line := 1169, area := "Creating arrays using newobj"
      heading := "Creating arrays using newobj", amends := [s .III [4, 21]] }
  , { line := 1173, area := "API documentation", heading := "API documentation"
      amends := [s .II [13, 2]]
      note := "Also says the API documentation of Partition IV is superseded. Partition IV \
        is not among the partitions admitted here." }
  , { line := 1179, area := "Debug Interchange Format", heading := "Debug Interchange Format"
      amends := [], note := "Says the format of Partition V is superseded. Partition V is \
        not among the partitions admitted here." }
  , { line := 1183, area := "Extended Layout", heading := "Extended Layout"
      amends :=
        [ s .I [9, 5], s .II [10, 1], s .II [10, 1, 2], s .II [10, 7], s .II [22, 8]
        , s .II [22, 37], s .II [23, 1, 15] ]
      note := "The list of feature areas calls this area \"Extended layout\"." }
  , { line := 1224, area := "Implict argument coercion rules"
      heading := "Implict argument coercion rules", amends := [s .III [1, 6]]
      note := "The heading is transcribed as printed; the list of feature areas has \
        \"Implicit\". The text gives no replacement wording: it says that III.1.6 does not \
        match existing practice." }
  , { line := 1228, area := "Init-only static fields", heading := "Init-only static fields"
      amends := [s .III [4, 28], s .III [4, 30]] }
  ]

/-- Whether an amendment touches a section: it amends that section, a section
within it, or a section that contains it. -/
def Amended.touches (x : Amended) (partition : Partition) (sect : List Nat) : Bool :=
  x.partition == partition && (x.sect.isPrefixOf sect || sect.isPrefixOf x.sect)

/-- The headings whose text touches a given section. -/
def augmentsOf (partition : Partition) (sect : List Nat) : List Augment :=
  augments.filter fun a => a.amends.any fun x => x.touches partition sect

/-- Whether a place, if it is in the augments document, names a heading that is in
the table, under its area, for a section that heading amends. -/
def Place.augmentKnown : Place → Bool
  | .augment area heading partition sect =>
    augments.any fun a =>
      a.area == area && a.title == heading
        && a.amends.any fun x => x.partition == partition && x.sect == sect
  | .augmentHeading area heading => augments.any fun a => a.area == area && a.title == heading
  | .standard _ _ _ => true

/-- The table has 76 entries. That each entry is a heading of the document, and
that the sections listed for it are the ones the text under it amends, is checked
by reading the table beside the document, not by Lean. -/
theorem augments_count : augments.length = 76 := by decide

/-- The entries are in the order of the document. -/
theorem augments_in_order : (augments.map (·.line)).Pairwise (· < ·) := by decide

/-! ## Misprints

Three references in the document name another section than the one meant. Each
is a finding. No clause cites them yet; each finding says why. -/

namespace Augments

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

inductive FindingId where
  | branchSection | convSection | typeGrammar
  deriving DecidableEq, Repr

def FindingId.info : FindingId → Finding
  | .branchSection =>
    { number := 14
      kind := .conflict
      about :=
        [ .augment "Backward branch constraints" "Backward branch constraints" .III [1, 7, 5]
        , std .III [1, 7, 5] "whole section" ]
      summary := "The augments document says that “Section \"II.1.7.5 Backward branch \
        constraints\" is deleted”. The section with that title is §III.1.7.5, not a section \
        of Partition II."
      workingChoice := "Read as §III.1.7.5: that section is deleted."
      alternatives :=
        [ { reading := "Read as printed: the text deletes a section of Partition II that does \
              not exist, and §III.1.7.5 stands."
            effect := .rejectsMore } ]
      pending := some "§III.1.7.5 bears on the verification of a method as a whole. The rule \
        for that is not yet written, and none of the rules written so far cites the \
        section." }
  | .convSection =>
    { number := 15
      kind := .conflict
      about :=
        [ .augment "Unsigned data conversion with overflow detection"
            "III.3.19, conv.ovf.to type.un (page 354)" .III [3, 29]
        , std .III [3, 29] "whole section"
        , std .III [3, 19] "whole section" ]
      summary := "A heading of the augments document reads \"III.3.19, conv.ovf.to type.un \
        (page 354)\". §III.3.19 is call. Both the instruction the heading names and the page \
        it gives are those of §III.3.29, `conv.ovf.<to type>.un`."
      workingChoice := "Read as §III.3.29. The text under the heading does not amend call."
      alternatives :=
        [ { reading := "Read as printed: the text under the heading amends §III.3.19, call. \
              What that would change in the rule for call has not been worked out: the text \
              is about converting a value, and call converts none. The effect recorded is \
              the nearest of the three, and is not established."
            effect := .verdictOnly } ]
      pending := some "No rule for `conv.ovf.<to type>.un` is written yet." }
  | .typeGrammar =>
    { number := 16
      kind := .conflict
      about :=
        [ .augmentHeading "Signatures" sig3
        , .augmentHeading "Signatures" sig5
        , std .II [23, 2, 12] "whole section" ]
      summary := "Under \"Signatures\", items 3 and 5 of the augments document refer to \
        \"II.23.21.12\" for the grammar of Type. The grammar of Type is §II.23.2.12."
      workingChoice := "Read as §II.23.2.12."
      alternatives :=
        [ { reading := "Read as printed: the reference names no section of the standard, and \
              the two items say nothing about §II.23.2.12. No rule reads the signature \
              grammars, so no verdict of a rule written so far would change. The effect \
              recorded is the nearest of the three, and is not established."
            effect := .verdictOnly } ]
      pending := some "The signature grammars define metadata, which the checker takes as \
        given. No rule cites them." }

instance : Findings FindingId where
  info := FindingId.info
  all := [.branchSection, .convSection, .typeGrammar]

end Augments

/-- Every misprint in the table, with the line of its heading. -/
def misprints : List (Nat × Misprint) :=
  augments.flatMap fun a => a.misprints.map fun m => (a.line, m)

/-- **Misprints are recorded by one test.** A misprint has a finding exactly when
its printed reference, read as it stands, does not name the section meant. -/
theorem misprints_recorded_by_the_test :
    (misprints.all fun lm => lm.2.finding.isSome == !lm.2.namesTheSection) = true := by
  decide

/-- Every finding a misprint names is a finding about the augments document, and
every such finding is named by a misprint. -/
theorem misprint_findings_exist :
    let named := misprints.filterMap fun lm => lm.2.finding
    let stated := (Findings.all (F := Augments.FindingId)).map fun f => (Findings.info f).number
    (named.all stated.contains && stated.all named.contains) = true := by
  decide

/-- Every place a finding about the augments document cites is in the table. -/
theorem misprint_findings_cite_the_table :
    ((Findings.all (F := Augments.FindingId)).all fun f =>
      (Findings.info f).about.all Place.augmentKnown) = true := by
  decide

end Codicil
