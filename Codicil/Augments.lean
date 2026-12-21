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
  /-- The section number as the document prints it, where that is not the section
  meant. -/
  printedAs : Option String := none
  /-- The finding that records the misprint, where there is one. -/
  finding : Option String := none
  deriving DecidableEq, Repr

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
      heading := "5. TypeSpecs can encode more than specified"
      amends := [s .II [23, 2, 14]]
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
      amends :=
        [ { partition := .III, sect := [3, 29], printedAs := some "III.3.19"
            finding := some "F-015" } ]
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
      amends :=
        [ { partition := .III, sect := [1, 7, 5], printedAs := some "II.1.7.5"
            finding := some "F-014" } ]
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

/-- Whether a source, if it cites the augments document, cites a heading that is in
the table, under its area, for a section that heading amends. -/
def Source.augmentKnown : Source → Bool
  | .augment area heading partition sect =>
    augments.any fun a =>
      a.area == area && a.title == heading
        && a.amends.any fun x => x.partition == partition && x.sect == sect
  | _ => true

/-- The table has one entry for each of the document's 76 headings. -/
theorem augments_count : augments.length = 76 := by decide

/-- The entries are in the order of the document. -/
theorem augments_in_order : (augments.map (·.line)).Pairwise (· < ·) := by decide

end Codicil
