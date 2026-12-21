# The headings of the augments document

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

Every heading of the pinned copy of the augments document, with the sections of the standard that the text directly under it amends. It is transcribed once, in `Codicil/Augments.lean`, and every citation of the document is checked against it. The line is the line of the heading in the pinned copy; `SOURCES.md` gives its commit and SHA-256.

A heading amends a section when the text under it, down to the next heading, changes the section's text or says the section is wrong. Where a heading states a problem and a heading under it, “Proposed specification change”, gives the change, the sections are listed once, under the heading that gives the change. A section the document adds is listed under its new number. A section that is only referred to is not listed.

| Line | Feature area | Heading | Amends | Note |
|---|---|---|---|---|
| 1 | ECMA-335 CLI Specification Addendum | ECMA-335 CLI Specification Addendum |  | The title of the document. |
| 5 | Changes by feature area | Changes by feature area |  | A list of the feature areas. |
| 32 | Signatures | Signatures |  | Introduces the five numbered items that follow. |
| 58 | Signatures | 1. `(CLASS \| VALUETYPE)` cannot be followed by TypeSpec in practice |  | States the issue. The change is under the next heading. |
| 78 | Signatures | 1. `(CLASS \| VALUETYPE)` cannot be followed by TypeSpec in practice › Proposed specification change | §II.23.2.8<br>§II.23.2.12<br>§II.23.2.14 |  |
| 143 | Signatures | 1. `(CLASS \| VALUETYPE)` cannot be followed by TypeSpec in practice › Rationale of the proposal |  |  |
| 151 | Signatures | 2. `(CMOD_OPT \| CMOD_REQ) <TypeSpec>` is invalid |  | States the issue. The change is under the next heading. |
| 167 | Signatures | 2. `(CMOD_OPT \| CMOD_REQ) <TypeSpec>` is invalid › Proposed specification change | §II.23.2.7 |  |
| 182 | Signatures | 3. Custom modifiers can go in more places than specified |  | States the issue. The change is under the next heading. The text prints II.23.21.12 for II.23.2.12. |
| 192 | Signatures | 3. Custom modifiers can go in more places than specified › Proposed specification change | §II.23.2.4<br>§II.23.2.5<br>§II.23.2.6<br>§II.23.2.10<br>§II.23.2.11<br>§II.23.2.12<br>§II.23.2.14 |  |
| 272 | Signatures | 4. BYREF can come before custom modifiers |  | States the issue. |
| 287 | Signatures | 4. BYREF can come before custom modifiers › Proposed specification change |  | Says the change is already made under item 3. |
| 291 | Signatures | 5. TypeSpecs can encode more than specified | §II.23.2.14 | Proposes no change of text: it says the grammar of II.23.2.14 is narrower than what is used. The text prints II.23.21.12 for II.23.2.12. |
| 317 | Heap sizes | Heap sizes |  | Names Partition II and no section. |
| 321 | Heap sizes | Proposed specification change |  | Proposes a limit on heap sizes; names no section. |
| 325 | Heap sizes | Rationale of the proposal |  |  |
| 333 | Metadata merging | Metadata merging | §II.10.8 |  |
| 358 | Metadata logical format | Metadata logical format | §II.22 |  |
| 372 | DeclSecurity binary permission-set encoding | DeclSecurity binary permission-set encoding | §II.22.11 |  |
| 404 | Module Initializer | Module Initializer |  | Adds a definition. It refers to II.10.5.3 and II.10.8 and amends neither. |
| 410 | Module Initializer | Module Initialization Guarantees |  | Adds guarantees; names no section. |
| 420 | Default Interface Methods | Default Interface Methods |  | Introduction. The changes are under the next heading. |
| 434 | Default Interface Methods | Proposed specification change | §I.8.5.3.2<br>§I.8.9.5<br>§II.12<br>§II.12.1<br>§II.12.2<br>§III.2.1<br>§III.4.2<br>§III.4.18 |  |
| 474 | Static Interface Methods | Static Interface Methods |  | Introduction. The changes are under the headings that follow. |
| 481 | Static Interface Methods | I.8.4.4, Virtual Methods | §I.8.4.4 |  |
| 490 | Static Interface Methods | II.9.7, Validity of member signatures | §II.9.7 |  |
| 499 | Static Interface Methods | II.9.9, Inheritance and Overriding | §II.9.9 |  |
| 510 | Static Interface Methods | II.9.11, Constraints on Generic Parameters | §II.9.11 |  |
| 528 | Static Interface Methods | II.10.3 Introducing and overriding virtual methods | §II.10.3 |  |
| 537 | Static Interface Methods | II.10.3.2 The .override directive | §II.10.3.2 |  |
| 558 | Static Interface Methods | II.12 Semantics of Interfaces | §II.12 |  |
| 564 | Static Interface Methods | II.12.2 Implementing virtual methods on interfaces | §II.12.2 |  |
| 603 | Static Interface Methods | II.12.2.1, Interface implementation examples (page 159) | §II.12.2.1 |  |
| 771 | Static Interface Methods | II.15.2 Static, Instance and Virtual Methods (page 177) | §II.15.2 |  |
| 780 | Static Interface Methods | II.22.26, MethodDef: 0x06 | §II.22.26 |  |
| 791 | Static Interface Methods | II.22.27, MethodImpl: 0x19 | §II.22.27 |  |
| 802 | Static Interface Methods | III.2.1, constrained. - (prefix) invoke a member on a value of a variable type (page 316) | §III.2.1 |  |
| 846 | Static Interface Methods | III.3.19, call - call a method (page 342) | §III.3.19 |  |
| 863 | Covariant Return Types | Covariant Return Types |  | Introduction. The changes are under the headings that follow. |
| 892 | Covariant Return Types | I.8.7.1 Assignment compatibility for signature types | §I.8.7.1 |  |
| 901 | Covariant Return Types | II.10.3.2 The .override directive (page 147) | §II.10.3.2 |  |
| 905 | Covariant Return Types | II.10.3.4 Impact of overrides on derived classes | §II.10.3.4 |  |
| 948 | Covariant Return Types | II.22.27 | §II.22.27 |  |
| 951 | Function Pointer Type Identity | Function Pointer Type Identity |  | States the change. The text changed is under the next heading. |
| 955 | Function Pointer Type Identity | I.8.7 Assignment compatibility | §I.8.7 |  |
| 961 | Unsigned data conversion with overflow detection | Unsigned data conversion with overflow detection |  | States the issue. The change is under the next heading. |
| 979 | Unsigned data conversion with overflow detection | III.3.19, conv.ovf.to type.un (page 354) | §III.3.29 (printed as III.3.19), finding [F-015](by-finding.md#f-015) | The heading prints III.3.19, which is call. The instruction named, and page 354, are those of III.3.29. |
| 991 | Ref Fields | Ref Fields |  | Introduction. The changes are under the headings that follow. The list of feature areas calls this area "Ref fields support". |
| 1000 | Ref Fields | I.8.2.1.1 Managed pointers and related types | §I.8.2.1.1 |  |
| 1006 | Ref Fields | I.8.6.1.1 | §I.8.6.1.1 |  |
| 1011 | Ref Fields | I.8.6.1.2 | §I.8.6.1.2 |  |
| 1015 | Ref Fields | I.8.6.1.3 | §I.8.6.1.3 |  |
| 1019 | Ref Fields | I.8.7 | §I.8.7 | The text prints I8.6.1.2 for I.8.6.1.2. |
| 1022 | Ref Fields | I.8.9.2 | §I.8.9.2 |  |
| 1025 | Ref Fields | II.14.4.2 | §II.14.4.2 |  |
| 1030 | Ref Fields | II.23.2.10 | §II.23.2.10 |  |
| 1033 | Ref Fields | II.23.2.11 | §II.23.2.11 |  |
| 1036 | Ref Fields | II.23.2.12 | §II.23.2.12 |  |
| 1039 | Ref Fields | III.1.1.5.2 | §III.1.1.5.2 |  |
| 1046 | Ref Fields | III.1.7.7 Opt-in restrictions | §III.1.7.7 | A new section, added under III.1.7. |
| 1053 | Ref Fields | III.1.7.7 Opt-in restrictions › III.1.7.7.1 (Version 11 and above) Escaping `this` from value type instance methods | §III.1.7.7.1 | A new section. |
| 1062 | ByRefLike types in generics | &lt;a name="byreflike-generics">&lt;/a> ByRefLike types in generics |  | Introduction. The heading carries an anchor, transcribed as printed. The changes are under the headings that follow. |
| 1066 | ByRefLike types in generics | II.10.1.7 | §II.10.1.7 |  |
| 1069 | ByRefLike types in generics | II.23.1.7 | §II.23.1.7 |  |
| 1078 | ByRefLike types in generics | III.2.1 | §III.2.1 |  |
| 1087 | Rules for IL Rewriters | Rules for IL Rewriters |  | Refers to II.10.7 and amends no section. |
| 1096 | Checked user-defined operators | Checked user-defined operators | §I.10.3.1<br>§I.10.3.2<br>§I.10.3.3 |  |
| 1153 | Atomic reads and writes | Atomic reads and writes | §I.12.6.6 |  |
| 1159 | Backward branch constraints | Backward branch constraints | §III.1.7.5 (printed as II.1.7.5), finding [F-014](by-finding.md#f-014) | The text prints II.1.7.5. The section titled "Backward branch constraints" is III.1.7.5. |
| 1163 | Transient pointers | Transient pointers | §I.12.3.2.1<br>§III.3.39<br>§III.3.44 |  |
| 1169 | Creating arrays using newobj | Creating arrays using newobj | §III.4.21 |  |
| 1173 | API documentation | API documentation | §II.13.2 | Also says the API documentation of Partition IV is superseded. Partition IV is not among the partitions admitted here. |
| 1179 | Debug Interchange Format | Debug Interchange Format |  | Says the format of Partition V is superseded. Partition V is not among the partitions admitted here. |
| 1183 | Extended Layout | Extended Layout | §I.9.5<br>§II.10.1<br>§II.10.1.2<br>§II.10.7<br>§II.22.8<br>§II.22.37<br>§II.23.1.15 | The list of feature areas calls this area "Extended layout". |
| 1224 | Implict argument coercion rules | Implict argument coercion rules | §III.1.6 | The heading is transcribed as printed; the list of feature areas has "Implicit". The text gives no replacement wording: it says that III.1.6 does not match existing practice. |
| 1228 | Init-only static fields | Init-only static fields | §III.4.28<br>§III.4.30 |  |

76 headings.
