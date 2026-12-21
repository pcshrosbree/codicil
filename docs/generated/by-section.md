# Index by section of the standard

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

This index lists each section of ECMA-335 that a clause or a finding cites. Under each section it lists the clauses that cite it, with the place cited, and the findings about it. A clause is one named condition or step of a rule. A finding is an open question where the sources are silent, ambiguous or in conflict; see [the index by finding](by-finding.md).

Where headings of the augments document, the .NET runtime's addendum to ECMA-335, amend the section, a section within it or a section containing it, the entry also lists them, each with its line in [the table of headings](augments.md). A family is the set of forms of an instruction or prefix that one rule covers. An indented note under a heading says why a family whose clauses cite the section does not cite that heading.

## §I.4.2

- Finding [F-018](by-finding.md#f-018): the sentence "Unless text is identified as being informative, it is normative."

## §I.12.1

- [`add_tracked`](rules/add.md): the sentence beginning "User-defined value types can appear"
- Finding [F-007](by-finding.md#f-007): the sentence beginning "User-defined value types can appear"

## §I.12.3.2.1

- Finding [F-001](by-finding.md#f-001): the item beginning "When a method is called"
- **Augments document**, Transient pointers, “Transient pointers” ([line 1163](augments.md)), which amends §I.12.3.2.1.

## §I.12.4.1.3

- Finding [F-019](by-finding.md#f-019): paragraph 1, sentence 3

## §I.12.4.1.4

- Finding [F-001](by-finding.md#f-001): item 1

## §I.12.4.2.8.1

- [`leave_result`](rules/leave.md): the note beginning "Most instructions can allow control to fall through"

## §I.12.4.2.8.2

- Finding [F-020](by-finding.md#f-020): the sentence in parentheses beginning "Obviously"

## §I.12.4.2.8.2.8

- [`leave_src_handler`](rules/leave.md): source, rule 1
- [`leave_src_protected`](rules/leave.md): source, rule 2
- [`leave_src_catch`](rules/leave.md): source, rule 3
- [`leave_tgt_handler`](rules/leave.md): target, rule 1
- [`leave_tgt_protected`](rules/leave.md): target, rule 2
- Finding [F-005](by-finding.md#f-005): source, rules 2 and 3
- Finding [F-010](by-finding.md#f-010): source, rule 1, and the note after it
- Finding [F-020](by-finding.md#f-020): source, rule 1

## §II.3

- [`call_not_abstract`](rules/call.md): the sentence beginning "Note that even if a program follows the syntax"
- Finding [F-017](by-finding.md#f-017): the sentence beginning "Note that even if a program follows the syntax"

## §II.13.3

- Finding [F-018](by-finding.md#f-018): paragraph 1, last sentence
- Finding [F-018](by-finding.md#f-018): Table II.2, the row for callvirt

## §II.15.2

- [`call_not_abstract`](rules/call.md): the sentence beginning "Abstract virtual methods"
- Finding [F-017](by-finding.md#f-017): the sentence beginning "Abstract virtual methods"
- **Augments document**, Static Interface Methods, “II.15.2 Static, Instance and Virtual Methods (page 177)” ([line 771](augments.md)), which amends §II.15.2.
  - Not cited by [call](rules/call.md): The text under this heading replaces the first paragraph of §II.15.2, on static methods, to cover static virtual methods. The call rule cites a later sentence of §II.15.2, on abstract virtual methods, which the text leaves as it is. The call rule written so far treats no static virtual method; finding F-017 says so.

## §II.23.2.12

- Finding [F-016](by-finding.md#f-016): whole section
- **Augments document**, Signatures, “1. `(CLASS | VALUETYPE)` cannot be followed by TypeSpec in practice › Proposed specification change” ([line 78](augments.md)), which amends §II.23.2.12.
- **Augments document**, Signatures, “3. Custom modifiers can go in more places than specified › Proposed specification change” ([line 192](augments.md)), which amends §II.23.2.12.
- **Augments document**, Ref Fields, “II.23.2.12” ([line 1036](augments.md)), which amends §II.23.2.12.

## §III.1.5

- [`add_tracked`](rules/add.md): paragraph 1
- [`add_valid`](rules/add.md): Table III.2: Binary Numeric Operations
- [`add_verifiable`](rules/add.md): Table III.2: Binary Numeric Operations
- [`add_result`](rules/add.md): Table III.2: Binary Numeric Operations
- Finding [F-007](by-finding.md#f-007): paragraph 1 and Table III.2

## §III.1.6

- [`call_args`](rules/call.md): paragraph 2
- [`callvirt_args`](rules/callvirt.md): paragraph 2
- Finding [F-001](by-finding.md#f-001): Table III.9 (informative)
- **Augments document**, Implict argument coercion rules, “Implict argument coercion rules” ([line 1224](augments.md)), which amends §III.1.6. Cited by finding [F-001](by-finding.md#f-001).
  - Not cited by [call](rules/call.md): The text under this heading says that implicit argument coercion as defined in §III.1.6 does not match existing practice. It gives one example and no replacement wording, so there is nothing to apply. The doubt it casts on §III.1.6 is recorded in finding F-001.
  - Not cited by [callvirt](rules/callvirt.md): As for call: the text gives one example and no replacement wording, so there is nothing to apply. The doubt it casts on §III.1.6 is recorded in finding F-001.

## §III.1.7.1

- [`volatile_transparent`](rules/volatile.md): paragraph 4 (a prefixed instruction is one instruction)
- Finding [F-003](by-finding.md#f-003): paragraph 4

## §III.1.7.2

- [`leave_target`](rules/leave.md): paragraph 1

## §III.1.7.5

- Finding [F-014](by-finding.md#f-014): whole section
- **Augments document**, Backward branch constraints, “Backward branch constraints” ([line 1159](augments.md)), which amends §III.1.7.5. Cited by finding [F-014](by-finding.md#f-014).

## §III.1.7.6

- [`leave_target`](rules/leave.md): whole section

## §III.1.8

- [`stloc_stack`](rules/stloc.md): paragraph 5 ("The verifiability section of each operation description…")
- [`add_stack`](rules/add.md): paragraph 5 ("The verifiability section of each operation description…")
- [`ldind_stack`](rules/ldind.md): paragraph 5 ("The verifiability section of each operation description…")
- Finding [F-001](by-finding.md#f-001): paragraph 5
- Finding [F-004](by-finding.md#f-004): whole section
- Finding [F-009](by-finding.md#f-009): paragraph 5, sentence 1
- Finding [F-017](by-finding.md#f-017): paragraph 5, sentence 1

## §III.1.8.1.1

- [`ldloc_init`](rules/ldloc.md): paragraph 2 ("verifiable methods shall have the localsinit bit set")
- Finding [F-006](by-finding.md#f-006): paragraph 2 and the rationale after it

## §III.1.8.1.2

- Finding [F-008](by-finding.md#f-008): paragraph 1

## §III.1.8.1.2.1

- [`call_no_byref_return`](rules/call.md): paragraph after the table ("A method can be defined as returning a managed pointer, but calls upon such methods are not verifiable.")
- [`callvirt_no_byref_return`](rules/callvirt.md): paragraph after the table ("A method can be defined as returning a managed pointer, but calls upon such methods are not verifiable.")
- [`constrained_no_byref_return`](rules/constrained.md): paragraph after the table ("A method can be defined as returning a managed pointer, but calls upon such methods are not verifiable.")

## §III.1.8.1.2.3

- Finding [F-008](by-finding.md#f-008): whole section
- Finding [F-013](by-finding.md#f-013): rules 6 and 7

## §III.1.8.1.3

- Finding [F-008](by-finding.md#f-008): paragraph 2 ("the compatibility function defined in §III.1.8.1.2.2")

## §III.2

- [`volatile_follows`](rules/volatile.md): paragraph 1 ("It is not valid CIL to have a prefix without immediately following it by one of the instructions it is permitted to precede.")
- Finding [F-002](by-finding.md#f-002): paragraph 1
- Finding [F-003](by-finding.md#f-003): paragraph 1
- **Augments document**, Default Interface Methods, “Proposed specification change” ([line 434](augments.md)), which amends §III.2.1.
  - Not cited by [volatile](rules/volatile.md): The volatile family cites §III.2, the introduction to prefixes. This heading amends §III.2.1, which describes the `constrained.` prefix. It says nothing about the `volatile.` prefix.
- **Augments document**, Static Interface Methods, “III.2.1, constrained. - (prefix) invoke a member on a value of a variable type (page 316)” ([line 802](augments.md)), which amends §III.2.1. Cited by [`constrained_follows`](rules/constrained.md).
  - Not cited by [volatile](rules/volatile.md): The volatile family cites §III.2, the introduction to prefixes. This heading amends §III.2.1, which describes the `constrained.` prefix. It says nothing about the `volatile.` prefix.
- **Augments document**, ByRefLike types in generics, “III.2.1” ([line 1078](augments.md)), which amends §III.2.1.
  - Not cited by [volatile](rules/volatile.md): The volatile family cites §III.2, the introduction to prefixes. This heading amends §III.2.1, which describes the `constrained.` prefix. It says nothing about the `volatile.` prefix.

## §III.2.1

- [`constrained_follows`](rules/constrained.md): Correctness, sentence 1
- [`constrained_follows`](rules/constrained.md): Description, sentence 1
- [`constrained_type_token`](rules/constrained.md): Correctness, sentence 2
- [`constrained_accessible`](rules/constrained.md): Verifiability, sentence 2
- [`constrained_stack`](rules/constrained.md): Stack Transition
- [`constrained_ptr_byref`](rules/constrained.md): Description, sentence 2
- [`constrained_ptr_type`](rules/constrained.md): Verifiability, sentence 1
- [`constrained_ptr_type`](rules/constrained.md): Description, sentence 2
- [`constrained_this`](rules/constrained.md): Verifiability, sentence 3 ("This is equivalent to requiring that a boxed thisType must be a subclass of the class which method belongs to.")
- [`constrained_this`](rules/constrained.md): Verifiability, sentence 2
- [`constrained_args`](rules/constrained.md): Verifiability, sentence 2
- [`constrained_result`](rules/constrained.md): Stack Transition
- Finding [F-013](by-finding.md#f-013): Verifiability, sentences 2 and 3
- Finding [F-018](by-finding.md#f-018): Description, the sentence "Normally the callvirt instruction is not valid on value types."
- **Augments document**, Default Interface Methods, “Proposed specification change” ([line 434](augments.md)), which amends §III.2.1.
  - Not cited by [constrained](rules/constrained.md): In §III.2.1 the text extends the paragraph on the case where ptr, the managed pointer operand, is boxed. In §III.4.2 it adds two exceptions that the call may throw when it runs. It changes no condition under Correctness or Verifiability.
- **Augments document**, Static Interface Methods, “III.2.1, constrained. - (prefix) invoke a member on a value of a variable type (page 316)” ([line 802](augments.md)), which amends §III.2.1. Cited by [`constrained_follows`](rules/constrained.md).
- **Augments document**, ByRefLike types in generics, “III.2.1” ([line 1078](augments.md)), which amends §III.2.1.
  - Not cited by [constrained](rules/constrained.md): The text adds a case to what the prefixed call does when it runs: it throws an exception at the call site when thisType, the type the prefix names, is ByRefLike and does not implement the method. It states no condition of verification. The rule requires boxed thisType to be verifier-assignable-to the type the method belongs to. Whether the text bears on that condition when thisType cannot be boxed is left to be considered when the type definitions are written.

## §III.2.5

- Finding [F-002](by-finding.md#f-002): Correctness and Verifiability

## §III.2.6

- [`volatile_follows`](rules/volatile.md): Description, paragraph 2
- [`volatile_follows`](rules/volatile.md): Correctness and Verifiability
- [`volatile_transparent`](rules/volatile.md): Stack Transition
- Finding [F-002](by-finding.md#f-002): Description, paragraph 2
- Finding [F-002](by-finding.md#f-002): Correctness and Verifiability
- Finding [F-003](by-finding.md#f-003): Description, paragraph 2
- Finding [F-012](by-finding.md#f-012): Stack Transition
- Finding [F-012](by-finding.md#f-012): Description, paragraph 2, last sentence

## §III.3.1

- [`add_stack`](rules/add.md): Stack Transition
- [`add_valid`](rules/add.md): Correctness and Verifiability
- [`add_verifiable`](rules/add.md): Correctness and Verifiability
- [`add_result`](rules/add.md): Stack Transition

## §III.3.19

- [`call_token`](rules/call.md): Description, paragraph 1
- [`call_token`](rules/call.md): Verifiability, item (a)
- [`call_stack`](rules/call.md): Stack Transition
- [`call_stack`](rules/call.md): Correctness, sentence 1
- [`call_this`](rules/call.md): Verifiability, item (b)
- [`call_args`](rules/call.md): Verifiability, item (c)
- [`call_accessible`](rules/call.md): Verifiability, item (d)
- [`call_not_abstract`](rules/call.md): Verifiability, item (e)
- [`call_result`](rules/call.md): Stack Transition
- [`call_result`](rules/call.md): Description, last paragraph
- [`call_result`](rules/call.md): Verifiability, paragraph after item (e)
- Finding [F-001](by-finding.md#f-001): Correctness
- Finding [F-009](by-finding.md#f-009): Verifiability, item (a)
- Finding [F-009](by-finding.md#f-009): Description, paragraph 1
- Finding [F-015](by-finding.md#f-015): whole section
- Finding [F-017](by-finding.md#f-017): Verifiability, item (e)
- **Augments document**, Static Interface Methods, “III.3.19, call - call a method (page 342)” ([line 846](augments.md)), which amends §III.3.19.
  - Not cited by [call](rules/call.md): This heading changes the Description of call to include calls to virtual static methods. The call rule written so far covers only the typical use of call and treats no virtual static method. The rule for the amended call is to be written with the rules for the first slice, the first group of instructions the project covers.

## §III.3.29

- Finding [F-015](by-finding.md#f-015): whole section
- **Augments document**, Unsigned data conversion with overflow detection, “III.3.19, conv.ovf.to type.un (page 354)” ([line 979](augments.md)), which amends §III.3.29. Cited by finding [F-015](by-finding.md#f-015).

## §III.3.34

- Finding [F-020](by-finding.md#f-020): Description, the sentence beginning "In particular"

## §III.3.35

- Finding [F-020](by-finding.md#f-020): Description, the sentence beginning "In particular"

## §III.3.42

- [`ldind_stack`](rules/ldind.md): Stack Transition
- [`ldind_address`](rules/ldind.md): Description, paragraph 1
- [`ldind_managed`](rules/ldind.md): Verifiability, both paragraphs
- [`ldind_ref_not_generic`](rules/ldind.md): Correctness, sentence 2
- [`ldind_ref_reference`](rules/ldind.md): Verifiability, paragraph 1
- [`ldind_assignable`](rules/ldind.md): Verifiability, paragraph 2
- [`ldind_result`](rules/ldind.md): Stack Transition
- [`ldind_result`](rules/ldind.md): Verifiability, both paragraphs
- Finding [F-001](by-finding.md#f-001): Correctness, sentence 1
- Finding [F-011](by-finding.md#f-011): Description, paragraph 1

## §III.3.43

- [`ldloc_index`](rules/ldloc.md): Correctness, sentence 1
- [`ldloc_range`](rules/ldloc.md): Correctness, sentence 2
- [`ldloc_init`](rules/ldloc.md): Verifiability, sentence 1
- [`ldloc_result`](rules/ldloc.md): Stack Transition
- [`ldloc_result`](rules/ldloc.md): Verifiability, sentence 2
- Finding [F-006](by-finding.md#f-006): Verifiability, sentence 1

## §III.3.46

- [`leave_target`](rules/leave.md): Correctness
- [`leave_result`](rules/leave.md): Description, paragraphs 1 and 2
- Finding [F-004](by-finding.md#f-004): Verifiability
- Finding [F-010](by-finding.md#f-010): Description, paragraph 2

## §III.3.62

- Finding [F-011](by-finding.md#f-011): Description, paragraph 1

## §III.3.63

- [`stloc_stack`](rules/stloc.md): Stack Transition
- [`stloc_index`](rules/stloc.md): Correctness, sentence 1
- [`stloc_range`](rules/stloc.md): Correctness, sentence 2
- [`stloc_assignable`](rules/stloc.md): Verifiability
- [`stloc_result`](rules/stloc.md): Stack Transition
- Finding [F-001](by-finding.md#f-001): Description, sentence 2

## §III.4.2

- [`callvirt_token`](rules/callvirt.md): Description, paragraph beginning "method is a metadata token"
- [`callvirt_token`](rules/callvirt.md): Correctness, sentence 1
- [`callvirt_has_this`](rules/callvirt.md): Description, paragraph beginning "The arguments are placed on the stack" ("The this pointer (always required for callvirt) shall be pushed first")
- [`callvirt_accessible`](rules/callvirt.md): Verifiability, item (d)
- [`callvirt_stack`](rules/callvirt.md): Stack Transition
- [`callvirt_stack`](rules/callvirt.md): Correctness, sentence 1
- [`callvirt_this`](rules/callvirt.md): Verifiability, item (b)
- [`callvirt_args`](rules/callvirt.md): Verifiability, item (c)
- [`callvirt_result`](rules/callvirt.md): Stack Transition
- [`callvirt_result`](rules/callvirt.md): Description, paragraph beginning "callvirt pops the object"
- [`callvirt_result`](rules/callvirt.md): Verifiability, paragraph after item (d)
- [`constrained_method`](rules/constrained.md): Description, paragraph beginning "method is a metadata token"
- [`constrained_method`](rules/constrained.md): Correctness, sentence 1
- [`constrained_has_this`](rules/constrained.md): Description, paragraph beginning "The arguments are placed on the stack" ("The this pointer (always required for callvirt) shall be pushed first")
- [`constrained_accessible`](rules/constrained.md): Verifiability, item (d)
- [`constrained_stack`](rules/constrained.md): Stack Transition
- [`constrained_args`](rules/constrained.md): Verifiability, item (c)
- [`constrained_result`](rules/constrained.md): Stack Transition
- [`constrained_result`](rules/constrained.md): Description, paragraph beginning "callvirt pops the object"
- [`constrained_result`](rules/constrained.md): Verifiability, paragraph after item (d)
- Finding [F-001](by-finding.md#f-001): Correctness
- Finding [F-009](by-finding.md#f-009): Correctness, sentence 1
- Finding [F-018](by-finding.md#f-018): Description, the note on calls to methods on value types
- Finding [F-019](by-finding.md#f-019): Description, paragraph 1, sentence 3
- **Augments document**, Default Interface Methods, “Proposed specification change” ([line 434](augments.md)), which amends §III.4.2.
  - Not cited by [callvirt](rules/callvirt.md): For §III.4.2 the text adds two exceptions that callvirt may throw when it runs. It changes no condition under Correctness or Verifiability.
  - Not cited by [constrained](rules/constrained.md): In §III.2.1 the text extends the paragraph on the case where ptr, the managed pointer operand, is boxed. In §III.4.2 it adds two exceptions that the call may throw when it runs. It changes no condition under Correctness or Verifiability.

