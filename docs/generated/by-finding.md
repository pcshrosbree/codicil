# Index by finding

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

A finding is a place where the admitted sources are silent, ambiguous or in conflict. Each is an open question. The working choice is what the rules do meanwhile, and the clauses named are where they do it.

| Finding | Kind | Clauses |
|---|---|---|
| [F-001](#f-001) | ambiguous | [`stloc_assignable`](rules/stloc.md), [`add_valid`](rules/add.md), [`call_this`](rules/call.md), [`call_args`](rules/call.md), [`callvirt_this`](rules/callvirt.md), [`callvirt_args`](rules/callvirt.md), [`ldind_address`](rules/ldind.md), [`ldind_assignable`](rules/ldind.md), [`constrained_ptr_byref`](rules/constrained.md), [`constrained_ptr_type`](rules/constrained.md), [`constrained_args`](rules/constrained.md) |
| [F-002](#f-002) | conflict | [`volatile_follows`](rules/volatile.md) |
| [F-003](#f-003) | ambiguous | [`volatile_repeat`](rules/volatile.md) |
| [F-004](#f-004) | silent | [`leave_target`](rules/leave.md), [`leave_src_handler`](rules/leave.md), [`leave_src_protected`](rules/leave.md), [`leave_src_catch`](rules/leave.md), [`leave_tgt_handler`](rules/leave.md), [`leave_tgt_protected`](rules/leave.md) |
| [F-005](#f-005) | ambiguous | [`leave_src_protected`](rules/leave.md), [`leave_src_catch`](rules/leave.md) |
| [F-006](#f-006) | ambiguous | [`ldloc_init`](rules/ldloc.md) |
| [F-007](#f-007) | silent | [`add_tracked`](rules/add.md) |
| [F-008](#f-008) | conflict |  |
| [F-009](#f-009) | ambiguous | [`call_token`](rules/call.md) |
| [F-010](#f-010) | conflict | [`leave_src_handler`](rules/leave.md) |
| [F-011](#f-011) | ambiguous | [`ldind_address`](rules/ldind.md) |
| [F-012](#f-012) | conflict | [`volatile_transparent`](rules/volatile.md) |
| [F-013](#f-013) | ambiguous | [`constrained_this`](rules/constrained.md) |
| [F-014](#f-014) | conflict |  |
| [F-015](#f-015) | conflict |  |
| [F-016](#f-016) | conflict |  |

## F-001

*ambiguous*

The standard does not say, in general, when a wrong operand type makes an instruction invalid and when it makes it only unverifiable. Paragraph 5 of §III.1.8 requires the stack to "correspond to the types shown in the stack transition diagram". But most diagrams name items without giving types. The description of stloc says the type of value "shall match" the local's type. The description of call asks for "the correct number and type of arguments". Table III.9, which would settle the matter for call, is informative. The augments document says of §III.1.6 only that one of its conversions does not match practice; it does not make the table normative.

**Working choice.** A failed verifier-assignable-to condition is unverifiable. A missing stack item, an operand type that an operand type table marks ✗, or an operand that is not of the kind the Description names, is invalid.

**Clauses.** [`stloc_assignable`](rules/stloc.md), [`add_valid`](rules/add.md), [`call_this`](rules/call.md), [`call_args`](rules/call.md), [`callvirt_this`](rules/callvirt.md), [`callvirt_args`](rules/callvirt.md), [`ldind_address`](rules/ldind.md), [`ldind_assignable`](rules/ldind.md), [`constrained_ptr_byref`](rules/constrained.md), [`constrained_ptr_type`](rules/constrained.md), [`constrained_args`](rules/constrained.md)

**About.** §III.1.8, paragraph 5; §III.3.63, Description, sentence 2; §III.3.19, Correctness, sentence 1; §III.1.6, Table III.9 (informative); Augments, Implict argument coercion rules, “Implict argument coercion rules”, amending §III.1.6

## F-002

*conflict*

For volatile., the Description says the prefix "shall" immediately precede one of the listed instructions, while the Correctness and Verifiability paragraph says it "should" be followed by one. The same paragraph for unaligned. says "shall".

**Working choice.** Read as "shall": volatile. before any other instruction is invalid, as §III.2 paragraph 1 says of every prefix.

**Clauses.** [`volatile_follows`](rules/volatile.md)

**About.** §III.2.6, Description, paragraph 2; §III.2.6, Correctness and Verifiability; §III.2.5, Correctness and Verifiability; §III.2, paragraph 1

## F-003

*ambiguous*

The standard never says whether the same prefix may appear twice on one instruction (volatile. volatile. ldind.i4). Two places lean towards forbidding it: §III.2 says a prefix must be immediately followed "by one of the instructions it is permitted to precede", and §III.2.6 names only unaligned. as a prefix that volatile. may be combined with. One leaves room for it: §III.1.7.1 treats an instruction with its prefixes as one instruction, and nothing forbids the repetition in so many words.

**Working choice.** Convention C-2 is applied: a repeated volatile. prefix is invalid.

**Clauses.** [`volatile_repeat`](rules/volatile.md)

**About.** §III.2, paragraph 1; §III.2.6, Description, paragraph 2; §III.1.7.1, paragraph 4

## F-004

*silent*

The Verifiability paragraph of leave says only "See §III.1.8 for details", and §III.1.8 does not mention leave. The conditions on leave are in §I.12.4.2.8.2.8, which states them as conditions of validity.

**Working choice.** Every condition of §I.12.4.2.8.2.8 is a validity condition; leave has no further verifiability condition.

**Clauses.** [`leave_target`](rules/leave.md), [`leave_src_handler`](rules/leave.md), [`leave_src_protected`](rules/leave.md), [`leave_src_catch`](rules/leave.md), [`leave_tgt_handler`](rules/leave.md), [`leave_tgt_protected`](rules/leave.md)

**About.** §III.3.46, Verifiability; §III.1.8, whole clause

## F-005

*ambiguous*

"The first instruction of a disjoint protected block" does not say what the block is disjoint from. In rule 2 it is presumably the source's protected block. In rule 3 the source is in a handler, and the candidates are the handler, its associated protected block, or the whole exception entry. §I.12.4.2.7 defines "disjoint" for pairs of exception entries, not for pairs of blocks.

**Working choice.** Disjoint from the block the rule is being applied to: the source's protected block in rule 2, the source's handler in rule 3. Two blocks are disjoint when they share no address.

**Clauses.** [`leave_src_protected`](rules/leave.md), [`leave_src_catch`](rules/leave.md)

**About.** §I.12.4.2.8.2.8, source, rules 2 and 3

## F-006

*ambiguous*

A verifiable method "shall have the localsinit bit set", yet a CLI may accept a method without it by definite-assignment analysis, which the standard does not define. Whether a load from a local in a method without localsinit is verifiable therefore depends on an analysis left to the implementation.

**Working choice.** No definite-assignment analysis: without localsinit, ldloc is unverifiable.

**Clauses.** [`ldloc_init`](rules/ldloc.md)

**About.** §III.3.43, Verifiability, sentence 1; §III.1.8.1.1, paragraph 2 and the rationale after it

## F-007

*silent*

The operand type tables have rows and columns for six types. A value type or a typed reference on the stack has none, and the standard does not say what an arithmetic instruction applied to one is.

**Working choice.** Invalid, like a cell marked ✗.

**Clauses.** [`add_tracked`](rules/add.md)

**About.** §III.1.5, paragraph 1 and Table III.2

## F-008

*conflict*

The merge rules, and the introduction to the verification type system, cite §III.1.8.1.2.2 for the type compatibility rules. That subclause is about controlled-mutability managed pointers; the relation is defined in §III.1.8.1.2.3.

**Working choice.** Read both citations as §III.1.8.1.2.3.

**Clauses.** None yet. The merge of stack states is not written yet. None of the worked rules uses it.

**About.** §III.1.8.1.3, paragraph 2 ("the compatibility function defined in §III.1.8.1.2.2"); §III.1.8.1.2.3, whole subclause; §III.1.8.1.2, paragraph 1

## F-009

*ambiguous*

call lists "method refers to a valid methodref, methoddef, or methodspec token" among the things verification checks. Read alone, that makes a bad token only unverifiable. But an instruction whose token names no method is not an instruction the Description defines. For callvirt the standard differs. Its Correctness paragraph says that correct CIL "ensures that the destination method exists", so there a bad token is plainly invalid, and callvirt carries no finding.

**Working choice.** A token that does not refer to a method makes the call invalid.

**Clauses.** [`call_token`](rules/call.md)

**About.** §III.3.19, Verifiability, item (a); §III.3.19, Description, paragraph 1; §III.4.2, Correctness, sentence 1

## F-010

*conflict*

According to its description, leave "can be used to exit a try, filter, or catch block". Partition I disagrees. Its §I.12.4.2.8.2.8 says that if the source is within a filter the target shall be within the same filter. The note that follows says control "cannot be transferred out of a filter, fault handler, or finally handler via the leave(.s) instruction".

**Working choice.** Follow §I.12.4.2.8.2.8, which states the rule: leave cannot exit a filter.

**Clauses.** [`leave_src_handler`](rules/leave.md)

**About.** §III.3.46, Description, paragraph 2; §I.12.4.2.8.2.8, source, rule 1, and the note after it

## F-011

*ambiguous*

The description of ldind gives addr as "an unmanaged pointer, native int, or managed pointer, &", as if an unmanaged pointer and a native int were different stack types. The description of stind gives it as "an unmanaged pointer, type native int, or managed pointer, type &".

**Working choice.** An unmanaged pointer on the stack has type native int, as stind says. ldind accepts as an address a managed pointer or a native int.

**Clauses.** [`ldind_address`](rules/ldind.md)

**About.** §III.3.42, Description, paragraph 1; §III.3.62, Description, paragraph 1

## F-012

*conflict*

The stack transition of volatile. is "…, addr → …, addr". The Description also allows the prefix on ldsfld and stsfld, which take no address from the stack.

**Working choice.** The diagram is read as saying that the prefix leaves the stack as it is, whatever the instruction that follows takes from it.

**Clauses.** [`volatile_transparent`](rules/volatile.md)

**About.** §III.2.6, Stack Transition; §III.2.6, Description, paragraph 2, last sentence

## F-013

*ambiguous*

For constrained. callvirt the standard says the rules of callvirt "apply after the ptr transformation", and that this "is equivalent to requiring that a boxed thisType must be a subclass of the class which method belongs to". "Subclass" is not one of the standard's type relations, and read literally it leaves out a method that belongs to an interface thisType implements.

**Working choice.** "Subclass of" is read as verifier-assignable-to, which takes a boxed type to its base class and to the interfaces it implements.

**Clauses.** [`constrained_this`](rules/constrained.md)

**About.** §III.2.1, Verifiability, sentences 2 and 3; §III.1.8.1.2.3, rules 6 and 7

## F-014

*conflict*

The augments document says that "Section "II.1.7.5 Backward branch constraints" is deleted". The section with that title is §III.1.7.5, not a section of Partition II.

**Working choice.** Read as §III.1.7.5: that section is deleted.

**Clauses.** None yet. §III.1.7.5 bears on the whole-method judgment, which is not written yet. No worked rule cites it.

**About.** Augments, Backward branch constraints, “Backward branch constraints”, amending §III.1.7.5; §III.1.7.5, whole section

## F-015

*conflict*

A heading of the augments document reads "III.3.19, conv.ovf.to type.un (page 354)". §III.3.19 is call. The instruction the heading names, and the page it gives, are those of §III.3.29, conv.ovf.<to type>.un.

**Working choice.** Read as §III.3.29. The text under the heading does not amend call.

**Clauses.** None yet. No rule for conv.ovf.<to type>.un is written yet.

**About.** Augments, Unsigned data conversion with overflow detection, “III.3.19, conv.ovf.to type.un (page 354)”, amending §III.3.29; §III.3.29, whole section; §III.3.19, whole section

## F-016

*conflict*

Under "Signatures", items 3 and 5 of the augments document refer to "II.23.21.12" for the grammar of Type. The grammar of Type is §II.23.2.12.

**Working choice.** Read as §II.23.2.12.

**Clauses.** None yet. Signature grammars are metadata, which the checker takes as given. No rule cites them.

**About.** Augments, Signatures, “5. TypeSpecs can encode more than specified”, amending §II.23.2.14; §II.23.2.12, whole section

## Conventions

Clauses the sources do not supply, each with the question it raises.

- [`ldloc_init`](rules/ldloc.md): The standard lets a CLI accept a method without localsinit if it performs definite-assignment analysis, and does not define that analysis. This reading performs none. Should it?
- [`add_tracked`](rules/add.md): Table III.2 has no row or column for a value type or a typed reference on the stack. This reading treats such an operand as invalid, like a cell marked ✗. Is that right?
- [`call_token`](rules/call.md): Item (a) is listed among the things verification checks, which read alone would make a bad token unverifiable. This reading makes it invalid, because the Description defines call only for a token that names a method. Which is it?
- [`volatile_repeat`](rules/volatile.md): Convention C-2 is applied: the sources do not say what a prefix that appears twice on one instruction means, so it is invalid. Finding F-003. Should a repeated prefix be accepted?
