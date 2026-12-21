# Index by finding

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

A finding is an open question: a place where the sources the project admits are silent, ambiguous or in conflict. Its working choice is the answer the rules use until the question is ruled on. A clause is one named condition or step of a rule; the clauses listed for a finding are those that carry its working choice. Where the Clauses cell is empty, no clause carries it yet, and the finding's entry says why. The About line gives the passages the finding is about.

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
| [F-017](#f-017) | ambiguous | [`call_not_abstract`](rules/call.md) |
| [F-018](#f-018) | conflict | [`callvirt_this`](rules/callvirt.md) |
| [F-019](#f-019) | conflict | [`callvirt_token`](rules/callvirt.md), [`constrained_method`](rules/constrained.md) |
| [F-020](#f-020) | conflict | [`leave_src_handler`](rules/leave.md) |

## F-001

*ambiguous*

The standard does not say, in general, when a wrong operand type makes an instruction invalid and when it makes it only unverifiable. Paragraph 5 of §III.1.8 requires the stack to "correspond to the types shown in the stack transition diagram". But most diagrams name items without giving types. The description of stloc says the type of value "shall match" the local's type. The Correctness paragraph of call asks for "the correct number and type of arguments", that of callvirt that "the values on the stack correspond to the types of the parameters of the method being called", and that of ldind that the instruction be used "in a manner consistent with the type of the pointer". None says at which level of type it is stated, or by what relation. The two paragraphs on calls add that correct CIL "also allows a native int to be passed as a byref (&)", which can be read as saying that correct CIL allows the argument types that verified CIL allows and that one more. Two places in Partition I do name a kind of type: §I.12.4.1.4 says that "For methods on objects (including boxed value types), the this pointer is of type O (object reference)", and §I.12.3.2.1 says that an unmanaged pointer may match a parameter that requires a managed pointer, and that "The reverse, however, is not permitted". The worked rules state neither. Table III.9, in §III.1.6, would settle the matter for call, but it is informative. The augments document casts doubt on that section as a whole: "Implicit argument coercion as defined in section III.1.6 does not match with existing practice in CLR runtimes." It then gives one example, introduced by "Notably", and no replacement wording. So it gives nothing that can be applied, and it does not make the table normative.

**Working choice.** An instruction that fails a verifier-assignable-to condition is unverifiable. An instruction is invalid if a stack item it needs is missing, if an operand has a type that an operand type table marks ✗, or if an operand is not of the kind the Description names. The requirements on type that the Correctness paragraphs of call, callvirt and ldind state in general words have no clause of their own. So an argument that is not verifier-assignable-to its parameter is reported as unverifiable, also where the other reading of those paragraphs would make it invalid.

**Clauses.** [`stloc_assignable`](rules/stloc.md), [`add_valid`](rules/add.md), [`call_this`](rules/call.md), [`call_args`](rules/call.md), [`callvirt_this`](rules/callvirt.md), [`callvirt_args`](rules/callvirt.md), [`ldind_address`](rules/ldind.md), [`ldind_assignable`](rules/ldind.md), [`constrained_ptr_byref`](rules/constrained.md), [`constrained_ptr_type`](rules/constrained.md), [`constrained_args`](rules/constrained.md)

**About.** §III.1.8, paragraph 5; §III.3.63, Description, sentence 2; §III.3.19, Correctness; §III.4.2, Correctness; §III.3.42, Correctness, sentence 1; §I.12.4.1.4, item 1; §I.12.3.2.1, the item beginning "When a method is called"; §III.1.6, Table III.9 (informative); Augments, Implict argument coercion rules, “Implict argument coercion rules”, amending §III.1.6

## F-002

*conflict*

For volatile., the Description says the prefix "shall" immediately precede one of the listed instructions, while the Correctness and Verifiability paragraph says it "should" be followed by one. The corresponding paragraph for unaligned. says "shall".

**Working choice.** Read "should" as "shall": volatile. before an instruction that is not in the list is invalid, as §III.2, paragraph 1, says of every prefix.

**Clauses.** [`volatile_follows`](rules/volatile.md)

**About.** §III.2.6, Description, paragraph 2; §III.2.6, Correctness and Verifiability; §III.2.5, Correctness and Verifiability; §III.2, paragraph 1

## F-003

*ambiguous*

The standard never says whether the same prefix may appear twice on one instruction (volatile. volatile. ldind.i4). Two places lean towards forbidding it: §III.2 says a prefix must be immediately followed "by one of the instructions it is permitted to precede", and §III.2.6 names only unaligned. as a prefix that volatile. may be combined with. One place leaves room for it: §III.1.7.1 treats an instruction and its prefixes as one instruction. Nothing forbids the repetition in so many words.

**Working choice.** A repeated volatile. prefix is invalid, by convention C-2 of [the conventions](../conventions.md): where the admitted sources do not say what a use means or whether it is allowed, it is invalid.

**Clauses.** [`volatile_repeat`](rules/volatile.md)

**About.** §III.2, paragraph 1; §III.2.6, Description, paragraph 2; §III.1.7.1, paragraph 4

## F-004

*silent*

The Verifiability paragraph of leave says only "See §III.1.8 for details", and §III.1.8 does not mention leave. The conditions on leave are in §I.12.4.2.8.2.8, which states them as conditions of validity.

**Working choice.** Every condition of §I.12.4.2.8.2.8 is a validity condition; leave has no further verifiability condition.

**Clauses.** [`leave_target`](rules/leave.md), [`leave_src_handler`](rules/leave.md), [`leave_src_protected`](rules/leave.md), [`leave_src_catch`](rules/leave.md), [`leave_tgt_handler`](rules/leave.md), [`leave_tgt_protected`](rules/leave.md)

**About.** §III.3.46, Verifiability; §III.1.8, whole section

## F-005

*ambiguous*

The phrase "the first instruction of a disjoint protected block" does not say what the block is disjoint from. In source rule 2 of §I.12.4.2.8.2.8, the block is presumably disjoint from the protected block that contains the source, the leave instruction. In source rule 3 the source is in a handler, and the candidates are that handler, its associated protected block, or the whole exception entry. §I.12.4.2.7 defines "disjoint" for pairs of exception entries, not for pairs of blocks.

**Working choice.** The protected block in that phrase is disjoint from the block that contains the source: in rule 2 the protected block that contains it, and in rule 3 the handler that contains it. Two blocks are disjoint when they share no address.

**Clauses.** [`leave_src_protected`](rules/leave.md), [`leave_src_catch`](rules/leave.md)

**About.** §I.12.4.2.8.2.8, source, rules 2 and 3

## F-006

*ambiguous*

A verifiable method "shall have the localsinit bit set", yet a CLI may accept a method without the bit by performing definite-assignment analysis, which the standard does not define. Whether a load from a local in a method without localsinit is verifiable therefore depends on an analysis left to the implementation.

**Working choice.** No definite-assignment analysis: without localsinit, ldloc is unverifiable.

**Clauses.** [`ldloc_init`](rules/ldloc.md)

**About.** §III.3.43, Verifiability, sentence 1; §III.1.8.1.1, paragraph 2 and the rationale after it

## F-007

*silent*

The operand type tables have rows and columns for six types. Neither a user-defined value type nor a typed reference on the stack has a row or column. §I.12.1 says of user-defined value types that "the only built-in operations on them are those that compute their address and copy them between the stack and memory", which leaves arithmetic out. But no place says whether an arithmetic instruction applied to such an operand is invalid or only unverifiable, and for a typed reference the standard says nothing.

**Working choice.** Such an instruction is invalid, as if its cell were marked ✗.

**Clauses.** [`add_tracked`](rules/add.md)

**About.** §III.1.5, paragraph 1 and Table III.2; §I.12.1, the sentence beginning "User-defined value types can appear"

## F-008

*conflict*

The merge rules, and the introduction to the verification type system, cite §III.1.8.1.2.2 for the type compatibility rules. That subclause is about controlled-mutability managed pointers; the relation is defined in §III.1.8.1.2.3.

**Working choice.** Read both citations as §III.1.8.1.2.3.

**Clauses.** None yet. The merge of stack states where control-flow paths meet is not yet written, and none of the rules written so far uses it.

**About.** §III.1.8.1.3, paragraph 2 ("the compatibility function defined in §III.1.8.1.2.2"); §III.1.8.1.2.3, whole section; §III.1.8.1.2, paragraph 1

## F-009

*ambiguous*

Under Verifiability, call lists "method refers to a valid methodref, methoddef, or methodspec token" among the things verification checks. Read alone, that makes a bad token only unverifiable. But §III.1.8 says that "The verifiability section of each operation description specifies requirements both for correct CIL generation and for verification", and item (a) does not say which of the two it is. And the Description defines call only for a token that names a method, so it gives no meaning to a call whose token names none. For callvirt the standard differs. Its Correctness paragraph says that correct CIL "ensures that the destination method exists", so for callvirt a bad token is plainly invalid, and the callvirt token raises no finding.

**Working choice.** A token that does not refer to a method makes the call invalid.

**Clauses.** [`call_token`](rules/call.md)

**About.** §III.1.8, paragraph 5, sentence 1; §III.3.19, Verifiability, item (a); §III.3.19, Description, paragraph 1; §III.4.2, Correctness, sentence 1

## F-010

*conflict*

According to its description, leave "can be used to exit a try, filter, or catch block". Partition I disagrees. Its §I.12.4.2.8.2.8 says that if the source is within a filter the target shall be within the same filter. The note that follows says control "cannot be transferred out of a filter, fault handler, or finally handler via the leave(.s) instruction".

**Working choice.** Follow §I.12.4.2.8.2.8, which states the rule: leave cannot exit a filter.

**Clauses.** [`leave_src_handler`](rules/leave.md)

**About.** §III.3.46, Description, paragraph 2; §I.12.4.2.8.2.8, source, rule 1, and the note after it

## F-011

*ambiguous*

The description of ldind gives addr as "an unmanaged pointer, native int, or managed pointer, &", as if an unmanaged pointer and a native int were different stack types. The description of stind gives its address as "an unmanaged pointer, type native int, or managed pointer, type &".

**Working choice.** An unmanaged pointer on the stack has type native int, as stind says. ldind accepts as an address a managed pointer or a native int.

**Clauses.** [`ldind_address`](rules/ldind.md)

**About.** §III.3.42, Description, paragraph 1; §III.3.62, Description, paragraph 1

## F-012

*conflict*

The stack transition of volatile. is "…, addr → …, addr". The Description also allows the prefix on ldsfld and stsfld, which take no address from the stack.

**Working choice.** The diagram is read as saying that the prefix itself leaves the stack unchanged, whatever the instruction that follows takes from it.

**Clauses.** [`volatile_transparent`](rules/volatile.md)

**About.** §III.2.6, Stack Transition; §III.2.6, Description, paragraph 2, last sentence

## F-013

*ambiguous*

For constrained. callvirt the standard says the rules of callvirt "apply after the ptr transformation". It adds that this "is equivalent to requiring that a boxed thisType must be a subclass of the class which method belongs to". "Subclass" is not one of the standard's type relations, and read literally it leaves out a method that belongs to an interface thisType implements.

**Working choice.** "Subclass of" is read as verifier-assignable-to. Under that relation a boxed type is verifier-assignable-to its base class and to the interfaces it implements.

**Clauses.** [`constrained_this`](rules/constrained.md)

**About.** §III.2.1, Verifiability, sentences 2 and 3; §III.1.8.1.2.3, rules 6 and 7

## F-014

*conflict*

The augments document says that “Section "II.1.7.5 Backward branch constraints" is deleted”. The section with that title is §III.1.7.5, not a section of Partition II.

**Working choice.** Read as §III.1.7.5: that section is deleted.

**Clauses.** None yet. §III.1.7.5 bears on the verification of a method as a whole. The rule for that is not yet written, and none of the rules written so far cites the section.

**About.** Augments, Backward branch constraints, “Backward branch constraints”, amending §III.1.7.5; §III.1.7.5, whole section

## F-015

*conflict*

A heading of the augments document reads "III.3.19, conv.ovf.to type.un (page 354)". §III.3.19 is call. Both the instruction the heading names and the page it gives are those of §III.3.29, `conv.ovf.<to type>.un`.

**Working choice.** Read as §III.3.29. The text under the heading does not amend call.

**Clauses.** None yet. No rule for `conv.ovf.<to type>.un` is written yet.

**About.** Augments, Unsigned data conversion with overflow detection, “III.3.19, conv.ovf.to type.un (page 354)”, amending §III.3.29; §III.3.29, whole section; §III.3.19, whole section

## F-016

*conflict*

Under "Signatures", items 3 and 5 of the augments document refer to "II.23.21.12" for the grammar of Type. The grammar of Type is §II.23.2.12.

**Working choice.** Read as §II.23.2.12.

**Clauses.** None yet. The signature grammars define metadata, which the checker takes as given. No rule cites them.

**About.** Augments, Signatures, “5. TypeSpecs can encode more than specified”, amending §II.23.2.14; §II.23.2.12, whole section

## F-017

*ambiguous*

Partition II says that "Abstract virtual methods (which shall only be defined in abstract classes or interfaces) shall be called only with a callvirt instruction", and that "valid code shall adhere to restrictions presented in this Partition and in Partition III". Read together, a call instruction whose method is abstract is not valid CIL. §III.3.19 lists "the method is not abstract" among the things verification checks. That does not settle the verdict by itself: §III.1.8 says that "The verifiability section of each operation description specifies requirements both for correct CIL generation and for verification", and item (e) does not say which of the two it is. The augments document amends the first paragraph of §II.15.2 for static methods of interfaces; the rule written so far covers no such method.

**Working choice.** A call instruction whose method is abstract is invalid.

**Clauses.** [`call_not_abstract`](rules/call.md)

**About.** §III.1.8, paragraph 5, sentence 1; §II.15.2, the sentence beginning "Abstract virtual methods"; §II.3, the sentence beginning "Note that even if a program follows the syntax"; §III.3.19, Verifiability, item (e)

## F-018

*conflict*

§II.13.3 says that "The callvirt instruction shall not be used with unboxed value types (see Partition I), but it can be used on boxed value types." §III.2.1 says that "Normally the callvirt instruction is not valid on value types." Yet the description of callvirt itself has the note "For calls to methods on value types, the this pointer may be a managed pointer, not an instance reference". That passage is a note, and so informative. But Table II.2, in §II.13.3 itself, gives "managed pointer to value type" as the type of this for callvirt on an instance method of a value type, boxed or unboxed. So Partition II does not say plainly what it is for callvirt to be used with an unboxed value type: that the method belongs to a value type, or that obj is a managed pointer to one.

**Working choice.** The rule for callvirt has no condition about value types. It accepts a call whose obj is verifier-assignable-to the this type of the method's signature, and for a method of a value type that this type is a managed pointer to the value type.

**Clauses.** [`callvirt_this`](rules/callvirt.md)

**About.** §II.13.3, paragraph 1, last sentence; §II.13.3, Table II.2, the row for callvirt; §III.2.1, Description, the sentence "Normally the callvirt instruction is not valid on value types."; §III.4.2, Description, the note on calls to methods on value types; §I.4.2, the sentence "Unless text is identified as being informative, it is normative."

## F-019

*conflict*

The description of callvirt says that "callvirt can be used to call both virtual and instance methods", and sends the reader to §I.12.4.1.3 for how the method is found. That section says: "The method token shall refer to a virtual method on a class that is a direct ancestor of the class of the first argument." Read alone, it forbids callvirt on a method that is not virtual, and on a method of an interface, which is no ancestor of a class.

**Working choice.** §III.4.2 is followed: the method need not be virtual. That the method belongs to a type the first argument's type derives from or implements is left to the condition on the type of obj.

**Clauses.** [`callvirt_token`](rules/callvirt.md), [`constrained_method`](rules/constrained.md)

**About.** §I.12.4.1.3, paragraph 1, sentence 3; §III.4.2, Description, paragraph 1, sentence 3

## F-020

*conflict*

The description of endfilter says that "it is not valid to execute a ret or leave instruction within a filter block", and that of endfinally that it is not valid "to execute a ret or leave instruction within a finally (or fault) block". Yet source rule 1 of §I.12.4.2.8.2.8 allows a leave whose source is within a filter, fault handler or finally handler, if its target is within the same one. §I.12.4.2.8.2 says that an instruction its rules allow "shall still follow all other validity rules". Read together, no leave within such a region is valid, and source rule 1 never allows one.

**Working choice.** The rule written so far follows source rule 1 alone: it accepts a leave within a filter, fault handler or finally handler whose target is within the same one. That accepts what the descriptions of endfilter and endfinally call not valid, and it is listed as an open point against the rule.

**Clauses.** [`leave_src_handler`](rules/leave.md)

**About.** §III.3.34, Description, the sentence beginning "In particular"; §III.3.35, Description, the sentence beginning "In particular"; §I.12.4.2.8.2.8, source, rule 1; §I.12.4.2.8.2, the sentence in parentheses beginning "Obviously"

## Open choices recorded on clauses

Each of these clauses makes a choice the sources do not make, and records it on the clause with the question it raises. Each is also listed under a finding above. A clause that applies the adopted convention C-2 says so. The clauses that apply C-1 are those listed under finding F-001, and do not yet name it; see [conventions](../conventions.md). The others are single choices.

- [`ldloc_init`](rules/ldloc.md): The standard lets a CLI accept a method without localsinit if it performs definite-assignment analysis, and does not define that analysis. This reading performs none. Should it?
- [`add_tracked`](rules/add.md): Convention C-2 is applied: Table III.2 has no row or column for a user-defined value type or a typed reference on the stack, and the sources do not say whether an arithmetic instruction with such an operand is invalid or only unverifiable. This reading treats it as invalid, like a cell marked ✗. Finding F-007. Is that right?
- [`call_token`](rules/call.md): Item (a) stands in the Verifiability paragraph, which states requirements of correct CIL as well as conditions of verification, and does not say which this is. This reading makes it a requirement of correct CIL, because the Description defines call only for a token that names a method. Finding F-009. Is that right?
- [`call_not_abstract`](rules/call.md): Item (e) stands in the Verifiability paragraph, which states requirements of correct CIL as well as conditions of verification, and does not say which this is. This reading makes it a requirement of correct CIL, because §II.15.2 says that an abstract virtual method shall be called only with callvirt. Finding F-017. Is that right?
- [`volatile_repeat`](rules/volatile.md): Convention C-2 is applied: the sources do not say what a prefix that appears twice on one instruction means, so it is invalid. Finding F-003. Should a repeated prefix be accepted?
