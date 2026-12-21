# Findings

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

A finding is a place where the sources the project admits are silent, ambiguous or in conflict. Each gives the working choice the rules use meanwhile, and every other reading the sources allow, with what that reading would change. A working choice may apply a [convention](../conventions.md), a choice adopted for a whole class of findings. A ruling is the maintainer's decision on one finding, and gives the reading chosen. **Clauses** lists the clauses that cite the finding, a clause being one named condition or step of a rule; where there are none, the entry says why.

## F-002

**Kind.** conflict

**About.** §III.2.6, Description, paragraph 2; §III.2.6, Correctness and Verifiability; §III.2.5, Correctness and Verifiability; §III.2, paragraph 1

For volatile., the Description says the prefix "shall immediately precede" one of the listed instructions, while the Correctness and Verifiability paragraph says it "should be followed immediately by one of the instructions listed above". The same paragraph for unaligned. says "shall".

**Working choice.** Read "should" as "shall": volatile. before an instruction that is not in the list is invalid, as §III.2, paragraph 1, says of every prefix.

**Other readings.**

- "Should" is a recommendation: volatile. before an instruction that is not in the list is not rejected on this ground. Against this reading, the Description's "shall immediately precede" and §III.2, paragraph 1, still stand: the reading has to give the Correctness and Verifiability paragraph priority over both. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`prefixes.permitted.volatile`](groups/prefixes.md#prefixes.permitted.volatile)

## F-003

**Kind.** ambiguous

**About.** §III.2, paragraph 1; §III.2.6, Description, paragraph 2; §III.1.7.1, paragraph 4

The standard never says whether the same prefix may appear twice on one instruction (volatile. volatile. ldind.i4). Two places lean towards forbidding it: §III.2 says a prefix must be immediately followed "by one of the instructions it is permitted to precede", and §III.2.6 names only unaligned. as a prefix that volatile. may be combined with. One place leaves room for it: §III.1.7.1 treats an instruction and its prefixes as one instruction.

**Working choice.** A repeated prefix is invalid. This applies convention [C-2](../conventions.md).

**Other readings.**

- A repeated prefix is accepted: the instruction with its prefixes is still one instruction, and repeating volatile. changes nothing. This reading does not say what two constrained. prefixes with different type tokens would mean; that part of it is left open. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`prefixes.once.volatile`](groups/prefixes.md#prefixes.once.volatile), [`prefixes.once.constrained`](groups/prefixes.md#prefixes.once.constrained)

## F-026

**Kind.** silent

**About.** §III.2.6, Description, paragraph 2, sentence 1; §III.2, paragraph 1

The standard says of one pair of prefixes that they may stand together: "The unaligned. and volatile. prefixes can be combined in either order." It does not say whether any other two prefixes may stand on one instruction, or in which order.

**Working choice.** Two different prefixes on one instruction are invalid unless the standard says that they can be combined. This applies convention [C-2](../conventions.md).

**Other readings.**

- Two different prefixes may stand together, in any order, wherever each alone is permitted on the instruction. Among the instructions written so far, none may carry two different prefixes even so: volatile. is permitted only on ldind, and constrained. only on callvirt. The effect is for instructions yet to be written. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`prefixes.together`](groups/prefixes.md#prefixes.together)

## F-012

**Kind.** conflict

**About.** §III.2.6, Stack Transition; §III.2.6, Description, paragraph 2, last sentence

The stack transition of volatile. shows an addr on the stack before and after. The Description also allows the prefix on ldsfld and stsfld, which take no address from the stack.

**Working choice.** The diagram is read as saying that the prefix itself leaves the stack unchanged, whatever the instruction that follows takes from it.

**Other readings.**

- The diagram is a condition: the instruction that follows must take an address from the stack. volatile. on ldsfld or stsfld then fails that condition. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** None yet. While volatile. may precede only the instructions the standard lists (the working choice of finding F-002), this finding bears on ldsfld and stsfld only, and no rule for either is written yet. No reading of it changes what is accepted for an instruction that takes an address.

## F-001

**Kind.** ambiguous

**About.** §III.3.19, Correctness; §III.4.2, Correctness; §I.12.4.1.4, item 1; §I.12.3.2.1, the item beginning "When a method is called"; §III.1.6, Table III.9 (informative); Augments, Implict argument coercion rules, “Implict argument coercion rules”, amending §III.1.6

The standard does not say when an argument of the wrong type makes a call invalid and when it makes it only unverifiable. The Correctness paragraph of call asks for "the correct number and type of arguments", and that of callvirt that "the values on the stack correspond to the types of the parameters of the method being called". Neither says at which level of type it is stated, or by what relation. Both add that correct CIL "also allows a native int to be passed as a byref (&)", which can be read as saying that correct CIL allows the argument types that verified CIL allows and that one more. Two places in Partition I do name a kind of type: §I.12.4.1.4 says that "For methods on objects (including boxed value types), the this pointer is of type O (object reference)", and §I.12.3.2.1 says that an unmanaged pointer may match a parameter that requires a managed pointer, and that "The reverse, however, is not permitted". The rules written so far state neither of these two requirements. Table III.9, in §III.1.6, would settle the matter for call, but it is informative. The augments document casts doubt on that section as a whole: "Implicit argument coercion as defined in section III.1.6 does not match with existing practice in CLR runtimes." It then gives one example, introduced by "Notably", and no replacement wording. So it gives nothing that can be applied, and it does not make the table normative.

**Working choice.** A this pointer or an argument that is not verifier-assignable-to what the method's signature asks for makes the call unverifiable. The requirements on type that the Correctness paragraphs state in general words have no clause of their own, so such a call is reported as unverifiable even where the other reading of those paragraphs would make it invalid. This applies convention [C-1](../conventions.md).

**Other readings.**

- The Correctness paragraphs state a condition of validity: correct CIL allows the argument types that verified CIL allows, and a native int passed as a byref. Any other argument that is not verifier-assignable-to its parameter makes the call invalid. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`call.this`](rules/call.md#call.this), [`call.args`](rules/call.md#call.args), [`callvirt.this`](rules/callvirt.md#callvirt.this), [`callvirt.calls.args`](rules/callvirt.md#callvirt.calls.args), [`constrained.calls.args`](rules/constrained.md#constrained.calls.args)

## F-023

**Kind.** conflict

**About.** §III.1.8.1.2.1, paragraph after the table, sentences 1 and 2

The standard says that "A method can be defined as returning a managed pointer, but calls upon such methods are not verifiable." The next sentence says that "When returning byrefs, verification is done at the return site, not at the call site." If verification is done at the return site and not at the call site, it is not clear what makes the call unverifiable.

**Working choice.** The first sentence after the table in §III.1.8.1.2.1 governs: a call to a method that returns a managed pointer is unverifiable.

**Other readings.**

- The second sentence governs: nothing is checked at the call site, so the call is not rejected on this ground, and the returned pointer is checked where the called method returns it. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`call.calls.noByrefReturn`](rules/call.md#call.calls.noByrefReturn), [`callvirt.calls.noByrefReturn`](rules/callvirt.md#callvirt.calls.noByrefReturn), [`constrained.calls.noByrefReturn`](rules/constrained.md#constrained.calls.noByrefReturn)

## F-019

**Kind.** conflict

**About.** §I.12.4.1.3, paragraph 1, sentence 3; §III.4.2, Description, paragraph 1, sentence 3

The description of callvirt says that "callvirt can be used to call both virtual and instance methods", and sends the reader to §I.12.4.1.3 for how the method is found. That section says: "The method token shall refer to a virtual method on a class that is a direct ancestor of the class of the first argument." Read alone, it forbids callvirt on a method that is not virtual, and on a method of an interface, which is no ancestor of a class.

**Working choice.** §III.4.2 is followed: the method need not be virtual. Whether the method belongs to a type that the first argument's type derives from or implements is left to the condition on the type of obj.

**Other readings.**

- §I.12.4.1.3 governs: the method must be a virtual method of a class that is a direct ancestor of the class of obj. A callvirt on a method that is not virtual, or on a method of an interface, is then invalid. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`callvirt.calls.method`](rules/callvirt.md#callvirt.calls.method), [`constrained.calls.method`](rules/constrained.md#constrained.calls.method)

## F-006

**Kind.** ambiguous

**About.** §III.3.43, Verifiability, sentence 1; §III.1.8.1.1, paragraph 2 and the rationale after it

A verifiable method "shall have the localsinit bit set". Yet the rationale says a CLI may accept a method without it, by definite-assignment analysis, and the standard does not define that analysis. So whether a load from a local variable in a method without localsinit is verifiable depends on an analysis the standard leaves to the implementation.

**Working choice.** No definite-assignment analysis is made. Without localsinit, ldloc is unverifiable.

**Other readings.**

- Definite-assignment analysis is made. Without localsinit, ldloc is verifiable where the analysis shows that the local variable was assigned on every path to the load. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`ldloc.init`](rules/ldloc.md#ldloc.init)

## F-021

**Kind.** ambiguous

**About.** §III.3.63, Description, paragraph 1, sentence 2; §III.3.63, Verifiability; §III.1.8, paragraph 5

The Description of stloc says that "The type of value shall match the type of the local variable as specified in the current method’s locals signature." It does not say what it is for two types to match, or whether a mismatch makes the instruction invalid. The Verifiability paragraph states a condition of its own, with verifier-assignable-to.

**Working choice.** "Shall match" creates no condition of validity. The only condition on the type of value is the one in the Verifiability paragraph, and a value that fails it makes the instruction unverifiable. This applies convention [C-1](../conventions.md).

**Other readings.**

- "Shall match" is a condition of validity, and a type matches the type of the local variable at least wherever it is verifier-assignable-to it. A value whose type does not match, in a sense of match that the standard leaves undefined, makes the instruction invalid. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*
- "Shall match" is a condition of validity, and match is narrower than verifier-assignable-to: for example, the two types must be the same. A value whose type is verifier-assignable-to the type of the local variable without matching it then makes the instruction invalid, where the working choice accepts it. Against this reading, §III.1.8 says that verification tests the requirements for correct CIL as well, and the Verifiability paragraph of stloc tests only verifier-assignable-to. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`stloc.assignable`](rules/stloc.md#stloc.assignable)

## F-007

**Kind.** silent

**About.** §III.1.5, paragraph 1 and Table III.2; §I.12.1, the sentence beginning "User-defined value types can appear"; §I.8.2.1.1, the paragraph on System.TypedReference, sentence 2; Augments, Ref Fields, “I.8.2.1.1 Managed pointers and related types”, amending §I.8.2.1.1

The operand type tables have rows and columns for six types. Neither a user-defined value type nor a typed reference on the stack has a row or column. §I.12.1 says of user-defined value types that "the only built-in operations on them are those that compute their address and copy them between the stack and memory", which leaves arithmetic out. But no place says whether an arithmetic instruction applied to such an operand is invalid or only unverifiable. Of a typed reference §I.8.2.1.1 says that "Typed references have the same restrictions as byrefs", and the augments document, under "Ref Fields", rewords that sentence to call them byref-like types. Neither passage says what arithmetic on a typed reference is.

**Working choice.** An operand whose type has no row or column in the table makes the instruction invalid, like a cell marked ✗. This applies convention [C-2](../conventions.md).

**Other readings.**

- Such an operand makes the instruction unverifiable, and not invalid: the tables mark what is invalid, and they do not mark this. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`add.tracked`](rules/add.md#add.tracked)

## F-009

**Kind.** ambiguous

**About.** §III.1.8, paragraph 5, sentence 1; §III.3.19, Verifiability, item (a); §III.3.19, Description, paragraph 1; §III.4.2, Correctness, sentence 1

Under Verifiability, call lists "method refers to a valid methodref, methoddef, or methodspec token" among the things verification checks. §III.1.8 says that "The verifiability section of each operation description specifies requirements both for correct CIL generation and for verification", and item (a) does not say which of the two it is. The Description defines call only for a token that names a method, so it gives no meaning to a call whose token names none. For callvirt the standard differs. Its Correctness paragraph says that correct CIL "ensures that the destination method exists", so for callvirt a bad token is plainly invalid.

**Working choice.** A token that does not refer to a method makes the call invalid.

**Other readings.**

- Item (a) is a condition of verification, as its place in the list says: a token that does not refer to a method makes the call unverifiable, and not invalid. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`call.token`](rules/call.md#call.token)

## F-017

**Kind.** ambiguous

**About.** §III.1.8, paragraph 5, sentence 1; §II.15.2, the sentence beginning "Abstract virtual methods"; §II.3, the sentence beginning "Note that even if a program follows the syntax"; §III.3.19, Verifiability, item (e)

Partition II says that "Abstract virtual methods (which shall only be defined in abstract classes or interfaces) shall be called only with a callvirt instruction", and that "valid code shall adhere to restrictions presented in this Partition and in Partition III". Read together, the two say that a call instruction whose method is abstract is not valid CIL. §III.3.19 lists "the method is not abstract" among the things verification checks. That does not settle the verdict by itself: §III.1.8 says that "The verifiability section of each operation description specifies requirements both for correct CIL generation and for verification", and item (e) does not say which of the two it is. The augments document amends the first paragraph of §II.15.2 for static methods of interfaces; the rule written so far covers no such method.

**Working choice.** A call instruction whose method is abstract is invalid.

**Other readings.**

- Item (e) is a condition of verification, as its place in the list says: a call to an abstract method is unverifiable, and not invalid. Against this reading, the two sentences of Partition II quoted above make such a call invalid whichever list item (e) stands in. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`call.notAbstract`](rules/call.md#call.notAbstract)

## F-018

**Kind.** conflict

**About.** §II.13.3, paragraph 1, last sentence; §II.13.3, Table II.2, the row for callvirt; §III.2.1, Description, the sentence "Normally the callvirt instruction is not valid on value types."; §III.4.2, Description, the note on calls to methods on value types; §I.8.6.1.5, the item on the type of the this pointer; §II.13.3, paragraph 2; §I.4.2, the sentence "Unless text is identified as being informative, it is normative."

§II.13.3 says that "The callvirt instruction shall not be used with unboxed value types (see Partition I), but it can be used on boxed value types." §III.2.1 says that "Normally the callvirt instruction is not valid on value types." Yet the description of callvirt itself has the note "For calls to methods on value types, the this pointer may be a managed pointer, not an instance reference". That passage is a note, and so informative. But Table II.2, in §II.13.3 itself, gives "managed pointer to value type" as the type of this for callvirt on an instance method of a value type, boxed or unboxed. So Partition II does not say plainly what it is for callvirt to be used with an unboxed value type: that the method belongs to a value type, or that obj is a managed pointer to one.

**Working choice.** The rule for callvirt has no condition about value types. It accepts a call whose obj is verifier-assignable-to the this type of the method's signature, which the rule is given. §I.8.6.1.5 says what that type is for a method of a value type T whose signature does not state it: a managed pointer to T if the method is not virtual, and boxed T if it is. What the body of such a method is coded to expect is a separate matter. §II.13.3 says that it is a managed pointer to the unboxed value type, and that the CLI converts a boxed value type to such a pointer when it is passed as this to a virtual method that the value type implements.

**Other readings.**

- §II.13.3 governs: a callvirt whose obj is a managed pointer to a value type, or whose method belongs to a value type, is invalid. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`callvirt.this`](rules/callvirt.md#callvirt.this)

## F-004

**Kind.** silent

**About.** §III.3.46, Verifiability; §III.1.8, whole section; §I.12.4.2.8.2, the sentence beginning "If all rules are satisfied"

The Verifiability paragraph of leave says only "See §III.1.8 for details", and §III.1.8 does not mention leave. The conditions on leave are in §I.12.4.2.8.2.8. The subclause above it, §I.12.4.2.8.2, says that an instruction which satisfies all such rules is valid with respect to exception handling.

**Working choice.** Every condition of §I.12.4.2.8.2.8 is a validity condition; leave has no further verifiability condition.

**Other readings.**

- The conditions of §I.12.4.2.8.2.8 are what the Verifiability paragraph of leave refers to: a leave that fails one is unverifiable, and not invalid. Against this reading, §I.12.4.2.8.2 states its rules as rules of validity, and the reference to §III.1.8 gives no ground to set that aside. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`leave.srcSealed`](rules/leave.md#leave.srcSealed), [`leave.srcProtected`](rules/leave.md#leave.srcProtected), [`leave.srcCatch`](rules/leave.md#leave.srcCatch), [`leave.tgtHandler`](rules/leave.md#leave.tgtHandler), [`leave.tgtProtected`](rules/leave.md#leave.tgtProtected)

## F-005

**Kind.** ambiguous

**About.** §I.12.4.2.8.2.8, source, rules 2 and 3

The phrase "the first instruction of a disjoint protected block" does not say what the block is disjoint from. In source rule 2 of §I.12.4.2.8.2.8, the block is presumably disjoint from the protected block that contains the source, the leave instruction. In source rule 3 the source is in a handler, and the candidates are that handler, its associated protected block, or the whole exception entry. §I.12.4.2.7 defines "disjoint" for pairs of exception entries, not for pairs of blocks. The candidates give different results only for a protected block that overlaps the handler, or its associated protected block, without lying within it. §I.12.4.2.7 allows no such block. By its rules for pairs of exception entries, a protected block that shares an address with one of those two regions lies within it, or is the associated protected block itself, or encloses the whole entry. In the first two cases the target is within the handler or within the associated protected block, which rule 3 allows in any case; in the third no candidate calls the block disjoint. So the candidates agree on every exception table that §I.12.4.2.7 allows. That is argued here; it is not a theorem of the library. The rule takes the exception table as given and does not check it against §I.12.4.2.7, so on a table that subclause forbids the candidates can differ.

**Working choice.** The protected block in that phrase is disjoint from the block that contains the source: in rule 2 the protected block that contains it, and in rule 3 the handler that contains it. Two blocks are disjoint when they share no address.

**Other readings.**

- In rule 3 the block is disjoint from the handler's associated protected block. On a table that §I.12.4.2.7 forbids, a leave from the handler to the first instruction of a protected block that overlaps the handler, starts before it and shares no address with the associated protected block is then accepted. *Effect: it accepts something the working choice rejects.*
- In rule 3 the block is disjoint from the handler's associated protected block; this is the reading above, with its other effect. On a table that §I.12.4.2.7 forbids, a leave from the handler to the first instruction of a protected block that overlaps the associated protected block, starts before it and shares no address with the handler is then rejected. *Effect: it rejects something the working choice accepts.*
- In rule 3 the block is disjoint from the whole exception entry: from the handler and from its associated protected block. On a table that §I.12.4.2.7 forbids, a leave from the handler to the first instruction of a protected block that overlaps the associated protected block, starts before it and shares no address with the handler is then rejected. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`leave.srcProtected`](rules/leave.md#leave.srcProtected), [`leave.srcCatch`](rules/leave.md#leave.srcCatch)

## F-010

**Kind.** conflict

**About.** §III.3.46, Description, paragraph 2; §I.12.4.2.8.2.8, source, rule 1, and the note after it

According to its description, leave "can be used to exit a try, filter, or catch block". Partition I disagrees. Its §I.12.4.2.8.2.8 says that if the source is within a filter the target shall be within the same filter. The note that follows says control "cannot be transferred out of a filter, fault handler, or finally handler via the leave(.s) instruction".

**Working choice.** Follow §I.12.4.2.8.2.8, which states the rule: leave cannot exit a filter.

**Other readings.**

- Follow the description of leave in Partition III: leave can exit a filter. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`leave.srcSealed`](rules/leave.md#leave.srcSealed)

## F-020

**Kind.** conflict

**About.** §III.3.34, Description, the sentence beginning "In particular"; §III.3.35, Description, the sentence beginning "In particular"; §I.12.4.2.8.2.8, source, rule 1; §I.12.4.2.8.2, the sentence in parentheses beginning "Obviously"

The description of endfilter says that "it is not valid to execute a ret or leave instruction within a filter block", and that of endfinally that it is not valid "to execute a ret or leave instruction within a finally (or fault) block". Yet source rule 1 of §I.12.4.2.8.2.8 allows a leave whose source is within a filter, fault handler or finally handler, if its target is within the same one. §I.12.4.2.8.2 says that an instruction its rules allow "shall still follow all other validity rules". Read together, these passages say that no leave within such a region is valid, even one that source rule 1 allows.

**Working choice.** The rule written so far follows source rule 1 alone: it accepts a leave within a filter, fault handler or finally handler whose target is within the same one. That accepts what the descriptions of endfilter and endfinally call not valid.

**Other readings.**

- The descriptions of endfilter and endfinally govern as well: a leave whose source is within a filter, a fault handler or a finally handler is invalid, wherever its target is. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`leave.srcSealed`](rules/leave.md#leave.srcSealed)

## F-011

**Kind.** ambiguous

**About.** §III.3.42, Description, paragraph 1; §III.3.62, Description, paragraph 1; §I.12.1.1.1, last paragraph; §I.8.7, the definitions of reduced type and verification type

The description of ldind gives addr as "an unmanaged pointer, native int, or managed pointer, &", as if an unmanaged pointer and a native int were different stack types. The description of stind gives it as "an unmanaged pointer, type native int, or managed pointer, type &". §I.12.1.1.1 says of the unmanaged pointer types of the metadata that "these types are translated into type native unsigned int for use by the VES", and §I.8.7 gives native unsigned int the reduced type native int, which is also its verification type.

**Working choice.** An unmanaged pointer on the stack has type native int, as stind says and as §I.12.1.1.1 and §I.8.7 together imply. ldind accepts as an address a managed pointer or a native int.

**Other readings.**

- An unmanaged pointer is a stack type of its own, distinct from native int, and ldind accepts an address of that type as correct CIL. This reading has only the punctuation of the description of ldind for it; §I.12.1.1.1 and §I.8.7 are against it. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`ldind.address`](rules/ldind.md#ldind.address)

## F-022

**Kind.** ambiguous

**About.** §III.3.42, Description, paragraph 1; §III.1.8, paragraph 5

The Description of ldind says what addr is. It is not a Correctness paragraph, and the standard does not say whether an addr of another type, such as an object reference, makes the instruction invalid or only unverifiable.

**Working choice.** An addr that is neither a managed pointer nor a native int makes the instruction invalid: the Description names the types, among those tracked by the CLI, that the operand must have. This applies convention [C-1](../conventions.md).

**Other readings.**

- Only the Correctness paragraph states conditions of validity. An addr of another type makes the instruction unverifiable, by the Verifiability paragraph, and not invalid. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`ldind.address`](rules/ldind.md#ldind.address)

## F-027

**Kind.** ambiguous

**About.** §III.3.42, Correctness, sentence 1; §III.3.42, Verifiability, paragraph 2; §III.1.8, paragraph 5

The Correctness paragraph of ldind asks that the instruction be used "in a manner consistent with the type of the pointer". It does not say at which level of type that is stated, or by what relation. The Verifiability paragraph names a relation, assignable-to, but for verification only.

**Working choice.** A pointer to a type that is not assignable-to the type the instruction names makes ldind unverifiable. The requirement of the Correctness paragraph has no clause of its own, so such an ldind is reported as unverifiable even where another reading would call it invalid. This applies convention [C-1](../conventions.md).

**Other readings.**

- The Correctness sentence is a condition of validity, over a relation on types that the standard does not name, and which holds at least wherever the type pointed to is assignable-to the type the instruction names: an ldind through a pointer whose type fails it is invalid. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*
- The Correctness sentence is a condition of validity, over a relation narrower than assignable-to: for example, the type pointed to must be the type the instruction names. An ldind through a pointer to a type that is assignable-to the type the instruction names, without being consistent with it in that sense, is then invalid, where the working choice accepts it. Against this reading, §III.1.8 says that verification tests the requirements for correct CIL as well, and the Verifiability paragraph of ldind tests only assignable-to. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`ldind.assignable`](rules/ldind.md#ldind.assignable)

## F-013

**Kind.** ambiguous

**About.** §III.2.1, Verifiability, sentences 2 and 3; §III.1.8.1.2.3, rules 6 and 7

For constrained. callvirt the standard says that the rules of callvirt apply "after the ptr transformation as described above", and that "This is equivalent to requiring that a boxed thisType must be a subclass of the class which method belongs to." "Subclass" is not one of the standard's type relations. Read literally, it leaves out a method that belongs to an interface thisType implements.

**Working choice.** "Subclass of" is read as verifier-assignable-to. Under that relation a boxed type is verifier-assignable-to its base class and to the interfaces it implements.

**Other readings.**

- "Subclass" is read literally: boxed thisType must derive from the class the method belongs to. A call to a method of an interface that thisType implements is then unverifiable. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`constrained.this`](rules/constrained.md#constrained.this)

## F-024

**Kind.** ambiguous

**About.** §III.2.1, Verifiability, sentence 1; §III.2.1, Description, sentence 2; §I.8.7.2, the definition of pointer-element-compatible-with; §I.8.7, the definition of verification type

The standard asks that ptr be "a managed pointer (&) to thisType". It does not say whether the type ptr points to must be the same type as thisType, or whether the type of ptr need only be related to the type managed pointer to thisType by the standard's relation between managed pointer types, pointer-element-compatible-with (§I.8.7.2).

**Working choice.** The type ptr points to must be the same type as thisType.

**Other readings.**

- The type of ptr need only be pointer-element-compatible-with the type managed pointer to thisType. §I.8.7.2 defines that relation between the two pointer types: they have the same verification type. By the definition of verification type in §I.8.7, that is so when the type ptr points to and thisType have the same verification type, as int32 and unsigned int32 have. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`constrained.ptrType`](rules/constrained.md#constrained.ptrType)

## F-025

**Kind.** ambiguous

**About.** §III.2.1, Description, sentence 2; §III.2.1, Verifiability, sentence 1

The Description says that "The type of ptr must be a managed pointer (&) to thisType." The Verifiability paragraph says nearly the same. The standard does not say whether a ptr that is not a managed pointer at all makes the instruction invalid or only unverifiable.

**Working choice.** A ptr that is not a managed pointer makes the instruction invalid: the Description names the type, among those tracked by the CLI, that the operand must have. A managed pointer to another type makes it unverifiable. This applies convention [C-1](../conventions.md).

**Other readings.**

- Both conditions are conditions of verification only. A ptr that is not a managed pointer makes the instruction unverifiable, and not invalid. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`constrained.ptrByref`](rules/constrained.md#constrained.ptrByref)

## F-014

**Kind.** conflict

**About.** Augments, Backward branch constraints, “Backward branch constraints”, amending §III.1.7.5; §III.1.7.5, whole section

The augments document says that “Section "II.1.7.5 Backward branch constraints" is deleted”. The section with that title is §III.1.7.5, not a section of Partition II.

**Working choice.** Read as §III.1.7.5: that section is deleted.

**Other readings.**

- Read as printed: the text deletes a section of Partition II that does not exist, and §III.1.7.5 stands. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** None yet. §III.1.7.5 bears on the verification of a method as a whole. The rule for that is not yet written, and none of the rules written so far cites the section.

## F-015

**Kind.** conflict

**About.** Augments, Unsigned data conversion with overflow detection, “III.3.19, conv.ovf.to type.un (page 354)”, amending §III.3.29; §III.3.29, whole section; §III.3.19, whole section

A heading of the augments document reads "III.3.19, conv.ovf.to type.un (page 354)". §III.3.19 is call. Both the instruction the heading names and the page it gives are those of §III.3.29, `conv.ovf.<to type>.un`.

**Working choice.** Read as §III.3.29. The text under the heading does not amend call.

**Other readings.**

- Read as printed: the text under the heading amends §III.3.19, call. What that would change in the rule for call has not been worked out: the text is about converting a value, and call converts none. The effect recorded is the nearest of the three, and is not established. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** None yet. No rule for `conv.ovf.<to type>.un` is written yet.

## F-016

**Kind.** conflict

**About.** Augments, Signatures, “3. Custom modifiers can go in more places than specified”; Augments, Signatures, “5. TypeSpecs can encode more than specified”; §II.23.2.12, whole section

Under "Signatures", items 3 and 5 of the augments document refer to "II.23.21.12" for the grammar of Type. The grammar of Type is §II.23.2.12.

**Working choice.** Read as §II.23.2.12.

**Other readings.**

- Read as printed: the reference names no section of the standard, and the two items say nothing about §II.23.2.12. No rule reads the signature grammars, so no verdict of a rule written so far would change. The effect recorded is the nearest of the three, and is not established. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** None yet. The signature grammars define metadata, which the checker takes as given. No rule cites them.

## F-008

**Kind.** conflict

**About.** §III.1.8.1.3, paragraph 2 ("the compatibility function defined in §III.1.8.1.2.2"); §III.1.8.1.2.3, whole section; §III.1.8.1.2, paragraph 1

The merge rules, and the introduction to the verification type system, cite §III.1.8.1.2.2 for the type compatibility rules. That subclause is about controlled-mutability managed pointers; the relation is defined in §III.1.8.1.2.3.

**Working choice.** Read both citations as §III.1.8.1.2.3.

**Other readings.**

- Read as printed: the merge uses what §III.1.8.1.2.2 defines. That subclause defines no compatibility function. It says only that a controlled-mutability managed pointer can be merged with a managed pointer of the same type. Rules 1 and 2 of the merge would then have no defined meaning. The merges the text defines would be that one and rule 3, which merges two object types to their closest common supertype. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** None yet. The merge of stack states where control-flow paths meet is not yet written, and none of the rules written so far uses it.

