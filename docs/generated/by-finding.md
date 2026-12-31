# Findings

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

A finding is a place where the sources the project admits are silent, ambiguous or in conflict. Each gives the working choice the rules use meanwhile, and every other reading the sources allow, with what that reading would change. A working choice may apply a [convention](../conventions.md), a choice adopted for a whole class of findings. A ruling is the maintainer's decision on one finding, and gives the reading chosen. **Clauses** lists the clauses that cite the finding, a clause being one named condition or step of a rule or of a judgment on a whole method; where there are none, the entry says why. **Shared definitions** lists the [shared definitions](definitions.md) whose statement depends on the finding.

## F-002

**Kind.** conflict

**About.** §III.2.6, Description, paragraph 2; §III.2.6, Correctness and Verifiability; §III.2.5, Correctness and Verifiability; §III.2, paragraph 1

For volatile., the Description says the prefix "shall immediately precede" one of the listed instructions, while the Correctness and Verifiability paragraph says it "should be followed immediately by one of the instructions listed above". The same paragraph for unaligned. says "shall".

**Working choice.** Read "should" as "shall": volatile. before an instruction that is not in the list is invalid, as §III.2, paragraph 1, says of every prefix.

**Other readings.**

- "Should" is a recommendation: volatile. before an instruction that is not in the list is not rejected on this ground. Against this reading, the Description's "shall immediately precede" and §III.2, paragraph 1, still stand: the reading has to give the Correctness and Verifiability paragraph priority over both. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`prefixes.permitted.volatile`](groups/prefixes.md#prefixes.permitted.volatile)

**Shared definitions.** [`Prefixes.MayPrecede`](definitions.md#Codicil.Prefixes.MayPrecede)

## F-003

**Kind.** ambiguous

**About.** §III.2, paragraph 1; §III.2.6, Description, paragraph 2; §III.1.7.1, paragraph 4

The standard never says whether the same prefix may appear twice on one instruction (volatile. volatile. ldind.i4). Two places lean towards forbidding it: §III.2 says a prefix must be immediately followed "by one of the instructions it is permitted to precede", and §III.2.6 names only unaligned. as a prefix that volatile. may be combined with. One place leaves room for it: §III.1.7.1 treats an instruction and its prefixes as one instruction.

**Working choice.** A repeated prefix is invalid. This applies convention [C-2](../conventions.md).

**Other readings.**

- A repeated prefix is accepted: the instruction with its prefixes is still one instruction, and repeating volatile. changes nothing. This reading does not say what two constrained. prefixes with different type tokens would mean; that part of it is left open. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`prefixes.once.constrained`](groups/prefixes.md#prefixes.once.constrained), [`prefixes.once.no`](groups/prefixes.md#prefixes.once.no), [`prefixes.once.readonly`](groups/prefixes.md#prefixes.once.readonly), [`prefixes.once.tail`](groups/prefixes.md#prefixes.once.tail), [`prefixes.once.unaligned`](groups/prefixes.md#prefixes.once.unaligned), [`prefixes.once.volatile`](groups/prefixes.md#prefixes.once.volatile)

**Shared definitions.** [`Prefixes.Together`](definitions.md#Codicil.Prefixes.Together)

## F-026

**Kind.** silent

**About.** §III.2.6, Description, paragraph 2, sentence 1; §III.2, paragraph 1; §III.2.1, Correctness, sentence 1 ("The constrained prefix will be immediately followed by a callvirt instruction."); §III.2.4, Description, sentence 1 ("The tail. prefix shall immediately precede a call, calli, or callvirt instruction.")

The standard says of one pair of prefixes that they may stand together: "The unaligned. and volatile. prefixes can be combined in either order." It does not say whether any other two prefixes may stand on one instruction, or in which order. Author 1 doubts that this is a case for the convention on silence: each prefix is said to stand "immediately" before its instruction, and read literally that word forbids every pair but the one the text allows, with no convention. The answer is the same.

**Working choice.** Two different prefixes on one instruction are invalid unless the standard says that they can be combined. This applies convention [C-2](../conventions.md).

**Other readings.**

- Two different prefixes may stand together, in any order, wherever each alone is permitted on the instruction. tail. constrained. call, of a static virtual method of an interface, is then accepted where its other conditions hold. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`prefixes.together`](groups/prefixes.md#prefixes.together)

**Shared definitions.** [`Prefixes.Together`](definitions.md#Codicil.Prefixes.Together)

## F-012

**Kind.** conflict

**About.** §III.2.6, Stack Transition; §III.2.6, Description, paragraph 2, last sentence

The stack transition of volatile. shows an addr on the stack before and after. The Description also allows the prefix on ldsfld and stsfld, which take no address from the stack.

**Working choice.** The diagram is read as saying that the prefix itself leaves the stack unchanged, whatever the instruction that follows takes from it.

**Other readings.**

- The diagram is a condition: the instruction that follows must take an address from the stack. volatile. on ldsfld or stsfld then fails that condition. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`prefixes.transparent`](groups/prefixes.md#prefixes.transparent)

## F-260

**Kind.** ambiguous

**About.** §III.2.2, Description, paragraph 1, sentence 2 ("The byte that follows the instruction code indicates which checks can optionally be skipped."); §III.2.2, Description, paragraph 2 ("The prefix can be used in the following circumstances:") and the three values after it; §III.2.2, Correctness ("Correct IL permits the prefix only on the instructions specified above.")

May the flags of no. be 0, which names no check? The two authors differ.

**Working choice.** No, on any instruction. The section lists the circumstances in which the prefix can be used, each a check with its instructions, and says that the values can be OR-ed. With 0 no circumstance is named, and so no instruction is "specified above". This is author 2's verdict. It rests on the text and on no convention.

**Other readings.**

- The byte 0 has a plain meaning, that no check is skipped, and is allowed. The instruction is then only unverifiable, as every instruction with no. is. This is author 1's reading. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`prefixes.flags`](groups/prefixes.md#prefixes.flags)

**Shared definitions.** [`Prefixes.record`](definitions.md#Codicil.Prefixes.record)

## F-261

**Kind.** silent

**About.** §III.2.2, the format table, which names typecheck, rangecheck and nullcheck; §III.2.2, Description, the paragraph after the three checks ("The byte values can be OR-ed")

The flags byte of no. names three checks, 0x01, 0x02 and 0x04. What does a byte with another bit set mean? Both authors raised this and answered alike.

**Working choice.** Nothing is defined for it, and it is invalid. This applies convention [C-2](../conventions.md).

**Other readings.**

- Bits other than the three are ignored. The instruction is then only unverifiable. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`prefixes.flags`](groups/prefixes.md#prefixes.flags)

**Shared definitions.** [`Prefixes.record`](definitions.md#Codicil.Prefixes.record)

## F-262

**Kind.** ambiguous

**About.** §III.2.2, Description, the three checks, each with its list of instructions; §III.2.2, Correctness ("Correct IL permits the prefix only on the instructions specified above.")

The section gives a list of instructions for each check that no. can name. May it name a check on an instruction that is on the list of another check only, as in no. typecheck callvirt? Both authors raised this and answered alike.

**Working choice.** No. Each check that the flags name is permitted on the instructions listed with that check.

**Other readings.**

- The three lists together name the instructions that the prefix may stand on, and any check may be named on any of them. The instruction is then only unverifiable. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`prefixes.permitted.no`](groups/prefixes.md#prefixes.permitted.no)

**Shared definitions.** [`Prefixes.MayPrecede`](definitions.md#Codicil.Prefixes.MayPrecede)

## F-263

**Kind.** ambiguous

**About.** §III.2.2, Description, the item 0x01 ("typecheck (castclass, unbox, ldelema, stelem, stelem)"); §III.2.2, Description, the items 0x02 and 0x04 ("stelem.*")

The list for typecheck names stelem twice, where the other two lists have "stelem.*". Is stelem.ref, the one stelem of the slice, on it? Both authors raised this and answered alike.

**Working choice.** No. The list names stelem, the instruction of §III.4.26 with a type token.

**Other readings.**

- The second stelem stands for stelem.*, as in the other two lists, and no. typecheck is permitted on stelem.ref. The instruction is then only unverifiable. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`prefixes.permitted.no`](groups/prefixes.md#prefixes.permitted.no)

**Shared definitions.** [`Prefixes.MayPrecede`](definitions.md#Codicil.Prefixes.MayPrecede)

## F-264

**Kind.** ambiguous

**About.** §III.2.3, Description, sentence 1 ("This prefix can only appear only immediately preceding the ldelema instruction and calls to the special Address method on arrays.")

Is a callvirt that names the Address method of an array one of the "calls" that readonly. may precede? Both authors raised this and answered alike.

**Working choice.** Yes. A callvirt that names the method is a call to it.

**Other readings.**

- Only the call instruction is meant, and readonly. callvirt is invalid. While a call of the Address method is unverifiable with or without the prefix (the working choice of finding F-023), this changes the verdict only. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`prefixes.permitted.readonly`](groups/prefixes.md#prefixes.permitted.readonly)

**Shared definitions.** [`Prefixes.MayPrecede`](definitions.md#Codicil.Prefixes.MayPrecede)

## F-265

**Kind.** ambiguous

**About.** §III.2.5, Description, paragraph 1, last sentence ("Code generators that do not restrict their output to a 32-bit word size (see Partition I and Partition II) shall use unaligned. if the alignment is not known at compile time to be 8-byte.")

The sentence follows two on initblk and cpblk. Does the duty it states bind the other instructions that unaligned. may precede? Author 2 raised this. Author 1's draft answers alike, without a finding.

**Working choice.** No. It is read with the sentence before it, on the default alignment of initblk and cpblk, which are not in the slice.

**Other readings.**

- It binds every instruction that takes an address. ldind, stind, stfld or ldobj without unaligned. is then not correct in code that is not restricted to a 32-bit word size, where the alignment is not known to be 8-byte. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`prefixes.transparent`](groups/prefixes.md#prefixes.transparent)

## F-266

**Kind.** ambiguous

**About.** §III.2.5, Description, paragraph 1, sentence 1 ("The unaligned. prefix specifies that addr (an unmanaged pointer (&), or native int) on the stack")

The sentence calls addr "an unmanaged pointer (&), or native int", and & is the sign of a managed pointer. Does it restrict the address that the prefixed instruction may take? Author 2 raised this. Author 1's draft answers alike, without a finding.

**Working choice.** No. The sentence says what the prefix warns of. Which addresses are allowed is for the instruction that follows.

**Other readings.**

- The word governs: with unaligned. the address is an unmanaged pointer or a native int, and a managed pointer is rejected, such as the address of an int32 local for ldind.i4. So is an object for stfld. *Effect: it rejects something the working choice accepts.*
- The sign governs: with unaligned. the address is a managed pointer or a native int. An object is then rejected for stfld, although §III.4.28 lets obj be "an O" and lets the prefix stand there. An unmanaged pointer that is kept as a type of its own is rejected too, but no instruction of this slice that unaligned. may precede is verifiable with one as its address in any case (§III.1.1.5.1). *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`prefixes.transparent`](groups/prefixes.md#prefixes.transparent)

## F-267

**Kind.** ambiguous

**About.** §III.2.1, Correctness, sentence 2 ("thisType shall be a valid typedef, typeref, or typespec metadata token."); Augments, Static Interface Methods, “III.2.1, constrained. - (prefix) invoke a member on a value of a variable type (page 316)”, amending §III.2.1

The amended text calls the operand of constrained. thisType before callvirt and implementorType before call, and asks that thisType be a valid token. Does it ask the same of implementorType? Author 2 raised this. Author 1's draft answers alike, without a finding.

**Working choice.** Yes. It is the same operand, and one that names no type is invalid before either instruction.

**Other readings.**

- Before call the operand is bound only by the condition of verification on implementorType. One that names no type then makes the call unverifiable. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`prefixes.thisType`](groups/prefixes.md#prefixes.thisType)

**Shared definitions.** [`Prefixes.record`](definitions.md#Codicil.Prefixes.record)

## F-001

**Kind.** ambiguous

**About.** §III.3.19, Correctness; §III.4.2, Correctness; §III.3.19, Description, the paragraph beginning "The arguments are passed as though by implicit starg (§III.3.61) instructions"; §III.4.2, Description, the paragraph beginning "The arguments are passed as though by implicit starg (§III.3.61) instructions"; §I.12.4.1.4, item 1; §I.12.3.2.1, the item beginning "When a method is called"; §III.1.8.1.2.1, paragraph 3 ("a value of null type is also permitted"); §III.1.6, paragraph 2, and Table III.9 (informative); Augments, Implict argument coercion rules, “Implict argument coercion rules”, amending §III.1.6

When does an argument, or a this pointer, of the wrong type make a call invalid, and when only unverifiable? The Correctness paragraph of call asks for "the correct number and type of arguments", and that of callvirt that "the values on the stack correspond to the types of the parameters of the method being called". Neither says by what relation. Both add that correct CIL "also allows a native int to be passed as a byref (&)", and both sections say that "The arguments are passed as though by implicit starg (§III.3.61) instructions". The Correctness paragraph of starg has the same sentence on a native int, and finding F-109 asks there what this one asks here. Two places in Partition I name a kind of type: §I.12.4.1.4 says that "For methods on objects (including boxed value types), the this pointer is of type O (object reference)", and §I.12.3.2.1 that an unmanaged pointer may match a parameter that requires a managed pointer, and that "The reverse, however, is not permitted". Table III.9, in §III.1.6, compares the kinds of the two types. It is informative, and the augments document says that "Implicit argument coercion as defined in section III.1.6 does not match with existing practice in CLR runtimes", with one example and no replacement wording. The two authors answered differently, and the third drafts gave a third answer.

**Working choice.** The sentences close the set of correct arguments, as the working choice of finding F-109 reads the one of starg. An argument, or a this pointer, is correct if it is verifier-assignable-to the type that the signature asks for, or if it is a native int or an unmanaged pointer and the signature asks for a managed pointer. The second is correct and unverifiable. Any other makes the call invalid. A null is allowed where a reference type is asked for (§III.1.8.1.2.1). This is author 1's answer. This applies convention [C-1](../conventions.md).

**Other readings.**

- The Correctness paragraphs state a requirement on types in general words only, and say of one case that it is correct. A this pointer or an argument that is not verifier-assignable-to what the signature asks for makes the call unverifiable, and never invalid. This was the working choice of this finding before the batch that wrote these rules. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*
- Author 2's: the call is invalid where the kinds of the two types do not fit, such as an int64 for an int32. Where they fit and the types are not related, it is unverifiable, such as an object of another class, or a native int for a managed pointer. The kinds are compared on the intermediate types of the argument and the parameter. They are drawn from the columns of Table III.9: int32; native int, with the unmanaged pointers and the method pointers; managed pointer; and object reference. Any other type is a kind of its own. Two types of one kind fit. So do an int32 and a native int, either way, and a native int for a managed pointer, but not the reverse. The kinds are compared for every argument, also for one that is verifier-assignable-to its parameter. So this reading rejects a boxed generic parameter for a parameter whose type is its constraint, where the constraint is no type of objects: itself a generic parameter (finding F-040), or a type such as int8, if a constraint may be one (finding F-031). The working choice accepts it. *Effect: it rejects something the working choice accepts.*
- Table III.9 governs as printed. Every box of its row for a parameter of typed reference type is marked as invalid, so that a typed reference cannot be passed as an argument. Finding F-112 has the same question for starg. This reading also turns some rejections as invalid into rejections as unverifiable. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`call.calls.thisCorrect`](rules/call.md#call.calls.thisCorrect), [`call.calls.correct`](rules/call.md#call.calls.correct), [`callvirt.calls.thisCorrect`](rules/callvirt.md#callvirt.calls.thisCorrect), [`callvirt.calls.correct`](rules/callvirt.md#callvirt.calls.correct)

**Shared definitions.** [`Calls.ThisCorrect`](definitions.md#Codicil.Calls.ThisCorrect)

## F-009

**Kind.** ambiguous

**About.** §III.1.8, paragraph 5, sentence 1; §III.3.19, Verifiability, item (a); §III.3.19, Description, paragraph 1; §III.4.2, Correctness, sentence 1

Under Verifiability, call lists "method refers to a valid methodref, methoddef, or methodspec token" among the things verification checks. §III.1.8 says that "The verifiability section of each operation description specifies requirements both for correct CIL generation and for verification", and item (a) does not say which of the two it is. The Description defines call only for a token that names a method, so it gives no meaning to a call whose token names none. For callvirt the standard differs. Its Correctness paragraph says that correct CIL "ensures that the destination method exists", so for callvirt a bad token is plainly invalid.

**Working choice.** A token that does not refer to a method makes the call invalid.

**Other readings.**

- Item (a) is a condition of verification, as its place in the list says: a token that does not refer to a method makes the call unverifiable, and not invalid. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`call.calls.method`](rules/call.md#call.calls.method), [`callvirt.calls.method`](rules/callvirt.md#callvirt.calls.method)

## F-013

**Kind.** conflict

**About.** §III.2.1, Verifiability, sentences 2 and 3; §III.2.1, Description, the three cases of thisType; Augments, Static Interface Methods, “III.2.1, constrained. - (prefix) invoke a member on a value of a variable type (page 316)”, amending §III.2.1; §III.1.8.1.2.3, rules 6 and 7; §III.1.8.1.1, the paragraph "In the verification semantics" ("if the value type is Nullable<T> (Partition I.8.2.4), a value of type “boxed” T is introduced")

For constrained. callvirt the standard says: "In addition all the normal verification rules of the callvirt instruction apply after the ptr transformation as described above." The next sentence says: "This is equivalent to requiring that a boxed thisType must be a subclass of the class which method belongs to." The two sentences contradict each other. Take a value type that overrides a method of System.Object, or implements one of an interface, and a token that names that method by System.Object or by the interface. The transformation then leaves ptr as it is, a managed pointer to thisType. That is not verifier-assignable-to System.Object, to the interface or to boxed thisType, so the normal rules of callvirt reject the call. But boxed thisType derives from System.Object and implements the interface, and is what the second sentence asks about. For a generic parameter, verification cannot know which case of the transformation applies, so the first sentence gives no one type to test, and the second does. There are further questions. "Subclass" is not one of the standard's type relations. Read literally, it leaves out a method that belongs to an interface thisType implements. Nor does the text say what the boxed form is of a reference type or of Nullable<T>, or how a method that belongs to the value type itself is compared: for such a method nothing is boxed, and ptr "is passed unmodified as the ‘this’ pointer to a call of method implemented by thisType".

**Working choice.** "Subclass of" is read as verifier-assignable-to. Under that relation a boxed type is verifier-assignable-to its base class and to the interfaces it implements. A reference type is compared as it is, as box leaves it (ruling R-002 on finding F-033). Nullable<T> is compared as boxed T, as box makes it, but where the method belongs to Nullable<T> itself. The class that the method belongs to is compared in its boxed form where it is a value type, so that a method of the value type itself is accepted, virtual or not. Where the signature gives an explicit type for this, that type takes the place of the class. This is author 2's answer.

**Other readings.**

- "Subclass" is read literally: boxed thisType must derive from the class the method belongs to. A call to a method of an interface that thisType implements is then unverifiable. *Effect: it rejects something the working choice accepts.*
- Boxed thisType is compared with the type of the this pointer that the signature gives. For a method of the value type itself that is a managed pointer, so the call is unverifiable. This is author 1's reading for a method that is not virtual. *Effect: it rejects something the working choice accepts.*
- Boxed Nullable<T> is compared as it stands, with nothing said of T. This is author 1's draft. A method of an interface that T implements is then unverifiable. *Effect: it rejects something the working choice accepts.*
- The words "a boxed thisType" are said of a reference type too, which has no boxed form. constrained. callvirt of a reference type is then never verifiable. *Effect: it rejects something the working choice accepts.*
- The first of the two sentences governs, and the second is a gloss that does not hold in every case: the normal rules of callvirt are applied to ptr as the transformation leaves it. Where thisType is a value type that implements the method, ptr stays a managed pointer to thisType. For a method that the token names by System.Object or by an interface, that pointer is not verifier-assignable-to the class of the method, and the call is rejected; the working choice accepts it. For a generic parameter the reading names no one case of the transformation. The reading also accepts something that the working choice rejects: a method that thisType implements whose signature gives an explicit this of the type of ptr, since ptr is then compared with that type as it stands. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`callvirt.subclass`](rules/callvirt.md#callvirt.subclass)

**Shared definitions.** [`Callvirt.Compared`](definitions.md#Codicil.Callvirt.Compared)

## F-017

**Kind.** ambiguous

**About.** §III.1.8, paragraph 5, sentence 1; §II.15.2, the sentence beginning "Abstract virtual methods"; §II.3, the sentence beginning "Note that even if a program follows the syntax"; §III.3.19, Verifiability, item (e)

Partition II says that "Abstract virtual methods (which shall only be defined in abstract classes or interfaces) shall be called only with a callvirt instruction", and that "valid code shall adhere to restrictions presented in this Partition and in Partition III". Read together, the two say that a call instruction whose method is abstract is not valid CIL. §III.3.19 lists "the method is not abstract" among the things verification checks. That does not settle the verdict by itself: §III.1.8 says that "The verifiability section of each operation description specifies requirements both for correct CIL generation and for verification", and item (e) does not say which of the two it is. The augments document amends the first paragraph of §II.15.2 for static methods of interfaces. What becomes of this condition after constrained. is finding F-282.

**Working choice.** A call instruction whose method is abstract is invalid.

**Other readings.**

- Item (e) is a condition of verification, as its place in the list says: a call to an abstract method is unverifiable, and not invalid. Against this reading, the two sentences of Partition II quoted above make such a call invalid whichever list item (e) stands in. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`call.notAbstract`](rules/call.md#call.notAbstract)

## F-018

**Kind.** conflict

**About.** §II.13.3, paragraph 1, last sentence; §II.13.3, Table II.2, the row for callvirt; §III.2.1, Description, the sentence "Normally the callvirt instruction is not valid on value types."; §III.4.2, Description, the note on calls to methods on value types; §I.8.6.1.5, the item on the type of the this pointer; §II.13.3, paragraph 2; §I.12.1.6.2.4, the second item after paragraph 1, on a boxed instance, informative; §I.4.2, the sentence "Unless text is identified as being informative, it is normative."; §III.1.8.1.2.2, paragraph 2, item 1; §I.8.9.7, item 3; §I.12.4.1.3, paragraph 1, sentence 3; §III.2.1, Verifiability, the sentence on a boxed thisType

§II.13.3 says that "The callvirt instruction shall not be used with unboxed value types (see Partition I), but it can be used on boxed value types." §III.2.1 says that "Normally the callvirt instruction is not valid on value types." Yet the description of callvirt itself has the note "For calls to methods on value types, the this pointer may be a managed pointer, not an instance reference". That passage is a note, and so informative. But Table II.2, in §II.13.3 itself, gives "managed pointer to value type" as the type of this for callvirt on an instance method of a value type, boxed or unboxed. And §III.1.8.1.2.2 lists callvirt and constrained. callvirt separately, among the instructions that can take a controlled-mutability managed pointer "As the object parameter". The informative §I.12.1.6.2.4 has callvirt for a boxed instance where the method is one "inherited from a base class" or "on interfaces implemented by the value type". For a method introduced on the value type itself it says: "unbox the instance and call the method directly using the value type as the class of the method". So Partition II does not say plainly what it is for callvirt to be used with an unboxed value type: that the method belongs to a value type, or that obj is a managed pointer to one. If it is the first, the question reaches constrained. callvirt too. What is compared after constrained. is finding F-013. Its working choice, in the clause callvirt.subclass, accepts both constrained. S callvirt S::ToString() and constrained. S callvirt S::NonVirtual(), for a value type S.

**Working choice.** The rule for callvirt does not forbid a method that a value type declares, with constrained. or without it. Without the prefix it accepts a call whose obj is verifier-assignable-to the type of the this pointer that the method's signature gives; what is compared after constrained. is finding F-013. What that type is for a method of a value type is finding F-268: a managed pointer to the value type, under its working choice. What the body of such a method is coded to expect is a separate matter. §II.13.3 says that it is a managed pointer to the unboxed value type, and that the CLI converts a boxed value type to such a pointer when it is passed as this to a virtual method that the value type implements.

**Other readings.**

- obj decides. An unboxed receiver, which is a managed pointer to a value type S, is forbidden on a callvirt without a prefix, and such a callvirt is invalid. This follows §II.13.3, paragraph 1, and the sentence of §III.2.1 that begins with "Normally". The reading says nothing against constrained. S callvirt, which is the way that §III.2.1 gives for such a receiver. *Effect: it rejects something the working choice accepts.*
- The method decides. A callvirt is invalid wherever the type that declares the method of the token is a value type S: with a boxed S as obj, and after constrained. S alike. §I.12.4.1.3 asks for a method on "a class that is a direct ancestor of the class of the first argument". By §I.8.9.7, item 3, "A value type does not inherit; rather the base type specified in the class definition defines the base type of the boxed type", so S is no ancestor of boxed S. §II.13.3 allows callvirt on boxed value types only, and Table II.2 gives a managed pointer as this for every instance method that a value type declares. §III.2.1 asks that boxed thisType be a "subclass of the class which method belongs to", and boxed S is no subclass of S. After constrained. this reading rejects what the working choice of finding F-013 accepts for a method of S, virtual or not. *Effect: it rejects something the working choice accepts.*
- Author 2's: obj is always an object reference, whatever the signature gives for this, an explicit type included. A method of a value type is called with the boxed value, and a callvirt with a managed pointer as obj is invalid. This reading also accepts the boxed value, which the working choice rejects. It does not say what it asks after constrained., where the prefix leaves a managed pointer for a method that the value type implements. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`callvirt.nonVirtual`](rules/callvirt.md#callvirt.nonVirtual)

## F-019

**Kind.** conflict

**About.** §I.12.4.1.3, paragraph 1, sentence 3; §III.4.2, Description, paragraph 1, sentence 3; Augments, Static Interface Methods, “III.3.19, call - call a method (page 342)”, amending §III.3.19; §III.2.1, the assembly format table, the cell under Description; §III.2.1, Description, the sentence beginning "This last case", and the paragraph after it; §III.2.1, the rationale at the end of the section; Augments, Static Interface Methods, “III.2.1, constrained. - (prefix) invoke a member on a value of a variable type (page 316)”, amending §III.2.1; Augments, Default Interface Methods, “Proposed specification change”, amending §III.2.1; Augments, ByRefLike types in generics, “III.2.1”, amending §III.2.1

Shall the method that callvirt names be virtual? And shall it be so after constrained., even if not without the prefix? The description of callvirt says that "callvirt can be used to call both virtual and instance methods", and sends the reader to §I.12.4.1.3 for how the method is found. That section says: "The method token shall refer to a virtual method on a class that is a direct ancestor of the class of the first argument." Read alone, it forbids callvirt on a method that is not virtual, and on a method of an interface, which is no ancestor of a class. The augments document, in its edit of the second paragraph of the Description of call (§III.3.19), contrasts call with callvirt "for calling virtual instance methods". For constrained. callvirt, §III.2.1 has words in four places that suggest a virtual method. The table of the assembly format says "Call a virtual method on a type constrained to be type T". The Description speaks of "a call to a virtual function", and says that its last case "can only occur when method was defined on System.Object, System.ValueType, or System.Enum and not overridden by thisType". The rationale speaks of "calling virtual functions". The augments document gives the section a title that speaks of invoking "an instance or static method", and of loading a method pointer. It amends the sentence on the last case for default interface methods and byref-like types, and does not amend the other three places. No passage says in so many words that the method shall be virtual after the prefix.

**Working choice.** §III.4.2 is followed: the method need not be virtual, with constrained. or without it. Whether the method belongs to a type that the first argument's type derives from or implements is left to the condition on the type of obj, and after constrained. to the comparison of finding F-013.

**Other readings.**

- §I.12.4.1.3 governs: the method must be a virtual method of a class that is a direct ancestor of the class of obj. A callvirt on a method that is not virtual, or on a method of an interface, is then invalid. *Effect: it rejects something the working choice accepts.*
- After constrained. the method shall be virtual, though without the prefix it need not be: §III.2.1 gives the prefix a meaning for a call of a virtual method only. constrained. callvirt of a method that is not virtual is then invalid, whether thisType is a value type or a reference type. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`callvirt.nonVirtual`](rules/callvirt.md#callvirt.nonVirtual)

## F-023

**Kind.** conflict

**About.** §III.1.8.1.2.1, paragraph after the table, sentences 1 and 2; §III.2.3, Description, item 2; §II.14.2, the item on the Address method

The standard says that "A method can be defined as returning a managed pointer, but calls upon such methods are not verifiable." The next sentence says that "When returning byrefs, verification is done at the return site, not at the call site." If verification is done at the return site and not at the call site, it is not clear what makes the call unverifiable. The Address method of an array returns a managed pointer, and §III.2.3 says of a call of it after readonly. that "The verifier treats the result of the address-of operation as a controlled-mutability managed pointer". Is that call an exception? The two authors answered differently.

**Working choice.** The first sentence after the table in §III.1.8.1.2.1 governs: a call to a method that returns a managed pointer is unverifiable. It has no exception, and the Address method of an array falls under it, with readonly. or without. This is author 1's answer.

**Other readings.**

- The second sentence governs: nothing is checked at the call site, so the call is not rejected on this ground, and the returned pointer is checked where the called method returns it. *Effect: it accepts something the working choice rejects.*
- Author 2's: a call of the Address method of an array is excepted, with readonly. or without, since §III.2.3 says what the verifier does with its result. *Effect: it accepts something the working choice rejects.*
- Only a call of the Address method after readonly. is excepted, which is the one case that §III.2.3 speaks of. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`call.calls.byrefReturn`](rules/call.md#call.calls.byrefReturn), [`callvirt.calls.byrefReturn`](rules/callvirt.md#callvirt.calls.byrefReturn)

## F-024

**Kind.** ambiguous

**About.** §III.2.1, Verifiability, sentence 1; §III.2.1, Description, sentence 2; §I.8.7.2, the definition of pointer-element-compatible-with; §I.8.7, the definition of verification type

The standard asks that ptr be "a managed pointer (&) to thisType". It does not say whether the type ptr points to must be the same type as thisType, or whether the type of ptr need only be related to the type managed pointer to thisType by the standard's relation between managed pointer types, pointer-element-compatible-with (§I.8.7.2). Both authors answered alike, against the third draft.

**Working choice.** The type of ptr need only be pointer-element-compatible-with the type managed pointer to thisType. §I.8.7.2 defines that relation between the two pointer types: they have the same verification type. By the definition of verification type in §I.8.7, that is so when the type ptr points to and thisType have the same verification type, as int32 and unsigned int32 have.

**Other readings.**

- The type ptr points to must be the same type as thisType. This was the working choice of this finding before the batch that wrote these rules. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`callvirt.pointsTo`](rules/callvirt.md#callvirt.pointsTo)

## F-025

**Kind.** ambiguous

**About.** §III.2.1, Description, sentence 2; §III.2.1, Verifiability, sentence 1

The Description says that "The type of ptr must be a managed pointer (&) to thisType." The Verifiability paragraph says nearly the same. The standard does not say whether a ptr that is not a managed pointer at all makes the instruction invalid or only unverifiable.

**Working choice.** A ptr that is not a managed pointer makes the instruction invalid: the Description names the type, among those tracked by the CLI, that the operand must have. A managed pointer to another type makes it unverifiable. This applies convention [C-1](../conventions.md).

**Other readings.**

- Both conditions are conditions of verification only. A ptr that is not a managed pointer makes the instruction unverifiable, and not invalid. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`callvirt.pointer`](rules/callvirt.md#callvirt.pointer)

## F-268

**Kind.** conflict

**About.** §I.8.6.1.5, the item on the type of the this pointer, sub-items 1 to 4; §I.8.6.1.5, the note on a method that satisfies both a type's and an interface's method definition; §I.8.9.7, item 1, paragraphs 1 and 2; §I.12.1.6.2.4, paragraph 1, and the two items after it, informative; §I.12.4.1.4, item 1; §II.13.3, paragraphs 1 and 2, Table II.2 and the example after it; §II.15.2, the paragraph beginning "Instance methods are associated", items 1 to 3; §III.2.1, Description, the case "If thisType is a value type and thisType implements method"; §III.3.19, Description, special case 1, the note, and Verifiability, item (b)

What type shall the this pointer have, in a call of a virtual method through a reference that names a value type S as its class? For boxed S speak: §I.8.6.1.5, by which the type is "inferred as “boxed” T, if T is a value type and the method definition is virtual"; §I.8.9.7, by which virtual methods "receive an instance of the boxed type"; and the phrase of §III.3.19, "a non-final virtual method on an instance other than a boxed value type", which supposes that call can have one. For a managed pointer to S speak: the note in §I.8.6.1.5 itself ("the this pointer in the method signature for the type’s own method definition is a managed pointer &T"); the note in §III.3.19 ("for calls to methods on value types, the this pointer is a managed pointer, not an instance reference"); the first paragraph of §I.8.9.7, item 1 ("When a non-static method (i.e., an instance or virtual method) is called on the value type, its this pointer is a managed reference to the instance"); the informative §I.12.1.6.2.4 ("The metadata token used with the call instruction shall specify the value type itself as the class of the method", and for a boxed instance "unbox the instance and call the method directly using the value type as the class of the method"); §I.12.4.1.4 ("For methods on value types, the this pointer is provided as a byref parameter"); §II.13.3 ("instance and virtual methods of value types shall be coded to expect a managed pointer"), with Table II.2 and the example that calls System.Int32::ToString on the address of a local; and §III.2.1 ("ptr is passed unmodified as the ‘this’ pointer to a call of method implemented by thisType"). Both are allowed by §II.13.3 where it says "both instance and virtual methods of a boxed or unboxed value type can be called using the call instruction", and that "The CLI shall convert a boxed value type into a managed pointer to the unboxed value type when a boxed value type is passed as the this pointer to a virtual method whose implementation is provided by the unboxed value type". The authors answered differently. Finding F-102 asks the same of argument 0 inside the method.

**Working choice.** The class that the reference names decides. If it is a value type S, the this pointer is a managed pointer to S, virtual or not. A boxed value is passed where the reference names a base class or an interface, and then that is the type. A boxed S for a method reference that names S is invalid. For call this is author 2's answer.

**Other readings.**

- §I.8.6.1.5 as its sub-item is printed: boxed S for a virtual method, and a managed pointer to S for any other. This is author 1's answer. It rejects the managed pointer, and with it the standard's own example in §II.13.3, and accepts the boxed value, which the working choice rejects. *Effect: it rejects something the working choice accepts.*
- Each passage names one permitted way: for a virtual method of S both the managed pointer and the boxed value are accepted. *Effect: it accepts something the working choice rejects.*
- §II.13.3, paragraph 1, governs for call: "As with classes, both instance and virtual methods of a boxed or unboxed value type can be called using the call instruction." So call accepts a boxed S as well as a managed pointer to S, both for an instance method of S that is not virtual and for a virtual one. Against the first of these, paragraph 2 has the CLI convert a boxed value to a managed pointer only for "a virtual method whose implementation is provided by the unboxed value type". The reading says nothing of callvirt. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`call.calls.thisCorrect`](rules/call.md#call.calls.thisCorrect), [`call.calls.thisVerifiable`](rules/call.md#call.calls.thisVerifiable), [`callvirt.calls.thisCorrect`](rules/callvirt.md#callvirt.calls.thisCorrect), [`callvirt.calls.thisVerifiable`](rules/callvirt.md#callvirt.calls.thisVerifiable)

**Shared definitions.** [`Calls.ThisSig`](definitions.md#Codicil.Calls.ThisSig)

## F-269

**Kind.** ambiguous

**About.** §III.3.19, Verifiability, the paragraph beginning "When using the call opcode to call a non-final virtual method", and the rationale after it; §III.3.19, Description, special case 1, the note; §II.10.1.4, the paragraph on sealed ("All value types shall be sealed.")

A call of a non-final virtual method "on an instance other than a boxed value type" is verifiable only if "the instance reference to the method being called is the result of ldarg.s 0, ldarg 0 or ldarg.0", in a body that does not store to argument 0 or take its address. Does it bind a managed pointer to a value type, as in the example of §II.13.3? Does it bind a method that is not marked final but whose class is sealed, so that nothing can override it? And how exactly is it to be followed? Author 2 raised the last question. Both authors of the judgment method-marks bind a managed pointer too. They differ on a boxed generic parameter: author 1's draft binds it, and author 2's exempts it. What counts as the result of ldarg.0 is in findings F-330 (a static method) and F-331 (copies); what the caller's body is taken to contain is in finding F-339.

**Working choice.** It binds a this pointer that is an object reference, since it speaks of "the instance reference". A note in the same section says that for a value type the this pointer is "a managed pointer, not an instance reference", and a value type is sealed, so that no override exists for the rule to protect. A boxed value type is exempt by the words of the text; a boxed generic parameter is not known to be one, and is bound. Whether a class is sealed is not asked, nor whether the caller belongs to a subclass.

**Other readings.**

- The words "an instance other than a boxed value type" are taken literally, and a managed pointer to a value type is bound as well. The example of §II.13.3 is then unverifiable, unless the method is final. Both drafts read it so. *Effect: it rejects something the working choice accepts.*
- A method of any sealed class counts as final, since nothing can override it. *Effect: it accepts something the working choice rejects.*
- As the rationale describes the use, the caller shall also be an instance method of a subclass of the class that the method belongs to. *Effect: it rejects something the working choice accepts.*
- A boxed generic parameter is exempt too, and a this pointer that is known to be the caller's own in some other way counts as the result of ldarg.0. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`call.argument0`](rules/call.md#call.argument0)

**Shared definitions.** [`Call.Bound`](definitions.md#Codicil.Call.Bound), [`Method.Marks.AfterInstruction`](definitions.md#Codicil.Method.Marks.AfterInstruction), [`Method.Marks.ReceiverIsArgument0`](definitions.md#Codicil.Method.Marks.ReceiverIsArgument0), [`Method.Marks.WritesArgument0`](definitions.md#Codicil.Method.Marks.WritesArgument0)

## F-270

**Kind.** conflict

**About.** §III.1.8.1.2.2, paragraph 2, item 1 ("As the object parameter for an ldfld, ldflda, stfld, call, callvirt, or constrained. callvirt instruction."); §III.1.8.1.2.2, paragraph 1, sentence 2 ("a controlled-mutability managed pointer is not verifier-assignable-to (§III.1.8.1.2.3) ordinary managed pointers"); §III.3.19, Verifiability, item (b); §III.4.2, Verifiability, item (b); §III.2.3, the rationale ("Since we explicitly allow read-only pointers to be passed as the object of instance method calls")

A controlled-mutability managed pointer may be the object parameter of call and callvirt. But item (b) of their Verifiability paragraphs asks that the this pointer be verifier-assignable-to the type that the signature gives, which for a method of a value type is an ordinary managed pointer, and a controlled-mutability one is not. Both authors raised this and answered alike.

**Working choice.** As the this pointer it is judged as the ordinary managed pointer to the same type would be. As any other argument it is invalid, by the sentence after the list in §III.1.8.1.2.2.

**Other readings.**

- Item (b) as written: no signature gives a type that such a pointer is verifier-assignable-to, so the call is never verifiable with one. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`call.calls.thisCorrect`](rules/call.md#call.calls.thisCorrect), [`call.calls.thisVerifiable`](rules/call.md#call.calls.thisVerifiable), [`callvirt.calls.thisCorrect`](rules/callvirt.md#callvirt.calls.thisCorrect), [`callvirt.calls.thisVerifiable`](rules/callvirt.md#callvirt.calls.thisVerifiable)

**Shared definitions.** [`Calls.ThisCorrect`](definitions.md#Codicil.Calls.ThisCorrect)

## F-271

**Kind.** conflict

**About.** §II.13.3, Table II.2, the row for call, column Interface ("invalid"); Augments, Default Interface Methods, “Proposed specification change”, amending §II.12; §II.15.2, the paragraph beginning "Instance methods are associated", sentence 2

May call name an instance method of an interface that has a body? Table II.2 has "invalid" for call and a method of an interface. In the standard of 2012 the instance methods of an interface are all abstract. The augments document says that "Interfaces are now allowed to have instance methods (both virtual and non-virtual)". It amends neither the table nor §III.3.19, and says of its list of changes that it "doesn't attempt to be an exhaustive list". The two authors answered differently, author 1 without a finding.

**Working choice.** No: the table stands, and the call is invalid. The method can still be called with callvirt, which need not name a virtual method (finding F-019). This is author 2's answer.

**Other readings.**

- The table goes with the sentence that an interface has no such methods, and the augments document has changed that. call may name a method of an interface that is not abstract. This is what author 1's draft does. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`call.interfaceCall`](rules/call.md#call.interfaceCall)

**Shared definitions.** [`Call.Bound`](definitions.md#Codicil.Call.Bound)

## F-272

**Kind.** ambiguous

**About.** §III.1.8.1.2.1, the paragraph after the informative table, sentence 1; §I.8.2.1.1, the paragraph on the typed reference ("Typed references have the same restrictions as byrefs."); Augments, Ref Fields, “I.8.2.1.1 Managed pointers and related types”, amending §I.8.2.1.1; §I.12.4.1.5.3, the paragraph beginning "Like a regular byref parameter" ("verification imposes the same restrictions on the use of typed reference parameters as it does on byref parameters"); §III.2.4, Verifiability; Augments, ByRefLike types in generics, “II.10.1.7”, amending §II.10.1.7

Two conditions name managed pointers only: a call of a method that returns one is not verifiable, and none is passed after tail. in verifiable code. Do they bind a typed reference, and a value of another byref-like type? The augments document says that "Byref-like types have the same restrictions as byrefs", and that a typed reference is a byref-like type. The two authors answered differently.

**Working choice.** Yes, both, and a generic parameter that allows byref-like types counts as one. This is author 2's answer. Whether a type that is declared is a byref-like type other than the typed reference is an input: the types of the library do not say it. The rule for ret reads the return type in the same way (finding F-210).

**Other readings.**

- Author 1's: the two sentences bind managed pointers only. The restrictions of §I.8.2.1.1 are on where a type may be declared, and not on a call. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`call.calls.byrefReturn`](rules/call.md#call.calls.byrefReturn), [`call.calls.tailPointers`](rules/call.md#call.calls.tailPointers), [`callvirt.calls.byrefReturn`](rules/callvirt.md#callvirt.calls.byrefReturn), [`callvirt.calls.tailPointers`](rules/callvirt.md#callvirt.calls.tailPointers)

**Shared definitions.** [`Calls.ThisCorrect`](definitions.md#Codicil.Calls.ThisCorrect)

## F-273

**Kind.** ambiguous

**About.** §III.2.4, Verifiability ("Verification requires that no managed pointers are passed to the method being called, since it does not track pointers into the current frame."); §III.3.19, Description, special case 1, the note; §I.12.4.1.2, the paragraph beginning "In addition, each of these instructions can be immediately preceded by a tail. instruction prefix."

After tail. no managed pointer is passed in verifiable code. Is the this pointer, which is one for a method of a value type, among the values passed? Both authors raised this and answered alike.

**Working choice.** Yes. Every value that the call takes from the stack is passed, and the frame that is removed may be the one that the this pointer points into.

**Other readings.**

- Only the arguments for the parameters count. A tail. call of a method of a value type can then be verifiable. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`call.calls.tailPointers`](rules/call.md#call.calls.tailPointers), [`callvirt.calls.tailPointers`](rules/callvirt.md#callvirt.calls.tailPointers)

## F-274

**Kind.** ambiguous

**About.** §III.2.4, Correctness, sentence 2 ("In addition, no managed pointers can be passed to the method being called if they point into the stack frame that is about to be removed."); §I.12.4.1.5.3, the paragraph beginning "Like a regular byref parameter"

After tail. it is not correct to pass a managed pointer into the frame that is removed. The state does not say where a pointer points. How is the condition stated? The two authors answered differently. The two authors of the judgment method-marks differ in the same way; finding F-340 has what author 2's draft keeps for it.

**Working choice.** It is not. A call that passes any managed pointer after tail. is unverifiable by the Verifiability paragraph, and is not told apart as invalid. This is author 1's answer.

**Other readings.**

- Author 2's: which values on the stack point into the frame is an input of the rule, and a call that passes one is invalid. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`call.calls.tailPointers`](rules/call.md#call.calls.tailPointers), [`callvirt.calls.tailPointers`](rules/callvirt.md#callvirt.calls.tailPointers)

## F-275

**Kind.** conflict

**About.** §III.2.4, Description, the sentence "The tail. call (or calli or callvirt) instruction cannot be used to transfer control out of a try, filter, catch, or finally block."; §I.12.4.2.8.2.3, the second note ("tail calls are not allowed from within protected blocks, filters, or handlers")

The section on tail. names try, filter, catch and finally, and sends the reader to Partition I, whose note names "handlers". May a tail. call stand in a fault handler? Author 1 raised this. Author 2's draft answers alike, without a finding.

**Working choice.** No. It stands in no protected block, filter or handler of any kind, as the library's definition for the source of a tail. call has it.

**Other readings.**

- The list of §III.2.4 is complete, and this condition does not bind a fault handler. The ret that follows the call is then still invalid there, by its own rule. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`call.calls.tailOutside`](rules/call.md#call.calls.tailOutside), [`callvirt.calls.tailOutside`](rules/callvirt.md#callvirt.calls.tailOutside)

## F-276

**Kind.** ambiguous

**About.** §III.4.2, Verifiability, last sentence ("A callvirt annotated by tail. has additional considerations – see §III.1.8."); §III.3.19, Verifiability, the paragraph beginning "The call instruction can also be used" ("A call annotated by tail. is also a special case."); §III.1.8, the whole section, which says nothing of tail.

Is anything asked of a call after tail. beyond §III.2.4? The two sections speak of a "special case" and of "additional considerations" in §III.1.8, which has none. Author 1 raised this. Author 2's draft answers alike, without a finding.

**Working choice.** No. The considerations are those of §III.2.4.

**Other readings.**

- They are not stated, so that a call after tail. is never known to be verifiable. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`call.calls.tailElse`](rules/call.md#call.calls.tailElse), [`callvirt.calls.tailElse`](rules/callvirt.md#callvirt.calls.tailElse)

## F-277

**Kind.** conflict

**About.** §III.1.8.1.1, the paragraph beginning "With the exception of the unconditional branch instructions", sentence 1; §I.12.4, the list of restrictions, item 6 ("All paths shall terminate with one of these instructions: ret, throw, jmp, or (tail. followed by call, calli, or callvirt)."); §III.2.4, Description, paragraph 2, and the sentence "Security checks can therefore cause the tail. to be ignored, leaving a standard call instruction."

Is there a path from a call after tail. to the ret that follows it? §III.1.8.1.1 does not except it from falling through, and the prefix can be ignored. §I.12.4 lists it among the instructions with which a path ends. Both authors raised this and answered alike.

**Working choice.** Yes. It falls through to the ret as any call does, with the value returned on the stack.

**Other readings.**

- No: the path ends at the call, and the ret is checked only for the paths that reach it by a branch. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`call.calls.result`](rules/call.md#call.calls.result), [`callvirt.calls.result`](rules/callvirt.md#callvirt.calls.result), [`method-flow.arrivals`](judgments/method-flow.md#method-flow.arrivals)

**Shared definitions.** [`Calls.Pushed`](definitions.md#Codicil.Calls.Pushed), [`Method.Flow.ArrivesFrom`](definitions.md#Codicil.Method.Flow.ArrivesFrom)

## F-278

**Kind.** ambiguous

**About.** §III.2.4, Correctness, last sentence ("The return type of the method being called shall be assignable-to (§I.8.7.3)the return type of the current method."); §I.8.7, paragraph 1

assignable-to relates types of locations, and void is none. May a method that returns void call one that returns void after tail.? Author 2 raised this. Author 1's draft answers alike, without a finding.

**Working choice.** Yes. void is the same type on both sides, and the relation holds of a type and itself. A method that returns a value and one that returns void do not match, either way round.

**Other readings.**

- Two types of locations are asked for, and a method that returns void has no tail call. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`call.calls.tailResult`](rules/call.md#call.calls.tailResult), [`callvirt.calls.tailResult`](rules/callvirt.md#callvirt.calls.tailResult)

## F-279

**Kind.** ambiguous

**About.** §III.1.8.1.4, paragraph 2; §III.3.19, Verifiability, the paragraph beginning "The call instruction can also be used"; §II.10.5.1, paragraph 1

What may a call do with an uninitialized this? §III.1.8.1.4 says that "No operations can be performed on an uninitialized this except for storing into and loading from the object’s fields". §III.3.19 says that call "can also be used to call an object’s base class constructor", a special case of verification that it does not describe. Author 2 raised this. Author 1's draft accepts every such call and names the special case as left out. Findings F-103, F-104, F-108, F-110 and F-117 ask the same of the loads and stores. Under the working choice a constructor may call itself on the uninitialized this: it is a constructor of the same class. Both authors of the judgment method-marks refuse that call, since §III.1.8.1.4 asks for a different constructor of the class. By finding F-332 such a call does not end the uninitialized state, so a constructor that makes no other call of a constructor is refused at its ret.

**Working choice.** It may be the this pointer of a call that names a constructor of the same class or of the base class, and of no other call; callvirt is never such a call. As an argument it is unverifiable. This follows the working choice that the maintainer let stand for the loads and stores.

**Other readings.**

- Passing the reference on does nothing to the object, and calling a method of it is for the method to answer for. The rules of author 1's draft accept both. *Effect: it accepts something the working choice rejects.*
- callvirt may call the constructor too, since its section says nothing against it. *Effect: it accepts something the working choice rejects.*
- Only a constructor of the base class may be called, since §III.3.19 names no other. One of the same class is then unverifiable. *Effect: it rejects something the working choice accepts.*
- Only a constructor of the base class, or a different constructor of the same class, may be called: a call of the method itself on the uninitialized this is unverifiable. Both authors of the judgment method-marks read it so. *Effect: it rejects something the working choice accepts.*
- The prohibition has no exception for a call at all: no call may take the uninitialized this, and the usual call of the base constructor is unverifiable. Author 2 of the judgment method-marks records this reading, and does not take it. *Effect: it rejects something the working choice accepts.*
- The prohibition is a condition of correct CIL: the call is invalid. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`call.calls.initialized`](rules/call.md#call.calls.initialized), [`call.chain`](rules/call.md#call.chain), [`callvirt.calls.initialized`](rules/callvirt.md#callvirt.calls.initialized), [`callvirt.notUninit`](rules/callvirt.md#callvirt.notUninit), [`method-marks.constructs`](judgments/method-marks.md#method-marks.constructs)

**Shared definitions.** [`Method.Marks.Constructs`](definitions.md#Codicil.Method.Marks.Constructs)

## F-280

**Kind.** silent

**About.** §III.4.2, Description, paragraph 1, sentence 3; §III.4.2, Description, the paragraph beginning "The arguments are placed on the stack" ("The this pointer (always required for callvirt) shall be pushed first."); Augments, Static Interface Methods, “II.15.2 Static, Instance and Virtual Methods (page 177)”, amending §II.15.2

May callvirt name a static method? The section says that it calls virtual and instance methods and that it always has a this pointer, and does not say what it does with a static one. Author 1 raised this. Author 2's draft answers alike, without this finding.

**Working choice.** No. The use is not defined, and is invalid. This applies convention [C-2](../conventions.md).

**Other readings.**

- It may, and then takes no this pointer, as call does. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`callvirt.takesThis`](rules/callvirt.md#callvirt.takesThis)

## F-281

**Kind.** silent

**About.** §II.10.5.1, paragraph 1 ("An instance constructor initializes an instance of a type, and is called when an instance of a type is created by the newobj instruction (see Partition III)."); §III.3.19, Verifiability, the paragraph beginning "The call instruction can also be used"; §III.4.2, the whole section, which says nothing of constructors

May callvirt name an instance constructor? The standard names newobj and call as the ways to call one, and says nothing of callvirt. Author 1 raised this. Author 2's draft answers alike for an object that is initialized.

**Working choice.** Its section puts no condition on it, and the constructor is treated as any instance method.

**Other readings.**

- Only newobj and call may call a constructor, and a callvirt that names one is invalid. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`callvirt.constructors`](rules/callvirt.md#callvirt.constructors)

## F-282

**Kind.** ambiguous

**About.** Augments, Static Interface Methods, “III.2.1, constrained. - (prefix) invoke a member on a value of a variable type (page 316)”, amending §III.2.1; Augments, Static Interface Methods, “III.3.19, call - call a method (page 342)”, amending §III.3.19; Augments, Static Interface Methods, “II.15.2 Static, Instance and Virtual Methods (page 177)”, amending §II.15.2; §III.3.19, Verifiability, item (e); §II.15.2, the sentence beginning "Abstract virtual methods"

The augments document lets constrained. stand on call, to call the method of implementorType that implements a virtual static method of an interface. It leaves open: the verdict where the method named is of another sort, since the Description and the Verifiability paragraph both say so; whether the method named may be abstract, as such a method commonly is; what is asked of the method that is found on implementorType; and whether a virtual static method that has a body can be called without the prefix. Both authors raised the first two and answered alike.

**Working choice.** Another sort of method is invalid, since the Description gives the prefix a meaning only for this one. The method named may be abstract. That implementorType implements the interface is a condition of verification, and an input. Nothing is asked of the method found there. A virtual static method with a body can be called without the prefix.

**Other readings.**

- Another sort of method makes the call unverifiable only, as the Verifiability paragraph states it. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*
- The condition that the method is not abstract holds of the method that the token names, with the prefix too. *Effect: it rejects something the working choice accepts.*
- Author 2's: the condition holds of the method that is found on implementorType, which is an input. A call for which that method is abstract is invalid. *Effect: it rejects something the working choice accepts.*
- The prefix is needed for every call of a virtual static method of an interface. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`call.notAbstract`](rules/call.md#call.notAbstract), [`call.staticTarget`](rules/call.md#call.staticTarget), [`call.implementor`](rules/call.md#call.implementor)

## F-283

**Kind.** ambiguous

**About.** §III.2.1, Description, the three cases of thisType; §III.2.1, Verifiability, sentence 3; Augments, ByRefLike types in generics, “III.2.1”, amending §III.2.1; Augments, Ref Fields, “I.8.2.1.1 Managed pointers and related types”, amending §I.8.2.1.1; §I.8.2.4, the list of boxable types; §II.23.2.14, the grammar of TypeSpecBlob

The section says what constrained. callvirt does where thisType is a reference type and where it is a value type. Two sorts of type raise two different questions. First, a token can name an unmanaged pointer type or a method pointer type (§II.23.2.14). Under the working choice of finding F-036, neither is a reference type or a value type, so §III.2.1 gives neither a case, and the sources are silent on what the prefix then does. Second, a typed reference is a value type that has no boxed form (ruling R-002 on finding F-033). Here the sources are not silent. For a value type that implements the method the section says that "ptr is passed unmodified as the ‘this’ pointer to a call of method implemented by thisType". The augments document, by which typed references "are byref-like types", adds a case: an exception is thrown where thisType is byref-like and does not implement the method. It limits that case: it "can only occur when method was defined on System.Object or is a Default Interface Method". The question is about the condition of verification, that "a boxed thisType must be a subclass of the class which method belongs to", which cannot be stated of a type with no boxed form. Author 2 raised this, and makes every such use invalid. Author 1's draft has no condition.

**Working choice.** On the first question: thisType is a reference type, a value type or a generic parameter. The use of any other type is not defined, and is invalid: convention C-2 is applied to these types only. Which types count as reference types is finding F-036. On the second: a typed reference is unverifiable. This rests on the condition of verification, which is not met, and on ruling R-002, and on no convention. Another byref-like type is not rejected: what the augments document describes is an exception when the program runs. This applies convention [C-2](../conventions.md).

**Other readings.**

- A typed reference is accepted for a method that is declared on the typed reference type itself. Nothing is boxed then, and the type itself is compared with the class that the method belongs to: the two are the same. The reading goes no further. A method of an interface or of System.Object that the type implements would need the boxed form to be compared, and there is none. *Effect: it accepts something the working choice rejects.*
- The use of a typed reference is not defined either, and is invalid. This is author 2's verdict, and was the working choice when these rules were first reconciled. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*
- A byref-like type is rejected where the exception is possible. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`callvirt.domain`](rules/callvirt.md#callvirt.domain), [`callvirt.boxed`](rules/callvirt.md#callvirt.boxed)

**Shared definitions.** [`Callvirt.Compared`](definitions.md#Codicil.Callvirt.Compared)

## F-284

**Kind.** ambiguous

**About.** §II.14.6.3.1, paragraph 1, sentence 1 ("An asynchronous call to a delegate shall begin by making a virtual call to the BeginInvoke method."); §II.15.2, the paragraph beginning "Virtual methods are associated"; §III.3.19, Description, special case 3

May call name the BeginInvoke method of a delegate? The sentence asks for "a virtual call", and §II.15.2 calls so a call "invoked via the callvirt instruction". §III.3.19 allows either instruction for Invoke, and does not name BeginInvoke. Author 2 raised this. Author 1's draft leaves delegates out.

**Working choice.** No. It is called with callvirt, and a call is invalid.

**Other readings.**

- The method is virtual, and any call of it is a virtual call. The ordinary conditions of call hold. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`call.beginInvoke`](rules/call.md#call.beginInvoke)

## F-285

**Kind.** ambiguous

**About.** §II.14.6.3.2, whole section; §III.1.8.1.1, the paragraph on data values

EndInvoke takes what BeginInvoke returned, and the same addresses. Is a call with others, of the right types, correct? Author 2 raised this. Author 1's draft leaves delegates out.

**Working choice.** It is for the method to answer for when it runs. Only the types are compared.

**Other readings.**

- It is a condition on the call, and one with values from elsewhere is invalid. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`call.calls.delegates`](rules/call.md#call.calls.delegates), [`callvirt.calls.delegates`](rules/callvirt.md#callvirt.calls.delegates)

## F-286

**Kind.** ambiguous

**About.** §II.9.9, the last note ("When a method is invoked, it’s the constraints associated with the metadata token in the call or callvirt instruction that are enforced."); §III.1.8.1.1, the sentence "The VES ensures that both special constraints and type constraints are satisfied."; Augments, Static Interface Methods, “II.9.11, Constraints on Generic Parameters”, amending §II.9.11

A method token may instantiate a generic method, or a method of a generic type, with arguments that do not meet the constraints declared. Is that a condition on the call? Author 2 raised this and has a clause. Author 1's draft does not mention it.

**Working choice.** It is a condition on what the token names, as the well-formedness of its signature is. The rule takes the method that the token names as input, and does not test it.

**Other readings.**

- Author 2's: a call whose instantiation does not meet its constraints is invalid, and whether it does is an input of the rule. *Effect: it rejects something the working choice accepts.*
- It is a condition of verification, and such a call is unverifiable. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`call.calls.method`](rules/call.md#call.calls.method), [`callvirt.calls.method`](rules/callvirt.md#callvirt.calls.method)

## F-287

**Kind.** ambiguous

**About.** §I.8.5.3, whole section; §I.8.5.3.2, the item on family access; Augments, Default Interface Methods, “Proposed specification change”, amending §I.8.5.3.2; §I.8.5.3.4, sentence 5; §III.3.19, Verifiability, item (d), and Exceptions; §III.4.2, Verifiability, item (d)

Is "the method is accessible from the call site" a condition on visibility and accessibility alone, or also on the permissions of the caller? And is a call that breaks it invalid? For family access §I.8.5.3.2 has "an additional requirement" for verifiable code, "that can require a runtime check: the reference shall be made through an item whose exact type supports the exact type of the referent". Author 2 raised this. Author 1's draft answers alike, without a finding.

**Working choice.** On visibility and accessibility alone, which can be read from the metadata. §I.8.5.3.2 gives family access to "referents that support the same type (i.e., an exact type and all of the types that inherit from it)". So the type that declares the member has it, and so has a type that inherits from that type. The augments document adds the types that "implement it as an interface (either explicitly or implicitly)". A nested type has more: its methods "have access to all members of its enclosing type, as well as family access to members of the type from which it inherits" (§I.8.5.3.4). The augments document gives an example in which a type nested in a class that implements an interface "can access protected members" of the interface, and the nested type does not itself implement it. A call that breaks the condition is unverifiable, as its place in the two lists says. The additional requirement on the item is not part of the input, and no clause states it. It needs the type that the calling method belongs to, and no judgment of the library states it.

**Other readings.**

- The security demands of §I.8.5.3 are part of it, and a call is verifiable only if the caller is known to have the permissions. *Effect: it rejects something the working choice accepts.*
- A call of a method that is not accessible is invalid. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`call.calls.accessible`](rules/call.md#call.calls.accessible), [`callvirt.calls.accessible`](rules/callvirt.md#callvirt.calls.accessible)

## F-288

**Kind.** conflict

**About.** §I.8.6.1.5, the item on the type of the this pointer, sub-item 1; §II.15.2, the paragraph beginning "Instance methods are associated", item 3; §II.22.26, the informative list, items 31 and 32; §III.3.19, Description, special case 1

May the method that a token names have an explicit this? The sections on signatures and on call provide for it. The informative list of §II.22.26 says of the bit that it "can be set only in signatures for function pointers", and that "if EXPLICITTHIS is set, then the code is not verifiable". Author 2 raised this. Author 1's draft answers alike, without a finding.

**Working choice.** Yes, and the first parameter of the signature is then the type of this. The list is informative.

**Other readings.**

- The list governs, and a call of a method so declared is invalid. *Effect: it rejects something the working choice accepts.*
- The method may be declared so, and the call is not verifiable. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`call.calls.method`](rules/call.md#call.calls.method), [`callvirt.calls.method`](rules/callvirt.md#callvirt.calls.method)

**Shared definitions.** [`Calls.ThisSig`](definitions.md#Codicil.Calls.ThisSig), [`Callvirt.Compared`](definitions.md#Codicil.Callvirt.Compared)

## F-289

**Kind.** ambiguous

**About.** §III.3.19, Verifiability, the sentence "If the target method is global (defined outside of any type), then the method shall be static."; §II.15.2, the paragraph beginning "Instance methods are associated", sentence 2

Is a call of an instance method that belongs to no type invalid, or only unverifiable? The sentence stands in the Verifiability paragraph of call. Both authors raised this and answered alike.

**Working choice.** Invalid: the sentence says "shall", and §II.15.2 says that instance methods shall not be defined outside of a type. For callvirt, whose section does not have the sentence, §II.15.2 is enough.

**Other readings.**

- It is a condition of verification, as its place says, and the call is unverifiable. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`call.calls.global`](rules/call.md#call.calls.global), [`callvirt.calls.global`](rules/callvirt.md#callvirt.calls.global)

## F-290

**Kind.** silent

**About.** §III.3.19, Verifiability, the paragraph beginning "The call instruction can also be used"; §II.10.5.1, paragraph 1

May call name a constructor where the this pointer is an object that is already initialized? Author 2 raised this. Author 1's draft answers alike, without a finding. The two authors of the judgment method-marks answered differently: author 2's draft states no condition, and author 1's allows a call of a constructor of the base class or of the own class only while this is uninitialized, and on a this pointer that is the result of ldarg.0 on every path.

**Working choice.** Yes. The standard states no condition against it, and the ordinary conditions hold.

**Other readings.**

- A constructor of a class is called only by newobj and in a chain of constructors. Any other call of one is unverifiable. Author 1's draft of the judgment method-marks reads it so. Its condition gets easier to meet as paths meet: where two paths meet, this is uninitialized if it is on either. So the order in which a method is followed can decide. In `ldarg.1; brfalse Q; ldarg.0; call B::.ctor; br L; Q: nop; L: ldarg.0; call B::.ctor; ret`, the second call is refused if it is visited before what the path through Q brings has reached it, and allowed if it is visited after (finding F-328). *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`call.chain`](rules/call.md#call.chain)

**Shared definitions.** [`Method.Marks.Constructs`](definitions.md#Codicil.Method.Marks.Constructs)

## F-006

**Kind.** conflict

**About.** §III.3.43, Verifiability, sentence 1; §III.3.43, Exceptions; §III.3.44, Verifiability, sentence 2; §III.1.8.1.1, paragraph 2, sentence 3 ("Furthermore, verifiable methods shall have the localsinit bit set"), and the rationale after it; §III.1.8.1, paragraph 2 ("creates a minimum level for all compliant implementations of the CLI"), paragraph 3, and the note after it; §II.15.4.1.3, the note after the paragraph beginning "If init is specified" ("Verifiable methods shall include the init keyword.")

Is a load from a local variable verifiable when the method's localsinit flag is not set, but the variable has been assigned on every path to the load? The Verifiability paragraph of ldloc says: "For verifiable code, this instruction shall guarantee that it is not loading an uninitialized value – whether that initialization is done explicitly by having set thelocalsinit bit for the method, or by previous instructions (where the CLI performs definite-assignment analysis)." That of ldloca says the same of loading the address of an uninitialized value. §III.1.8.1.1 says without condition that "verifiable methods shall have the localsinit bit set", and a note of §II.15.4.1.3 that "Verifiable methods shall include the init keyword." The rationale in §III.1.8.1.1 adds that "a CLI might optionally choose to perform definite-assignment analysis – in such a case, it might confirm that a method, even without the localsinit bit set, might in fact be verifiable". The standard does not define the analysis. The two authors of the rule for ldloc both raised the question, and they answer it differently: author 1 asks for the flag at every load, and author 2 accepts a proof of assignment in its place at the load. Author 2 still asks for the flag on the method as a whole. Whether a proof may replace it there too is a question about a whole method, which is finding F-309. The question is question S of docs/differences/ldloc.md.

**Working choice.** The flag must be set. Without localsinit, ldloc and ldloca are unverifiable, and no definite-assignment analysis is made. §III.1.8.1 says that the algorithm it specifies "creates a minimum level for all compliant implementations of the CLI", and that an implementation "might also run other programs provided it is able to show they do not violate memory safety". The words "(where the CLI performs definite-assignment analysis)" are read as naming an extension of that kind, which a CLI may make and which is not part of the portable rule.

**Other readings.**

- Definite-assignment analysis is made. At a load, the flag or a proof that the local variable was assigned on every path to the load is enough, as the Verifiability paragraph of ldloc says when read alone. The reading accepts a load in a method without localsinit where there is such a proof. The state would then have to carry which local variables have been assigned, and stloc would change it. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`ldloc.init`](rules/ldloc.md#ldloc.init), [`ldloca.init`](rules/ldloca.md#ldloca.init)

## F-101

**Kind.** ambiguous

**About.** §III.3.38, Correctness; §III.3.38, Description, paragraph 3; §III.3.39, Description, paragraph 2, and Correctness; §III.3.61, Description, paragraph 2, and Correctness, sentence 1; §I.12.3.2.3, last paragraph

The Correctness paragraphs of ldarg and ldarga ask for "a valid argument index", and that of starg for "a valid argument slot". The Descriptions say that in a method with a variable-length argument list the instructions "can be used only for the initial fixed arguments, not those in the variable part of the signature", without saying what a use beyond them makes the code. Is an index into the variable part a valid argument index whose use is otherwise forbidden, or not a valid argument index at all? The method does not know the number of its variable arguments, so the rule cannot tell an index into the variable part from an index past every argument.

**Working choice.** A valid argument index is an index into the arguments that the method's signature declares, this first for an instance method: in a method with a variable-length argument list, the fixed arguments only. Any other index makes the instruction invalid.

**Other readings.**

- An index into the variable part is a valid argument index. Only the Description forbids its use, and gives no verdict, so the use is unverifiable and not invalid. The rule cannot tell such an index from one past every argument, so the reading changes the verdict for both, in methods with a variable-length argument list. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`ldarg.index`](rules/ldarg.md#ldarg.index), [`ldarga.index`](rules/ldarga.md#ldarga.index), [`starg.index`](rules/starg.md#starg.index)

## F-102

**Kind.** conflict

**About.** §I.8.6.1.5, the item on the type of the this pointer, sub-items 2 and 3, and the note on a method that satisfies both a type's and an interface's method definition; §I.8.9.7, item 1, paragraphs 1 and 2; §I.12.1.6.2.4, paragraph 1, sentences 2 and 6, informative; §II.13.3, the paragraph beginning "Instance and virtual methods of classes", the note after it, and Table II.2; §III.2.1, Description, the case "If thisType is a value type and thisType implements method"

What is the type of argument 0 inside a virtual method of a value type V? The passages contradict each other, and Partition I has passages on both sides. §I.8.6.1.5 says that the type of the this pointer is "inferred as “boxed” T, if T is a value type and the method definition is virtual", and §I.8.9.7: "Instance methods on value types receive a this pointer that is a managed pointer to the unboxed type whereas virtual methods (including those on interfaces implemented by the value type) receive an instance of the boxed type." §II.13.3 says: "instance and virtual methods of value types shall be coded to expect a managed pointer (see Partition I) to an unboxed instance of the value type. The CLI shall convert a boxed value type into a managed pointer to the unboxed value type when a boxed value type is passed as the this pointer to a virtual method whose implementation is provided by the unboxed value type." Its note calls that conversion "the same as unboxing the instance". §III.2.1 agrees with Partition II: for a value type that implements the method, the managed pointer "is passed unmodified as the ‘this’ pointer to a call of method implemented by thisType". Table II.2 of §II.13.3 gives "managed pointer to value type" as the type of this for call and for callvirt alike, where the declaring type is a value type, "Boxed or Unboxed". Partition I itself says the same in the informative §I.12.1.6.2.4: "Non-static methods (i.e., instance and virtual methods) are supported on value types", and "the this pointer on a non-static method of a value type is a byref parameter of the value type rather than an ordinary by-value parameter". The first paragraph of §I.8.9.7, item 1, tells the two cases apart by how the method is called and not by whether it is virtual: "When a non-static method (i.e., an instance or virtual method) is called on the value type, its this pointer is a managed reference to the instance, whereas when the method is called on the associated boxed type, the this pointer is an object reference." A note in §I.8.6.1.5 gives &T for the type's own method definition, against the sub-item it follows, and boxed T for an interface's. The rules for ldarg, ldarga and starg read the type of argument 0 from the list of argument types they are given. The choice shows most plainly in ldarga 0: with V& in the list it is invalid, since it would give a pointer to a pointer (finding F-105); with boxed V it is accepted, and pushes a managed pointer to boxed V.

**Working choice.** Inside the body of a virtual method that V implements, argument 0 has type V&, a managed pointer to the unboxed value: §II.13.3 says what the method "shall be coded to expect", and that the CLI converts a boxed value to it. The rules take the list of argument types as given, and it is to be given so. No judgment of the library states it.

**Other readings.**

- §I.8.6.1.5 and the second paragraph of §I.8.9.7, item 1, govern inside the body as well: argument 0 has type boxed V. The reading accepts some code that the working choice rejects, and rejects some that it accepts. ldarga 0 is then accepted, where it is invalid with V&. With V&, ldarg.0 followed by a stloc to a local variable of type V& is verifiable; with boxed V the stloc is unverifiable, since boxed V is not verifier-assignable-to V&. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** None yet. The list of argument types is an input of the rules, so no clause states this choice. The judgments on a whole method do not supply the list either.

## F-103

**Kind.** ambiguous

**About.** §III.1.8.1.4, paragraph 2; §III.3.38, Description, paragraph 1; §III.3.19, Verifiability, the paragraph on calling a base class constructor; §III.4.21, Description, "From the constructor’s point of view, the uninitialized object is argument 0"; §II.10.5.1, the example ("ldarg.0 // load this pointer")

§III.1.8.1.4 says that in a constructor this is uninitialized until the base class constructor has been called, and that "No operations can be performed on an uninitialized this except for storing into and loading from the object’s fields." Is loading it onto the stack with ldarg 0 already an operation on it? The uses the standard allows, a field access and the call of a base class constructor, take the value from the stack, and ldarg 0 is how it gets there.

**Working choice.** ldarg may load an uninitialized this: the load is not itself an operation on it. The restriction falls on what is then done with the value.

**Other readings.**

- The load is itself an operation on an uninitialized this and is forbidden. Against this reading, a constructor could then never use its this, not even to call the base class constructor, and the standard's example of an instance constructor in §II.10.5.1 loads it with ldarg.0 for that call. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`ldarg.receiver`](rules/ldarg.md#ldarg.receiver)

## F-104

**Kind.** ambiguous

**About.** §III.1.8.1.4, paragraph 2; §III.3.39, Verifiability

May ldarga 0 take the address of the argument slot that holds an uninitialized this? §III.1.8.1.4 allows no operation on an uninitialized this except storing into and loading from the object's fields. §III.3.39 states no exception for a constructor. The section does not say whether taking the address of the slot is an operation on the value the slot holds. Through the address, this could be read or replaced without any instruction that names argument 0.

**Working choice.** Taking the address of the argument slot that holds an uninitialized this is outside the uses that §III.1.8.1.4 allows, and is unverifiable.

**Other readings.**

- Taking the address of the slot does not use what the slot holds, and is allowed. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`ldarga.early`](rules/ldarga.md#ldarga.early), [`method-marks.loadsArgument0`](judgments/method-marks.md#method-marks.loadsArgument0)

**Shared definitions.** [`Method.Marks.Tracked`](definitions.md#Codicil.Method.Marks.Tracked), [`Method.Marks.AfterInstruction`](definitions.md#Codicil.Method.Marks.AfterInstruction), [`Method.Marks.ArgumentIsUninitThis`](definitions.md#Codicil.Method.Marks.ArgumentIsUninitThis)

## F-105

**Kind.** silent

**About.** §III.3.39, Verifiability; §III.3.44, Verifiability, sentence 1; §III.1.1.5.2, the item beginning "A managed pointer cannot point to another managed pointer"; §I.8.6.1.2, the list of location constraints, to which the augments document adds the byref constraint; Augments, Ref Fields, “I.8.6.1.2”, amending §I.8.6.1.2; §I.12.1.6.1, Table I.8, rows Argument and Local Variable, informative

Where the type of the argument or the local variable is itself a managed pointer type S&, ldarga or ldloca would push a managed pointer to S&. "A managed pointer cannot point to another managed pointer", says §III.1.1.5.2, and the augments document says the same in the item on the byref constraint that it adds to §I.8.6.1.2. Table I.8, which is informative, gives ldarga and ldloca as the way to compute the address of a by-value home, and ldarg and ldloc of a byref one. No passage says whether ldarga or ldloca on a slot of type S& is invalid, unverifiable or allowed.

**Working choice.** The type the instruction would push is one the standard says cannot exist, so the standard gives the use no meaning, and the instruction is invalid. This applies convention [C-2](../conventions.md).

**Other readings.**

- The instruction is correct and only unverifiable: the sentence on managed pointers limits what can be verified. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*
- The instruction is allowed, and pushes a managed pointer to a managed pointer, as the Verifiability paragraph says when read alone. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`ldloca.notPointer`](rules/ldloca.md#ldloca.notPointer), [`ldarga.notPointer`](rules/ldarga.md#ldarga.notPointer)

## F-106

**Kind.** conflict

**About.** §III.1.8.1.2.1, the informative table, row Method pointer, printed page 312; §III.3.39, Verifiability; §III.3.44, Verifiability, sentence 1; §II.14.5, paragraph 1, sentence 1; §II.7.1, the grammar of Type, row Type ‘&’, printed page 122; §III.1.1.5.2, the item beginning "A managed pointer cannot point to another managed pointer"

May ldarga or ldloca take the address of a slot whose type is a method pointer? The informative table of §III.1.8.1.2.1 has "Not valid" for a method pointer in its column "Managed Pointer to Type". The Verifiability paragraphs of ldarga and ldloca make no exception for such a slot, §II.14.5 speaks of variables of method pointer type, and the grammar of Type excludes only managed pointer types and typedref from what a managed pointer type may point to.

**Working choice.** The address of a slot of method-pointer type may be taken. The normative paragraphs state no exception, and a method pointer is not a managed pointer.

**Other readings.**

- The table states what the paragraphs leave out: the address of a slot of method pointer type cannot be taken. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`ldloca.method`](rules/ldloca.md#ldloca.method), [`ldarga.method`](rules/ldarga.md#ldarga.method), [`ldflda.notReference`](rules/ldflda.md#ldflda.notReference)

## F-107

**Kind.** conflict

**About.** §II.7.1, the grammar of Type, row Type ‘&’, printed page 122; Augments, Ref Fields, “I.8.2.1.1 Managed pointers and related types”, amending §I.8.2.1.1; §I.8.6.1.2, the list of location constraints, to which the augments document adds the byref constraint; Augments, Ref Fields, “I.8.6.1.2”, amending §I.8.6.1.2; §I.8.6.1.3, paragraph 3, last sentence; Augments, Ref Fields, “I.8.6.1.3”, amending §I.8.6.1.3; Augments, Ref Fields, “II.23.2.12”, amending §II.23.2.12; Augments, Ref Fields, “I.8.6.1.1”, amending §I.8.6.1.1; §III.4.11, Verifiability, last sentence

May ldarga or ldloca take the address of a slot of type typedref? The same question arises for ldflda and a field of that type, which the augments document allows (§I.8.6.1.1). In the grammar of Type, §II.7.1 says of the row Type ‘&’ that "Type shall not be a managed pointer type or typedref", and §I.8.6.1.3 that "it is not possible to specify a byref whose type is typed reference". The augments document says that typed references are byref-like types (§I.8.2.1.1) and that "a managed pointer can point to a byref-like type" (§I.8.6.1.2), and adds TYPEDBYREF to the forms of Type (§II.23.2.12). It removes the paragraph of §I.8.6.1.3 that holds the sentence quoted, and the text it puts in §I.8.6.1.1 instead leaves that sentence out. It does not amend the grammar of §II.7.1.

**Working choice.** The address of a slot of type typedref may be taken. The amended text permits a managed pointer to a byref-like type, and a typed reference is one.

**Other readings.**

- The exclusion in the grammar still stands, and applies to the type an instruction pushes as well as to a type written in a signature: the address of a slot or of a field of type typedref cannot be taken. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`ldloca.typed`](rules/ldloca.md#ldloca.typed), [`ldarga.typed`](rules/ldarga.md#ldarga.typed), [`ldflda.notReference`](rules/ldflda.md#ldflda.notReference)

## F-108

**Kind.** ambiguous

**About.** §III.1.8.1.4, paragraph 2; §III.3.61, Verifiability

May starg 0 replace this before the base class constructor has been called? §III.1.8.1.4 allows no operation on an uninitialized this except storing into and loading from the object's fields, and the Verifiability paragraph of starg states no exception for a constructor. The text does not say whether writing to the slot is an operation on the value it held. The two authors of the judgment method-marks answered differently: author 1's draft refuses the store, and author 2's allows it and no longer takes argument 0 for this.

**Working choice.** A store to argument 0 while it holds an uninitialized this replaces that value. Replacing an uninitialized this is an operation outside those §III.1.8.1.4 allows, and is unverifiable.

**Other readings.**

- The store writes to the argument slot and does nothing to the uninitialized object. It is judged like any other store. A judgment on the whole method then has to keep whether argument 0 still holds this, as author 2's draft of the judgment method-marks does. Even so, a store in a finally handler is not seen at the target of the leave, which has the frame of the leave (finding F-318): in `.try { leave L } finally { ldnull; starg.s 0; endfinally } L: ldarg.0; call B::.ctor; ret` the ldarg.0 at L loads null and is taken for this, and the method is accepted though no constructor is called on the object. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`starg.early`](rules/starg.md#starg.early), [`method-marks.loadsArgument0`](judgments/method-marks.md#method-marks.loadsArgument0)

**Shared definitions.** [`Method.Marks.Tracked`](definitions.md#Codicil.Method.Marks.Tracked), [`Method.Marks.AfterInstruction`](definitions.md#Codicil.Method.Marks.AfterInstruction), [`Method.Marks.ArgumentIsUninitThis`](definitions.md#Codicil.Method.Marks.ArgumentIsUninitThis)

## F-109

**Kind.** ambiguous

**About.** §III.3.61, Correctness, sentence 2; §III.3.61, Description, paragraph 1, sentence 2; §III.3.61, Verifiability; §I.8.3.1, sentence 1; §III.1.5, paragraph 1; §III.1.6, paragraph 2, and Table III.9 (informative), printed pages 305 and 306; Augments, Implict argument coercion rules, “Implict argument coercion rules”, amending §III.1.6

The Correctness paragraph of starg says: "In addition to the stores allowed by Verified CIL, Correct CIL also allows a native int to be stored as a byref (&)". Does that close the set of correct stores, so that any other store of a value not verifier-assignable-to the argument's type is invalid? Or does it only say of one case that it is correct, and leave every other mismatch unverifiable? Table III.9, for the implicit starg of a call, marks most mismatched pairs as invalid and shades, as not verifiable, only the native int passed to a byref. The table is informative, and the augments document says that §III.1.6 does not match existing practice. Finding F-001 asks the same of the parallel sentences on call and callvirt, and its working choice is the one taken here: a wrong argument makes a call invalid. The sentence for call opens "Unlike Verified CIL"; the one for callvirt opens as this one does, "In addition to the arguments types allowed by Verified CIL". So the opening words do not set starg apart from the calls, and the two findings should be ruled on together.

**Working choice.** The sentence closes the set of correct stores. A store is correct when the value's type is verifier-assignable-to the argument's type, or the value is a native int and the argument's type is a managed pointer type. Any other store is invalid. The store of a native int to a byref is correct and unverifiable. This applies convention [C-1](../conventions.md).

**Other readings.**

- The sentence says that one case is correct, and sets no condition on the rest: every store whose value is not verifier-assignable-to the argument's type is unverifiable and not invalid. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*
- Other stores that keep the representation of the value are correct too, for example an object reference stored to an argument of an unrelated class. They are unverifiable and not invalid. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`starg.correct`](rules/starg.md#starg.correct), [`starg.verifiable`](rules/starg.md#starg.verifiable)

## F-110

**Kind.** ambiguous

**About.** §III.1.8.1.4, paragraph 2; §III.3.61, Verifiability; §III.3.63, Verifiability

May an uninitialized this be stored in an argument or a local variable? §III.1.8.1.4 allows "storing into and loading from the object’s fields" and no other operation. starg and stloc of the value store the reference itself and not into a field of the object. Neither section mentions the case.

**Working choice.** Storing an uninitialized this to an argument or a local variable is outside the operations §III.1.8.1.4 allows, and is unverifiable.

**Other readings.**

- The store only makes a second name for the same object. It is allowed, and the argument or local variable then holds an uninitialized this too. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`stloc.sourceThis`](rules/stloc.md#stloc.sourceThis), [`starg.sourceThis`](rules/starg.md#starg.sourceThis), [`method-marks.afterInstruction`](judgments/method-marks.md#method-marks.afterInstruction)

**Shared definitions.** [`Method.Marks.Tracked`](definitions.md#Codicil.Method.Marks.Tracked), [`Method.Marks.AfterInstruction`](definitions.md#Codicil.Method.Marks.AfterInstruction)

## F-111

**Kind.** ambiguous

**About.** §I.12.4.1.5.2, last paragraph; §I.12.4.1.5.3, the paragraph beginning "Like a regular byref parameter"; §III.1.1.5.2, the item "Managed pointers can be passed as arguments and stored in local variables."; §I.12.1.6.1, Table I.8, row Argument, informative

§I.12.4.1.5.2 says that for code to be verifiable "byref parameters shall only be passed to other methods or referenced via the appropriate stind or ldind instructions", and §I.12.4.1.5.3 that verification imposes the same restrictions on typed reference parameters. Read strictly, that forbids storing such a parameter in another argument or a local variable of the same method. §III.1.1.5.2 says that managed pointers can be stored in local variables. Finding F-340 has the other uses of such a pointer.

**Working choice.** Storing a byref or a typed reference within the method's own frame is allowed. The restriction is on what is done with the pointer in the end: passing it on or using what it points to.

**Other readings.**

- A byref or typed reference parameter may go only to one of the uses the sentence names. Storing it in an argument or a local variable is unverifiable. The reading is recorded for the two stores, which put the pointer in a place the sentence does not name. Whether it also reaches dup and pop is not worked out: a copy made by dup can still go to a use the sentence names, and pop puts the pointer to no use. To apply the reading to any of the four, a rule would have to know that a managed pointer on the stack came from a parameter, which the stack state does not record. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`stloc.transport`](rules/stloc.md#stloc.transport), [`starg.transport`](rules/starg.md#starg.transport)

## F-112

**Kind.** conflict

**About.** §III.1.6, paragraph 1, and Table III.9 (informative), row Typed Reference and note 3, printed page 306; Augments, Implict argument coercion rules, “Implict argument coercion rules”, amending §III.1.6; §III.3.61, Verifiability

Table III.9 describes the implicit starg of a call. Every box of its row for a parameter of typed reference type is marked as invalid, the box for a value type on the stack included, with note 3: "There are special instructions to construct and pass a RefAny." The Verifiability paragraph of starg accepts a value that is verifier-assignable-to the argument's type, and a typed reference is verifier-assignable-to itself. May a typed reference be stored to an argument of type typedref?

**Working choice.** A typed reference may be stored to an argument of type typedref. Table III.9 is informative, and the normative paragraph of starg governs.

**Other readings.**

- The table governs: a store to an argument of type typedref is invalid. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`starg.correct`](rules/starg.md#starg.correct), [`starg.verifiable`](rules/starg.md#starg.verifiable)

## F-113

**Kind.** ambiguous

**About.** §I.12.1.3, the paragraph beginning "Storage locations for floating-point numbers"; §III.1.1.1, the item "Floating-point numbers"; §III.3.61, Description, paragraph 3; §III.3.63, Description, paragraph 2

The Descriptions of starg and stloc say that "Floating-point values are rounded from their native size (type F) to the size associated with the argument", and that of stloc says "argument" too, where it must mean the local variable. §I.12.1.3 says that arguments and local variables hold floating-point numbers in an internal representation, which can have more range and precision than the nominal type. Does the store round to the nominal size?

**Working choice.** The size associated with an argument or a local variable is that of its internal representation, which may be larger than the nominal size.

**Other readings.**

- The store rounds to float32 or float64, as the signature says. Only the value changes. *Effect: it has no established effect on a verdict.*

**Ruling.** None yet.

**Clauses.** None yet. The question is about values and not about types: verification computes the same stack under both readings.

## F-114

**Kind.** conflict

**About.** §I.12.4.1, item 2; §II.13.2, the item on local variables; §I.12.3.2, the item "A local variable array"; §I.12.1.6.2.1, sentence 2, informative; §II.15.4.1.3, the paragraph beginning "If init is specified", and the note after it; §II.25.4.4, the table of flags, row CorILMethod_InitLocals, printed page 286; §III.3.44, Verifiability, sentence 2; §III.3.43, Verifiability, sentence 1

Does the localsinit flag alone make a local variable of value type initialized, so that its address can be loaded? §I.12.4.1 says that with the flag set the local variables array is initialized to 0 for integer and floating-point types, and goes on: "Value types are not initialized by the CLI, but verified code will supply a call to an initializer as part of the method’s entry point code." §II.13.2, on value types, says: "Local variables shall be initialized to zero if the localsinit bit in the method header (§II.25.4.4) is set." §I.12.3.2 says of every local variable: "Local variables are initialized to 0 before entry if the localsinit flag for the method is set".

**Working choice.** The localsinit flag suffices for a local variable of value type too. With localsinit set, ldloca of a local variable of any type loads the address of an initialized value. The same holds for a load: with localsinit set, ldloc of a local variable of value type loads an initialized value, where the other reading makes the load unverifiable until the method has initialized the variable.

**Other readings.**

- §I.12.4.1 governs: for a local variable of value type the flag is not enough, and ldloca is unverifiable until the method has initialized the variable. Against this reading, ldloca is itself the way to give an initializer the address. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`ldloc.init`](rules/ldloc.md#ldloc.init), [`ldloca.init`](rules/ldloca.md#ldloca.init)

## F-021

**Kind.** ambiguous

**About.** §III.3.63, Description, paragraph 1, sentence 2; §III.3.63, Correctness and Verifiability; §I.12.3.2, the item "A local variable array"; §I.8.3.1, sentence 1; §III.1.5, paragraph 1; §III.1.8, paragraph 5; §III.3.61, Correctness, sentence 2

The Description of stloc says that "The type of value shall match the type of the local variable as specified in the current method’s locals signature." It does not say what it is for two types to match, or whether a mismatch makes the instruction invalid. The Correctness paragraph has conditions on the index only, and, unlike that of starg, says nothing of the stores correct CIL allows. The Verifiability paragraph states a condition of its own, with verifier-assignable-to.

**Working choice.** "Shall match" creates no condition of validity. The only condition on the type of the value is the one in the Verifiability paragraph, and a value that fails it makes the instruction unverifiable. This applies convention [C-1](../conventions.md).

**Other readings.**

- "Shall match" is a condition of validity, and a type matches the type of the local variable wherever it is verifier-assignable-to it. A value that is not makes the instruction invalid. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*
- "Shall match" is a condition of validity on the basic types the CLI tracks. An int64 stored to an int32 local variable is invalid; a mismatch between two object types stays unverifiable. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*
- "Shall match" is a condition of validity, and match is narrower than verifier-assignable-to: for example, the two types must be the same. A value whose type is verifier-assignable-to the type of the local variable without matching it then makes the instruction invalid, where the working choice accepts it. Against this reading, §III.1.8 says that verification tests the requirements for correct CIL as well, and the Verifiability paragraph of stloc tests only verifier-assignable-to. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`stloc.verifiable`](rules/stloc.md#stloc.verifiable)

## F-116

**Kind.** ambiguous

**About.** §III.1.8.1.2.2, paragraph 2, its list, and the sentence after the list; §III.3.33, Correctness and Verifiability; §III.3.54, Correctness (the heading has no text) and Verifiability; §III.3.61, Verifiability; §III.3.63, Verifiability

§III.1.8.1.2.2 says that controlled-mutability managed pointers "can only be used in the following ways", lists three, each as an operand of named instructions, and adds: "All other operations (including stobj, stind.*, initobj, and mkrefany) are invalid." Is duplicating such a pointer (dup), dropping it (pop), or storing it to an argument or a local variable (starg, stloc) one of the other operations? The sections of dup and pop say "No additional requirements."

**Working choice.** As the text reads, dup, pop, starg and stloc are among the other operations: each of the four instructions is invalid when the value on top of the stack is a controlled-mutability managed pointer.

**Other readings.**

- The list limits what is done through the pointer and not the moving of the pointer itself. dup and pop of one are accepted. starg and stloc of one are judged by the type of the argument or local variable alone: the pointer is not verifier-assignable-to an ordinary managed pointer type, so starg is still invalid, by the clause on correct stores, and stloc is unverifiable. *Effect: it accepts something the working choice rejects.*
- Dropping the pointer uses it for nothing and does not pass it on: pop alone is accepted. *Effect: it accepts something the working choice rejects.*
- A store is judged by verifier-assignable-to alone: a stloc of a controlled-mutability managed pointer is unverifiable and not invalid. This is what the third draft of the rule for stloc gives when it is applied to these types: it had no clause on these pointers, and its own types did not tell one from another managed pointer. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`stloc.notControlled`](rules/stloc.md#stloc.notControlled), [`starg.notControlled`](rules/starg.md#starg.notControlled), [`dup.notControlled`](rules/dup.md#dup.notControlled), [`pop.notControlled`](rules/pop.md#pop.notControlled), [`box.notControlled`](rules/box.md#box.notControlled), [`stind.valNotControlled`](rules/stind.md#stind.valNotControlled)

## F-117

**Kind.** ambiguous

**About.** §III.1.8.1.4, paragraph 2; §III.3.33, Correctness and Verifiability; §III.3.54, Verifiability

May dup copy, or pop drop, an uninitialized this? §III.1.8.1.4 says that "No operations can be performed on an uninitialized this except for storing into and loading from the object’s fields". The sections of dup and pop say "No additional requirements." The two authors of the judgment method-marks answered differently: author 1's draft refuses both, and author 2's allows both.

**Working choice.** Neither dup nor pop of an uninitialized this is one of the operations §III.1.8.1.4 allows, and both are unverifiable.

**Other readings.**

- Both only move the value. They are allowed, and a copy made by dup is an uninitialized this too. Author 2's draft of the judgment method-marks reads it so: `ldarg.0; dup; call B::.ctor; pop; ret` is then accepted. *Effect: it accepts something the working choice rejects.*
- Dropping the value makes no use of the object: pop alone is allowed. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`dup.early`](rules/dup.md#dup.early), [`pop.early`](rules/pop.md#pop.early)

**Shared definitions.** [`Method.Marks.AfterInstruction`](definitions.md#Codicil.Method.Marks.AfterInstruction)

## F-118

**Kind.** silent

**About.** §III.4.16, Description, paragraph 1; §III.4.16, Stack Transition and Verifiability; §I.8.2.2, Table I.1, row string

What type does verification track for the value ldstr pushes? The section says that the instruction "pushes a new string object", and says nothing of the type in the stack state.

**Working choice.** The class System.String.

**Other readings.**

- An object reference of no more exact type, System.Object. Every later use of the value that needs a System.String is then rejected. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`ldstr.result`](rules/ldstr.md#ldstr.result)

## F-119

**Kind.** ambiguous

**About.** §II.24.2.4, last two paragraphs; §III.1.9, paragraph 1; §III.4.16, Correctness

Can a token with offset 0 in the user string heap name a string literal? §III.1.9 says that "offsets in the heap are numbered zero upwards". §II.24.2.4 says that the first entry of the heap "is the empty 'blob' that consists of the single byte 0x00", and that every string has "an additional terminal byte (so all byte counts are odd, not even)", which the empty blob, with a byte count of zero, has not.

**Working choice.** The empty blob at offset 0 is not a string, and a token with offset 0 is not a valid string literal token. An empty string is a blob of one byte.

**Other readings.**

- The empty blob stands for the empty string, and a token with offset 0 names it. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** None yet. The rule for ldstr takes as input which tokens are valid string literal tokens. This finding is about what that input must hold, and no clause states it.

## F-301

**Kind.** ambiguous

**About.** §I.12.4.1, item 2, sentence 1; §II.11, paragraph 2, sentence 2; §III.3.43, Verifiability, sentence 1; §III.3.43, Description, paragraph 1, sentence 2; §III.3.44, Verifiability, sentence 2; §III.1.8.1.1, paragraph 2, sentence 3

Does a load of a local variable of an object type need the localsinit flag at all? §I.12.4.1 says that "The local variables array always has null for object types and for fields within value types that hold objects", and only then what the flag adds. §II.11 says of a variable that has a class as its type, "for example, by calling a method that has a local variable of a class type", that "the value shall initially be null". So such a variable is never without a value. But the Verifiability paragraph of ldloc makes no exception for it. It asks that the instruction "guarantee that it is not loading an uninitialized value", and names two ways in which the initialization is done: by the localsinit flag, or "by previous instructions (where the CLI performs definite-assignment analysis)". That of ldloca asks the same of "loading the address of an uninitialized value", and names the same two.

**Working choice.** The flag is needed for a local variable of an object type as for any other. The Verifiability paragraphs name the ways in which the initialization is done, and that a variable is null at entry is not one of them. Both authors of the rule for ldloc raised the question, and neither takes the null at entry for an initialization: each asks of such a variable what it asks of any other, on which the two differ (finding F-006).

**Other readings.**

- A local variable of an object type always holds null at entry, so neither ldloc nor ldloca of one ever meets an uninitialized value, and the flag is not needed for it. The reading accepts both instructions on such a variable in a method without localsinit. The condition would then read the variable's type. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`ldloc.init`](rules/ldloc.md#ldloc.init), [`ldloca.init`](rules/ldloca.md#ldloca.init)

## F-302

**Kind.** ambiguous

**About.** §III.3.43, Description, paragraph 1, sentence 4; §III.3.43, the table of forms, row 11 <unsigned int8>; §III.3.43, Correctness, sentence 1; §III.3.38, Description, paragraph 2, sentence 2; §III.3.38, Correctness; §III.3.63, Description, paragraph 1, sentence 3; §III.3.63, Correctness, sentence 1

May the short form name a slot from 0 to 3? §III.3.43 says that "The ldloc.s instruction provides an efficient encoding for accessing local variables 4–255." Its operand is an unsigned int8, which can hold 0 to 3 as well, and the Correctness paragraph asks only that "indx is a valid local index". The sections of ldarg and stloc have the like sentence: "The ldarg.s instruction is an efficient encoding for loading argument numbers 4–255" (§III.3.38), and "the stloc.s instruction provides an efficient encoding for local variables 4–255" (§III.3.63). Both authors of the rule for ldloc raised the question. Neither author of the rules for ldarg and stloc did.

**Working choice.** The short form may name slots 0 to 3. The sentence says what it is efficient for, beside the forms of one byte for the first four slots, and sets no condition on the operand. The short form with an operand from 0 to 3 is judged like every other form that names the slot.

**Other readings.**

- "4–255" is the range of the operand: the short form with an operand from 0 to 3 is not correct CIL. The reading rejects ldloc.s 0, ldarg.s 0 and stloc.s 0, which the working choice does not reject on that ground. A rule would then have to take the form of the instruction, which the library's instructions do not keep. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`ldloc.index`](rules/ldloc.md#ldloc.index), [`stloc.index`](rules/stloc.md#stloc.index), [`ldarg.index`](rules/ldarg.md#ldarg.index)

## F-303

**Kind.** conflict

**About.** §III.3.43, Correctness, sentence 2, and the rationale after it; §III.3.44, Correctness, sentence 2, and the rationale after it; §III.3.63, Correctness, sentence 2, and the rationale after it; §II.23.2.6, the paragraph on Count, sentence 2

How many local variables can a method have? §III.3.43 says that "indx shall lie in the range 0–65534 inclusive (specifically, 65535 is not valid)". Its rationale is that "likely implementations will use a 2-byte integer to track both a local’s index, as well as the total number of locals for a given method", which leaves room for 65535 local variables, the last with index 65534. The sections of ldloca and stloc give the same range and the same rationale. §II.23.2.6 says of Count, the number of local variables in a locals signature: "It can be any number between 1 and 0xFFFE." That is at most 65534 local variables, the last with index 65533. So the last index that the three sections admit is one that no local variable can have. Author 2 of the judgment method-flow, who did not see this finding, had a clause that a signature declares between 1 and 65534 local variables, which is the working choice. It is a condition on the input and not on the judgment.

**Working choice.** §II.23.2.6 says what a locals signature may hold: at most 0xFFFE local variables. The range in the three sections is a condition of its own, and index 65534 fails because no local variable has it. Both authors of the rule for ldloc raised the question, and both answered so.

**Other readings.**

- A method may have 65535 local variables, as the range and its rationale suppose. An instruction that names index 65534 is then correct in such a method. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** None yet. The rules for ldloc, ldloca and stloc take the types of the local variables as input. This finding is about how many that input may hold, and no clause states it. The judgment on control flow in a whole method takes the method as decoded, and does not state it either.

## F-304

**Kind.** conflict

**About.** §II.25.4.4, the table of flags, row CorILMethod_InitLocals, printed page 286; §II.15.4.1.3, the paragraph beginning "If init is specified"; §II.13.2, the item on local variables; §I.12.4.1, item 2

Does the localsinit flag run constructors when a method is entered? The table of §II.25.4.4 describes the flag as "Call default constructor on all local variables." §II.15.4.1.3 says of the init keyword that "the variables are initialized to their default values according to their type: reference types are initialized to null and value types are zeroed out", §II.13.2 that "Local variables shall be initialized to zero if the localsinit bit in the method header (§II.25.4.4) is set", and §I.12.4.1 that "Value types are not initialized by the CLI". Author 2 of the rule for ldloc raised the question. Author 1 quotes the row of the table among the passages by which the flag initializes every local variable, and does not ask it.

**Working choice.** No constructor runs. The flag gives each local variable the default value of its type: null, or zero.

**Other readings.**

- The flag calls the default constructor of each local variable's type, as the table says. The type of a value loaded, and whether the flag is set, stay the same. *Effect: it has no established effect on a verdict.*

**Ruling.** None yet.

**Clauses.** None yet. The question is about what happens when a method is entered, and not about types. No verdict of the rules written so far depends on it: they read whether the flag is set, and not what it does.

## F-007

**Kind.** silent

**About.** §III.1.5, paragraph 1 and the tables; §I.12.1, the sentence beginning "User-defined value types can appear"; §I.8.2.1.1, the paragraph on System.TypedReference, sentence 2; Augments, Ref Fields, “I.8.2.1.1 Managed pointers and related types”, amending §I.8.2.1.1

The operand type tables have rows and columns for six types. Neither a user-defined value type nor a typed reference on the stack has a row or column. §I.12.1 says of user-defined value types that "the only built-in operations on them are those that compute their address and copy them between the stack and memory", which leaves arithmetic, the bitwise operations, shifts, comparison and conversion out. But no place says whether one of these instructions applied to such an operand is invalid or only unverifiable. Of a typed reference §I.8.2.1.1 says that "Typed references have the same restrictions as byrefs", and the augments document, under "Ref Fields", rewords that sentence to call them byref-like types. Neither passage says what any of these instructions does with a typed reference. Neither author recorded the question, and both drafts give the working choice.

**Working choice.** An operand whose type has no row or column in the table makes the instruction invalid, like a box marked ✗. This applies convention [C-2](../conventions.md).

**Other readings.**

- Such an operand makes the instruction unverifiable, and not invalid: the tables mark what is invalid, and they do not mark this. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`add.operands`](rules/add.md#add.operands), [`sub.operands`](rules/sub.md#sub.operands), [`mul.operands`](rules/mul.md#mul.operands), [`bitAnd.operands`](rules/and.md#bitAnd.operands), [`bitOr.operands`](rules/or.md#bitOr.operands), [`bitXor.operands`](rules/xor.md#bitXor.operands), [`shl.operands`](rules/shl.md#shl.operands), [`ceq.operands`](rules/ceq.md#ceq.operands), [`conv.operand`](rules/conv.md#conv.operand), [`beq.operands`](rules/beq.md#beq.operands), [`bge.operands`](rules/bge.md#bge.operands), [`bgeUn.operands`](rules/bge.un.md#bgeUn.operands), [`bgt.operands`](rules/bgt.md#bgt.operands), [`bgtUn.operands`](rules/bgt.un.md#bgtUn.operands), [`ble.operands`](rules/ble.md#ble.operands), [`bleUn.operands`](rules/ble.un.md#bleUn.operands), [`blt.operands`](rules/blt.md#blt.operands), [`bltUn.operands`](rules/blt.un.md#bltUn.operands), [`bneUn.operands`](rules/bne.un.md#bneUn.operands)

**Shared definitions.** [`Numeric.KindOf`](definitions.md#Codicil.Numeric.KindOf)

## F-120

**Kind.** ambiguous

**About.** §III.1.8.1.4, paragraph 2; §III.1.8, paragraphs 4-5; §III.3.21, Correctness and Verifiability; §III.3.27, Correctness and Verifiability

May an uninitialized this be an operand of one of these instructions? §III.1.8.1.4 says that "No operations can be performed on an uninitialized this except for storing into and loading from the object’s fields". The sections of the instructions state no exception for a constructor. The question decides whether ceq may compare the reference, with a null for example. For the other instructions an object reference is rejected in any case, and the question adds a failed clause. Findings F-103, F-104, F-108, F-110 and F-117 ask the same of the loads and stores.

**Working choice.** Every instruction that takes the value as an operand is an operation on it, and fails a verifiability clause, as in the working choice of finding F-117 for dup and pop. The sentence is about what the verification algorithm does, so the failure makes the code unverifiable and not invalid, unless another clause makes it invalid.

**Other readings.**

- Comparing or converting the reference does nothing to the object, and is allowed. In a constructor, before the base class constructor is called, ldarg.0, ldnull and ceq are then accepted. Author 1's draft gives this answer and does not mention the question. *Effect: it accepts something the working choice rejects.*
- The prohibition is a condition of correct CIL: the instruction is invalid. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`add.initialized`](rules/add.md#add.initialized), [`sub.initialized`](rules/sub.md#sub.initialized), [`mul.initialized`](rules/mul.md#mul.initialized), [`bitAnd.initialized`](rules/and.md#bitAnd.initialized), [`bitOr.initialized`](rules/or.md#bitOr.initialized), [`bitXor.initialized`](rules/xor.md#bitXor.initialized), [`shl.initialized`](rules/shl.md#shl.initialized), [`ceq.initialized`](rules/ceq.md#ceq.initialized), [`conv.initialized`](rules/conv.md#conv.initialized)

## F-121

**Kind.** ambiguous

**About.** §III.1.5, paragraph 1 ("The types tracked by the CLI are: int32, int64, native int, F, O, and &."); §III.1.1, the list of basic CLI types ("Pointer types ( native unsigned int and &) without distinction as to the type pointed to."); §II.14.5, the note; §I.8.9, paragraph 1 ("pointers including function pointers"); §II.14.6, the list of the delegate methods, item 1 (the instance constructor); §I.8.2.2, Table I.1, the row of native int; §III.4.21, Correctness, and Verifiability, the rules for creating a delegate; §III.3.41, Description, paragraph 1 and the note; §III.3.41, Verifiability; §III.3.20, Verifiability, item a; §I.12.1.1.1, last paragraph; §I.8.9, the note after the list of explicit type definers; §III.1.8.1.2.1, the informative table, row "Method pointer"

ldftn pushes a method pointer, and "Verification tracks the method signature" of it (§III.3.41); the informative table of §III.1.8.1.2.1 has "Same type" for it in the stack state. So it is on the stack with a type of its own. Which of the six types that the CLI tracks is it, for the operand type tables? For native int: §III.1.1 lists among the basic CLI types "Pointer types ( native unsigned int and &) without distinction as to the type pointed to"; and the note of §II.14.5, which is informative, says: "Like other pointers, method pointers are compatible with unsigned int64 on 64-bit architectures, and with unsigned int32 and on 32-bit architectures. The preferred usage, however, is unsigned native int, which works on both 32- and 64-bit architectures." §I.8.9 opens by counting function pointers among pointers: "Implicit types (e.g., built-in types, arrays, and pointers including function pointers) are defined when they are used." And §II.14.6 gives the constructor of a delegate a second parameter "having type System.IntPtr", which Table I.1 gives as the name of native int in the class library, and says that "the second argument shall be a method pointer to the method to be called". The Correctness paragraph of newobj asks, of every constructor, "that the arguments on the stack are assignable-to (§I.8.7.3) the parameters of the constructor" (§III.4.21). Taken together, correct CIL passes a method pointer for a parameter of type native int, though no rule of §I.8.7.3 relates the two types. But §III.4.21 has verification rules of its own for the creation of a delegate. So the passage shows that a method pointer is passed where a native int is declared, and not what arithmetic on one means. Against it: the instruction pushes a pointer to native code "or to some other implementation-specific description of method", and the note of §III.3.41 says that this "can be an address (as specified), a data structure that contains the address, or any value that can be used to compute the address"; the last paragraph of §I.12.1.1.1 translates unmanaged pointers into native unsigned int and does not name method pointers; for calli, verification checks that "the tracked type of ftn is a method signature" (§III.3.20); and the note in §I.8.9 lists "Pointer types, function pointer types, and value types" as three things. No passage says what arithmetic, comparison or conversion of a method pointer means. The two authors answered differently.

**Working choice.** It is none of the six. As an operand of these instructions it is invalid: no source says what the instruction would mean. This applies convention [C-2](../conventions.md).

**Other readings.**

- Author 1's: it is a native int for the tables. It is accepted wherever a native int is, and the result is what the table gives for a native int. ceq of two method pointers is then accepted, and so is conv.u of one. *Effect: it accepts something the working choice rejects.*
- It is a native int for correctness, but verification tracks it as another type, and every use of it that is correct for a native int is unverifiable. A use that is invalid for a native int stays invalid. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`add.operands`](rules/add.md#add.operands), [`sub.operands`](rules/sub.md#sub.operands), [`mul.operands`](rules/mul.md#mul.operands), [`bitAnd.operands`](rules/and.md#bitAnd.operands), [`bitOr.operands`](rules/or.md#bitOr.operands), [`bitXor.operands`](rules/xor.md#bitXor.operands), [`shl.operands`](rules/shl.md#shl.operands), [`ceq.operands`](rules/ceq.md#ceq.operands), [`conv.operand`](rules/conv.md#conv.operand), [`initobj.address`](rules/initobj.md#initobj.address), [`ldflda.objKind`](rules/ldflda.md#ldflda.objKind), [`stfld.objKind`](rules/stfld.md#stfld.objKind), [`ldobj.address`](rules/ldobj.md#ldobj.address), [`stind.address`](rules/stind.md#stind.address), [`newarr.count`](rules/newarr.md#newarr.count), [`stelem.index`](rules/stelem.md#stelem.index), [`brfalse.operand`](rules/brfalse.md#brfalse.operand), [`brtrue.operand`](rules/brtrue.md#brtrue.operand), [`beq.operands`](rules/beq.md#beq.operands), [`bge.operands`](rules/bge.md#bge.operands), [`bgeUn.operands`](rules/bge.un.md#bgeUn.operands), [`bgt.operands`](rules/bgt.md#bgt.operands), [`bgtUn.operands`](rules/bgt.un.md#bgtUn.operands), [`ble.operands`](rules/ble.md#ble.operands), [`bleUn.operands`](rules/ble.un.md#bleUn.operands), [`blt.operands`](rules/blt.md#blt.operands), [`bltUn.operands`](rules/blt.un.md#bltUn.operands), [`bneUn.operands`](rules/bne.un.md#bneUn.operands), [`switch.operand`](rules/switch.md#switch.operand), [`call.calls.thisCorrect`](rules/call.md#call.calls.thisCorrect), [`call.calls.correct`](rules/call.md#call.calls.correct), [`callvirt.calls.thisCorrect`](rules/callvirt.md#callvirt.calls.thisCorrect), [`callvirt.calls.correct`](rules/callvirt.md#callvirt.calls.correct), [`ldind.address`](rules/ldind.md#ldind.address)

**Shared definitions.** [`Numeric.KindOf`](definitions.md#Codicil.Numeric.KindOf), [`Branches.KindIn`](definitions.md#Codicil.Branches.KindIn)

## F-122

**Kind.** ambiguous

**About.** §III.1.5, paragraph 1 and Tables III.2, III.4, III.5, III.6 and III.8; §I.12.1.1.1, last paragraph ("these types are translated into type native unsigned int for use by the VES"); §III.1.1.5.1, paragraphs 1-2 ("this is, in fact, how they are treated by the CLI"; "can be used in any way that an integer can be used")

Which row and column of the tables is that of an unmanaged pointer that is still an unmanaged pointer type on the stack? Such a type is on the stack only under one reading of the library's finding F-011 (`Reading.unmanagedAsOwnType`). Under its working choice, and under its other reading, a value loaded from a location of unmanaged pointer type is a native int, and the question does not arise.

**Working choice.** Those of native int. The CLI treats these pointers as unsigned integers of native size, whatever type verification keeps for them. Finding F-123 has the separate question of arithmetic on them. Both authors answered so.

**Other readings.**

- The tables ask for a numeric type on the stack, and an unmanaged pointer type is none: the bitwise or of such a pointer and an int32 is invalid. *Effect: it rejects something the working choice accepts.*
- Every operation of these instructions on such a pointer that is otherwise correct is unverifiable, the comparison of two addresses included. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`add.operands`](rules/add.md#add.operands), [`sub.operands`](rules/sub.md#sub.operands), [`mul.operands`](rules/mul.md#mul.operands), [`bitAnd.operands`](rules/and.md#bitAnd.operands), [`bitOr.operands`](rules/or.md#bitOr.operands), [`bitXor.operands`](rules/xor.md#bitXor.operands), [`shl.operands`](rules/shl.md#shl.operands), [`ceq.operands`](rules/ceq.md#ceq.operands), [`conv.operand`](rules/conv.md#conv.operand), [`initobj.address`](rules/initobj.md#initobj.address), [`ldflda.objKind`](rules/ldflda.md#ldflda.objKind), [`stfld.objKind`](rules/stfld.md#stfld.objKind), [`ldobj.address`](rules/ldobj.md#ldobj.address), [`stind.address`](rules/stind.md#stind.address), [`newarr.count`](rules/newarr.md#newarr.count), [`stelem.index`](rules/stelem.md#stelem.index), [`brtrue.operand`](rules/brtrue.md#brtrue.operand), [`beq.operands`](rules/beq.md#beq.operands), [`bge.operands`](rules/bge.md#bge.operands), [`bgeUn.operands`](rules/bge.un.md#bgeUn.operands), [`bgt.operands`](rules/bgt.md#bgt.operands), [`bgtUn.operands`](rules/bgt.un.md#bgtUn.operands), [`ble.operands`](rules/ble.md#ble.operands), [`bleUn.operands`](rules/ble.un.md#bleUn.operands), [`blt.operands`](rules/blt.md#blt.operands), [`bltUn.operands`](rules/blt.un.md#bltUn.operands), [`bneUn.operands`](rules/bne.un.md#bneUn.operands), [`switch.operand`](rules/switch.md#switch.operand), [`call.calls.thisCorrect`](rules/call.md#call.calls.thisCorrect), [`call.calls.correct`](rules/call.md#call.calls.correct), [`callvirt.calls.thisCorrect`](rules/callvirt.md#callvirt.calls.thisCorrect), [`callvirt.calls.correct`](rules/callvirt.md#callvirt.calls.correct), [`ldind.address`](rules/ldind.md#ldind.address)

**Shared definitions.** [`Numeric.KindOf`](definitions.md#Codicil.Numeric.KindOf), [`Branches.KindIn`](definitions.md#Codicil.Branches.KindIn)

## F-123

**Kind.** ambiguous

**About.** §III.1.1.5, the list, and the sentence after it ("None of these operations is allowed in verifiable code."); §III.1.1.5, the paragraph after that sentence ("performing arithmetic on them can endanger the memory safety of the system (hence it is not verifiable)"); §III.1.1.5.1, paragraph 2 ("can be used in any way that an integer can be used"); §III.1.5, Table III.2, the row and the column of native int; §I.8.9.2, paragraph 2; §III.1.8.1.1, the paragraph on data values ("uses only type assignments")

§III.1.1.5 defines adding an integer to a pointer, subtracting an integer from one, and subtracting two pointers, and says: "None of these operations is allowed in verifiable code." Table III.2 has no box for unmanaged pointers apart from those of native int, which are not shaded. How far does the ban reach where an operand of add or sub is an unmanaged pointer? For a pointer that has become a native int on the stack, the type does not tell. For one that a reading of finding F-011 keeps as its own type, it does. The unverifiable add is the effect that finding F-011 describes for that reading, and observation request OR-016 has the case.

**Working choice.** add and sub are unverifiable if the type of an operand is an unmanaged pointer type, unless another clause makes them invalid. The type of an operand that is a native int says nothing of where the value came from, and no clause asks. Author 2's draft has this condition.

**Other readings.**

- Author 1's draft: the unshaded boxes of native int hold for such an operand too, so that add of an int32 to it is verifiable. *Effect: it accepts something the working choice rejects.*
- The ban follows the value: verification records that a native int was loaded as an unmanaged pointer, and an otherwise correct add or sub of it is unverifiable. Against this reading, §III.1.8.1.1 says that the algorithm "uses only type assignments". *Effect: it rejects something the working choice accepts.*
- Some of these uses are not correct CIL either: an integer minus an unmanaged pointer, which §III.1.1.5 says "is not permitted", and arithmetic that is not known to stay within one array or object, for which alone the operations are defined. They are invalid, and not only unverifiable. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`add.addresses`](rules/add.md#add.addresses), [`sub.addresses`](rules/sub.md#sub.addresses)

**Shared definitions.** [`Numeric.ExplicitAddress`](definitions.md#Codicil.Numeric.ExplicitAddress)

## F-124

**Kind.** conflict

**About.** §II.14.4, the list of arithmetic operations, last item; §III.1.1.5, the list, items 2 and 3; §III.1.5, Table III.2, native int with &, in both orders

§III.1.1.5 and §II.14.4 say that "Two pointers, regardless of kind, can be subtracted", the one from the other. An unmanaged pointer is a native int in Table III.2. The box for & minus native int gives &, as for an offset, and the box for native int minus & does not list sub. Does the sentence allow an unmanaged and a managed pointer to be subtracted in both orders?

**Working choice.** The table decides. native int minus & is invalid. & minus native int is the subtraction of an offset, and unverifiable. The sentence before it in §III.1.1.5 agrees for an integer: "Note that subtracting a pointer from an integer is not permitted."

**Other readings.**

- Both orders are correct where the native int is an unmanaged pointer, with a signed integer as the result, and both are unverifiable. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`sub.table`](rules/sub.md#sub.table)

## F-125

**Kind.** conflict

**About.** §I.12.1.4, paragraph 1, sentence 4, informative ("managed pointer (types & and O)"); §III.1.1.4, sentences 1-2 ("There are no arithmetic instructions that allow object references as operands"); §III.1.5, Table III.2, the row and the column of O

The informative §I.12.1.4 says: "Addition and subtraction allow an integer to be added to or subtracted from a managed pointer (types & and O)." §III.1.1.4 says that no arithmetic instruction allows an object reference, and every box of Table III.2 in the row and the column of O is marked ✗.

**Working choice.** add and sub of an object reference are invalid. The table and §III.1.1.4 agree, and the other text is informative.

**Other readings.**

- O is treated as & is, for an offset. The boxes for & and an integer are shaded, so add and sub of an object reference and an integer are then correct and unverifiable, where the working choice makes them invalid. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`add.table`](rules/add.md#add.table), [`sub.table`](rules/sub.md#sub.table)

## F-126

**Kind.** conflict

**About.** §I.12.1.4, paragraph 1, sentence 3, informative ("Binary operations other than addition and subtraction require that both operands be of the same type."); §III.1.1.1, the items "4-byte integers", "Native-size integers" and "8-byte integers"; §III.1.5, Tables III.2, III.4, III.5 and III.6, the boxes for two different types

The informative §I.12.1.4 says that binary operations other than add and sub "require that both operands be of the same type". The tables admit int32 with native int for mul, and, or, xor and ceq, native int with & for ceq, and a shift of any of the three integer types by an int32 or a native int. The branches on two operands read the same table as ceq, and the question is the same for them.

**Working choice.** The tables decide. Each instruction's section refers to its table, and §III.1.1.1 agrees: "Native-size integers can be combined with 4-byte integers using any of the normal arithmetic instructions".

**Other readings.**

- Two operands of different types make mul, and, or, xor, shl, ceq and the branches on two operands invalid. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`mul.table`](rules/mul.md#mul.table), [`bitAnd.table`](rules/and.md#bitAnd.table), [`bitOr.table`](rules/or.md#bitOr.table), [`bitXor.table`](rules/xor.md#bitXor.table), [`shl.table`](rules/shl.md#shl.table), [`ceq.table`](rules/ceq.md#ceq.table), [`beq.table`](rules/beq.md#beq.table), [`bge.table`](rules/bge.md#bge.table), [`bgeUn.table`](rules/bge.un.md#bgeUn.table), [`bgt.table`](rules/bgt.md#bgt.table), [`bgtUn.table`](rules/bgt.un.md#bgtUn.table), [`ble.table`](rules/ble.md#ble.table), [`bleUn.table`](rules/ble.un.md#bleUn.table), [`blt.table`](rules/blt.md#blt.table), [`bltUn.table`](rules/blt.un.md#bltUn.table), [`bneUn.table`](rules/bne.un.md#bneUn.table)

## F-127

**Kind.** conflict

**About.** §III.3.58, Description, sentences 1, 2 and 4; §III.3.58, Correctness and Verifiability ("See Table 5: Integer Operations."); §III.1.5, the paragraph before Table III.5, sentence 6 ("The shl and shr instructions return the same type as their first operand, and their second operand shall be of type int32 or native int."); §III.1.5, Table III.5 and Table III.6

The Description of shl sends the reader to Table III.6 for "which operand types are allowed, and their corresponding result type". Its Correctness and Verifiability paragraph says "See Table 5: Integer Operations." The two tables differ on four pairs (`integerTable_shiftTable_differ`). For int32 shifted by native int, Table III.6 gives int32 and Table III.5 native int. For int64 shifted by int32 or by native int, Table III.6 gives int64 and Table III.5 has ✗. For int64 shifted by int64, Table III.6 has ✗ and Table III.5 gives int64. The paragraph that introduces Table III.5 states in words the rule of Table III.6.

**Working choice.** Table III.6. The Description names it for these two questions, and the sentences in words agree with it. Only the grid of Table III.5 does not, and that table is introduced for other instructions.

**Other readings.**

- Table III.5 decides which pairs are allowed: int64 shifted by an int32 or by a native int is invalid. *Effect: it rejects something the working choice accepts.*
- Table III.5 decides which pairs are allowed: int64 shifted by an int64 is accepted, and gives int64. *Effect: it accepts something the working choice rejects.*
- Table III.5 decides the result: int32 shifted by a native int gives a native int, and not an int32. shl itself is accepted alike. What a later instruction makes of the result was looked at for the instructions of this library and for those still to come in the first slice, from their sections. Wherever the condition is verifier-assignable-to or assignable-to, the two results do the same: each is assignable-to the other (`int32_native_both`), and the relations are transitive. So it is for the stores to an argument, a local variable or a field, for the arguments of a call and for ret. The tables of these families differ on the two only for ceq, beq and bne.un with a &: unverifiable for a native int, invalid for an int32. A store to an argument of managed pointer type is likewise correct for a native int only, and unverifiable. So is ldind, whose address may be a native int. newarr and stelem.ref name both types. In each of these cases the difference is between invalid and unverifiable. endfilter is the case that makes this reading reject more. §III.3.34 says that its value "shall be of type int32", and that "The stack shall contain exactly one item (of type int32)." On those words as printed, the native int that this reading has shl push is rejected there, where the int32 of the working choice is accepted. The rule for endfilter does so (`Endfilter.lean`). Two sections do not settle the matter for themselves: §III.3.18 says of brtrue "value (of type native int)", where §III.3.17 names both types for brfalse, and §III.3.66 gives no type for the value that switch takes. The rules for the three accept both types (findings F-204 and F-207). *Effect: it rejects something the working choice accepts.*
- Only what both tables admit is allowed: every shift of an int64 is invalid. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`shl.table`](rules/shl.md#shl.table), [`shl.result`](rules/shl.md#shl.result)

**Shared definitions.** [`Numeric.ShiftTable`](definitions.md#Codicil.Numeric.ShiftTable)

## F-128

**Kind.** ambiguous

**About.** §III.3.21, Verifiability ("There are no additional verification requirements."); §III.3.21, Correctness; §III.1.5, the paragraph before Table III.4, and the shaded boxes of the table

The Verifiability paragraph of ceq says that "There are no additional verification requirements". The Correctness paragraph names Table III.4, in which the boxes for native int with & are shaded, and "Shaded boxes boxes indicate a CIL instruction that is not verifiable". Is ceq of a native int and a managed pointer unverifiable?

**Working choice.** Yes. "Additional" means beyond the table, and the shading is part of the table. Both authors answered so.

**Other readings.**

- Every correct ceq is verifiable, that of a native int and a managed pointer included. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`ceq.verifiable`](rules/ceq.md#ceq.verifiable)

## F-129

**Kind.** ambiguous

**About.** §III.1.5, paragraph 1 ("The types tracked by the CLI are: int32, int64, native int, F, O, and &."); §I.12.3.2.1, the list of what the evaluation stack holds; §I.8.7, Definitions, "A type T is a reference type if and only if", and the note after it ("generic parameters are not reference types"); §III.1.8.1.1, the item on generic parameters, and the paragraph "In the verification semantics"; §III.4.1, Description, paragraph 1 and the paragraph on a generic parameter; §I.8.2.4, paragraph 1 ("A boxed type is an object type and a boxed value is an object."); §III.1.1, the list of basic CLI types ("Object references (O) without distinction between the type of object referenced.")

A value whose type is a generic parameter is on the stack with that type. When the program runs it may be an int32, an object reference or a value of a value type. The standard does not say which of the six types it counts as for the tables. The box instruction turns it into a value of type "boxed" !0, which is an object reference whatever the instantiation: a new object; or the reference it was; or, for a nullable type without a value, null ("a null reference is pushed onto the stack", §III.4.1).

**Working choice.** The unboxed value is none of the six, and as an operand it is invalid: the sources do not say what the instruction would mean. The boxed value is an O. This applies convention [C-2](../conventions.md).

**Other readings.**

- The unboxed value is a correct operand whose meaning depends on the instantiation, and the instruction is unverifiable. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*
- A generic parameter that its constraints show to be a reference type is an O. ceq of two such values, or of one and a null, is then accepted. *Effect: it accepts something the working choice rejects.*
- Recorded by author 2, who did not take it: a boxed generic parameter is not known to be of an object class, and is no O either. ceq of one and a null is then rejected. Against it, §I.8.2.4 says that "A boxed type is an object type and a boxed value is an object", and §III.1.1 lists "Object references (O) without distinction between the type of object referenced". *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`add.operands`](rules/add.md#add.operands), [`sub.operands`](rules/sub.md#sub.operands), [`mul.operands`](rules/mul.md#mul.operands), [`bitAnd.operands`](rules/and.md#bitAnd.operands), [`bitOr.operands`](rules/or.md#bitOr.operands), [`bitXor.operands`](rules/xor.md#bitXor.operands), [`shl.operands`](rules/shl.md#shl.operands), [`ceq.operands`](rules/ceq.md#ceq.operands), [`conv.operand`](rules/conv.md#conv.operand), [`isinst.object`](rules/isinst.md#isinst.object), [`ldflda.objKind`](rules/ldflda.md#ldflda.objKind), [`stfld.objKind`](rules/stfld.md#stfld.objKind), [`newarr.count`](rules/newarr.md#newarr.count), [`stelem.index`](rules/stelem.md#stelem.index), [`stelem.object`](rules/stelem.md#stelem.object), [`brfalse.operand`](rules/brfalse.md#brfalse.operand), [`brtrue.operand`](rules/brtrue.md#brtrue.operand), [`beq.operands`](rules/beq.md#beq.operands), [`bge.operands`](rules/bge.md#bge.operands), [`bgeUn.operands`](rules/bge.un.md#bgeUn.operands), [`bgt.operands`](rules/bgt.md#bgt.operands), [`bgtUn.operands`](rules/bgt.un.md#bgtUn.operands), [`ble.operands`](rules/ble.md#ble.operands), [`bleUn.operands`](rules/ble.un.md#bleUn.operands), [`blt.operands`](rules/blt.md#blt.operands), [`bltUn.operands`](rules/blt.un.md#bltUn.operands), [`bneUn.operands`](rules/bne.un.md#bneUn.operands), [`switch.operand`](rules/switch.md#switch.operand), [`throw.operand`](rules/throw.md#throw.operand), [`endfilter.operand`](rules/endfilter.md#endfilter.operand), [`call.argument0`](rules/call.md#call.argument0), [`method-flow.sameKinds`](judgments/method-flow.md#method-flow.sameKinds)

**Shared definitions.** [`Numeric.KindOf`](definitions.md#Codicil.Numeric.KindOf), [`Branches.KindIn`](definitions.md#Codicil.Branches.KindIn), [`Call.Bound`](definitions.md#Codicil.Call.Bound), [`Method.Flow.SlotKindOf`](definitions.md#Codicil.Method.Flow.SlotKindOf)

## F-130

**Kind.** conflict

**About.** §III.1.1.4, sentence 3 ("There are no conversion operations defined on object references."); §III.1.5, Table III.8, the column of O, and footnote 4; §I.12.1.1.2, paragraph 1 ("the number of specified operations is severely limited"); §I.12.1.5, the list of what object references can be, informative; §III.3.27, Correctness and Verifiability

§III.1.1.4 says that no conversion operation is defined on object references. Table III.8, to which the Correctness paragraph of conv refers, admits an O for the conversions to int64, unsigned int64, native int and native unsigned int, in shaded boxes ("Stop GC tracking").

**Working choice.** The table: these conversions are correct and unverifiable. It is the more particular text, and says what they do. Both authors answered so.

**Other readings.**

- §III.1.1.4: a conversion of an object reference is invalid. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`conv.table`](rules/conv.md#conv.table), [`conv.verifiable`](rules/conv.md#conv.verifiable)

**Shared definitions.** [`Numeric.ConversionTable`](definitions.md#Codicil.Numeric.ConversionTable)

## F-131

**Kind.** ambiguous

**About.** §III.1.1.5.2, the items on converting a managed pointer, and the cases a to d; §I.12.3.2.1, last item ("A managed pointer (type &) can be explicitly converted to an unmanaged pointer (type native unsigned int ), although this is not verifiable"); §III.1.5, Table III.8, the column of &; §III.3.27, Correctness and Verifiability; Augments, Transient pointers, “Transient pointers”, amending §III.3.39; Augments, Transient pointers, “Transient pointers”, amending §III.3.44

§III.1.1.5.2 says that "Managed pointers that do not point to managed memory can be converted (using conv.u or conv.ovf.u) into unmanaged pointers, but this is not verifiable", and lists when the conversion is safe. Table III.8 admits & for four targets, in shaded boxes: int64, unsigned int64, native int and native unsigned int. Do the words on conv.u limit the table?

**Working choice.** No: all four boxes hold, and each conversion is correct and unverifiable. The passage on safety is about what may be done with the address afterwards.

**Other readings.**

- Of these four targets only native unsigned int is allowed: conv.i, conv.i8 and conv.u8 of a managed pointer are invalid. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*
- The conversion is correct only where the pointer is known not to point to managed memory, or where another of the safe cases holds. Otherwise it is invalid. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`conv.table`](rules/conv.md#conv.table), [`conv.verifiable`](rules/conv.md#conv.verifiable)

**Shared definitions.** [`Numeric.ConversionTable`](definitions.md#Codicil.Numeric.ConversionTable)

## F-132

**Kind.** conflict

**About.** §III.3.27, Description, paragraph 2, last sentence ("If the result is smaller than an int32, then the value is sign-extended to fill the slot."); §III.1.5, Table III.8, footnote 1; §III.1.1.1, the item "Short integers", the paragraph beginning "Convert instructions that yield short integer values"

The Description of conv says that a result smaller than an int32 is sign-extended. Footnote 1 of Table III.8 says that it "is zero extended (if the result type is unsigned)", and §III.1.1.1 that "the more significant bits are all zero for the unsigned conversions". Which holds for conv.u2?

**Working choice.** Zero extension: two passages speak of the unsigned conversions by name.

**Other readings.**

- Sign extension, as the Description says. The result is an int32 either way. *Effect: it has no established effect on a verdict.*

**Ruling.** None yet.

**Clauses.** None yet. No clause cites this finding. It is about the value that conv.u2 computes. The rules track types, and conv.u2 pushes an int32 under both readings.

**Shared definitions.** [`Numeric.ConversionTable`](definitions.md#Codicil.Numeric.ConversionTable)

## F-133

**Kind.** ambiguous

**About.** §III.3.58, Description, sentence 3 ("The return value is unspecified if shiftAmount is greater than or equal to the width of value."); §III.1.5, the paragraph before Table III.6 ("If the “Shift-By” operand is larger than the width of the “To-Be-Shifted” operand, then the results are unspecified.")

What is the result of a shift by exactly the width of the value? §III.3.58 counts it among the unspecified results. The paragraph before Table III.6 speaks only of a larger shift.

**Working choice.** It is unspecified, as the section of the instruction says.

**Other readings.**

- Only the result of a larger shift is unspecified. *Effect: it has no established effect on a verdict.*

**Ruling.** None yet.

**Clauses.** None yet. No clause cites this finding. It is about a value: verification "does not take advantage of any data values" (§III.1.8.1.1), so no clause limits the shift.

## F-134

**Kind.** conflict

**About.** §III.1.5, Table III.4, the box O by O and footnote 2 ("cgt.un is allowed and verifiable on ObjectRefs (O)."); §III.1.5, the paragraph before Table III.4 ("Boxes with a list of instructions are valid only for those instructions."); §III.1.1.4, sentence 2 ("the only comparison operations permitted are equality and inequality between two object references"); §III.3.23, Description

The box of Table III.4 for two object references lists beq, bne.un and ceq, and a box with a list is valid only for the instructions listed. Its footnote says that cgt.un is allowed there too. §III.1.1.4 permits equality and inequality only. §III.3.23 says what cgt.un computes "for floating-point numbers" and "for integer values", and names no case for object references. Until 2026-12-22 this finding also held a question on two managed pointers, which is now finding F-224.

**Working choice.** The footnote is part of the box it is attached to: cgt.un is admitted and verifiable for two object references (`CompareBox.Admits`).

**Other readings.**

- The printed list alone: cgt.un on two object references is invalid. Author 1's reading of the table for one instruction gave this. *Effect: it rejects something the working choice accepts.*

**Ruling.** [R-003](../../RULINGS.md#r-003).

**Clauses.** None yet. No clause cites this finding. The library has no rule for cgt.un, and no rule reads the box for that instruction.

**Shared definitions.** [`Numeric.ComparisonTable`](definitions.md#Codicil.Numeric.ComparisonTable)

## F-135

**Kind.** ambiguous

**About.** §III.3.27, Description, paragraph 3, the sentence on conv.r.un; §III.1.5, Table III.8, the row "All Float Types", column F

May conv.r.un take a floating-point value? The row "All Float Types" admits F. The Description says that conv.r.un "takes an integer off the stack".

**Working choice.** It takes an integer only. The sentence is about that instruction alone.

**Other readings.**

- The row alone decides, and conv.r.un of an F is accepted. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** None yet. No clause cites this finding. The library has no rule for conv.r.un.

## F-136

**Kind.** conflict

**About.** §III.1.5, Table III.8, the box for int64 from int32 ("Sign extend"); §III.3.29, Description, paragraph 1, last sentence; Augments, Unsigned data conversion with overflow detection, “III.3.19, conv.ovf.to type.un (page 354)”, amending §III.3.29

Table III.8 is used for conv.ovf.i8.un as well, and its box for int64 from int32 says "Sign extend". But that instruction treats the value as unsigned, and the augments document says that the integer "is reinterpreted as an unsigned value before the conversion".

**Working choice.** The box is transcribed as printed. For conv.ovf.i8.un the amended Description governs.

**Other readings.**

- The box holds for conv.ovf.i8.un as printed, so that an int32 with its high bit set gives a negative int64. *Effect: it has no established effect on a verdict.*

**Ruling.** None yet.

**Clauses.** None yet. No clause cites this finding. The library has no rule for conv.ovf.i8.un, and the question is about a value.

**Shared definitions.** [`Numeric.ConversionTable`](definitions.md#Codicil.Numeric.ConversionTable)

## F-137

**Kind.** conflict

**About.** §I.12.3.2.1, last item ("although this is not verifiable and might produce a runtime exception"); §III.3.27, Exceptions ("No exceptions are ever thrown.")

Can conv.u of a managed pointer throw an exception? §I.12.3.2.1 says that the conversion of a managed pointer to an unmanaged one "might produce a runtime exception". §III.3.27 says that conv throws none.

**Working choice.** No, as the section of the instruction says. The other sentence can be about conv.ovf.u.

**Other readings.**

- conv.u of a managed pointer may throw. *Effect: it has no established effect on a verdict.*

**Ruling.** None yet.

**Clauses.** None yet. No clause cites this finding. The rules say nothing of exceptions, and this conversion is unverifiable under both readings.

## F-138

**Kind.** conflict

**About.** §III.1.1.5, paragraph 1 ("For pointers into the same array or object"); §II.14.4, the sentence before the list of arithmetic operations; §I.12.1.5, the paragraph after the list on managed pointers, informative ("intended only for use on pointers to elements of the same array"); Augments, Ref Fields, “III.1.1.5.2”, amending §III.1.1.5.2

Is arithmetic on pointers defined within one object that is not an array? §III.1.1.5 and §II.14.4 define it for "the same array or object". The informative §I.12.1.5 says that for other uses than within one array "the behavior is unspecified".

**Working choice.** Yes, as the normative sections say.

**Other readings.**

- Only within one array. *Effect: it has no established effect on a verdict.*

**Ruling.** None yet.

**Clauses.** None yet. No clause cites this finding. Which object an address points into is a fact about values. The rules make every such use of a managed pointer unverifiable.

## F-139

**Kind.** silent

**About.** §III.1.5, Table III.2, the boxes "& (add)" and "& (add, sub)"; §III.1.1.5, the list, items 1 and 2 ("results in a pointer of the same kind")

Where add or sub of a managed pointer and an integer is admitted, Table III.2 gives the result as &. The standard does not say what type the resulting pointer points to.

**Working choice.** If a type is needed, it is that of the pointer operand: "a pointer of the same kind".

**Other readings.**

- The result is a managed pointer to a type that verification does not know, or to another type. *Effect: it has no established effect on a verdict.*

**Ruling.** None yet.

**Clauses.** None yet. No clause cites this finding. Every box of Table III.2 whose result is & is shaded, so the rule fails before its result, and no rule pushes such a pointer.

**Shared definitions.** [`Numeric.White`](definitions.md#Codicil.Numeric.White)

## F-140

**Kind.** ambiguous

**About.** §III.1.8.1.4, paragraph 2; §III.1.8, paragraphs 4-5; §III.4.1, Correctness and Verifiability; §III.4.6, Correctness and Verifiability; §III.3.62, Correctness and Verifiability; §III.4.21, Correctness and Verifiability; §III.4.27, Correctness and Verifiability

May an uninitialized this be the operand of box, isinst, stind or stelem.ref, or an argument of newobj? §III.1.8.1.4 says that "No operations can be performed on an uninitialized this except for storing into and loading from the object’s fields". The sections of the instructions state no exception for a constructor. Author 2 raised this. Author 1's draft accepts such an operand, and does not mention the question. Findings F-103, F-104, F-108, F-110 and F-117 ask the same of the loads and stores, and F-120 of the numeric instructions.

**Working choice.** Every instruction that takes the value as an operand is an operation on it, and is unverifiable, as for the loads and stores. The sentence is about what the verification algorithm does, so the code is unverifiable and not invalid.

**Other readings.**

- Boxing, testing, storing or passing the reference does nothing to the object, and is allowed. In a constructor, before the base class constructor is called, ldarg.0 and box of a class are then accepted. *Effect: it accepts something the working choice rejects.*
- The prohibition is a condition of correct CIL: the instruction is invalid. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`box.initialized`](rules/box.md#box.initialized), [`isinst.initialized`](rules/isinst.md#isinst.initialized), [`stind.initialized`](rules/stind.md#stind.initialized), [`newobj.initialized`](rules/newobj.md#newobj.initialized), [`stelem.initialized`](rules/stelem.md#stelem.initialized), [`method-marks.afterInstruction`](judgments/method-marks.md#method-marks.afterInstruction)

**Shared definitions.** [`Method.Marks.AfterInstruction`](definitions.md#Codicil.Method.Marks.AfterInstruction)

## F-141

**Kind.** ambiguous

**About.** §III.4.1, Verifiability, sentence 1 ("The top-of-stack shall be verifier-assignable-to the type represented by typeTok."); §III.4.1, Description, paragraph 2 ("If typeTok is a reference type"); §I.12.1.1.2, paragraph 1 ("references shall only be used on operations that indicate that they operate on reference types (e.g., ceq and ldind.ref), or on operations whose metadata indicates that references are allowed"); §III.1.8.1.2.3, rule 8; §II.9.11, the note on generic parameters as constraints

May the value that box takes be an object reference where typeTok is not a reference type? §III.4.1 asks only that the value be verifier-assignable-to typeTok, in its Verifiability paragraph. §I.12.1.1.2 limits the operations that an object reference may be used on. Author 2 raised this, and made the second a condition of validity. Author 1 did not mention it.

**Working choice.** The section of the instruction decides: the only condition on the value is that it is verifier-assignable-to typeTok, and by convention C-1 a value that is not makes the instruction unverifiable. box int32 of an object is unverifiable. box U of a boxed T is accepted where T is constrained to the generic parameter U, by rule 8 of verifier-assignable-to. This applies convention [C-1](../conventions.md).

**Other readings.**

- Author 2's: an object reference may be boxed only to a reference type, and box of one to any other type is invalid. The box U of a boxed T just named is then rejected, and box int32 of an object is invalid where the working choice makes it unverifiable. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`box.assignable`](rules/box.md#box.assignable)

## F-142

**Kind.** ambiguous

**About.** §III.4.1, Verifiability, last sentence ("The type operand typeTok shall not be a byref-like type."); §I.8.2.4, the list of boxable types, item 1 ("Boxing a byref-like type is not verifiable (§I.8.2.1.1).") and item 3; §II.10.1.7, the production GenParAttribs and the meaning of each special constraint, none of which is about byref-like types; the augments document adds one; Augments, ByRefLike types in generics, “II.10.1.7”, amending §II.10.1.7; Augments, Ref Fields, “I.8.2.1.1 Managed pointers and related types”, amending §I.8.2.1.1

The augments document lets a generic parameter be instantiated with a byref-like type where a special constraint says so. This "expands the set of permissible types used by this parameters, but limits the potential instructions that can be used on instances of this generic parameter type". It does not say which instructions. Is box of such a parameter subject to the sentence on byref-like types? And is box of a byref-like type invalid, since "Byref-like types have the same restrictions as byrefs", and boxing a value of managed pointer type is disallowed? Both authors raised the first question, and answered differently.

**Working choice.** Author 2's: box of a generic parameter that allows byref-like types is unverifiable, as box of a byref-like type is by the two sentences that name box. A generic parameter that does not allow them is boxed as any other.

**Other readings.**

- Author 1's: a generic parameter is not a byref-like type, whatever its constraints, and box of it is verifiable. *Effect: it accepts something the working choice rejects.*
- Byref-like types have the restrictions of managed pointers: box of one, or of a parameter that allows one, is invalid. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`box.byrefLike`](rules/box.md#box.byrefLike)

## F-143

**Kind.** ambiguous

**About.** §II.14.3, the paragraph "Enums obey additional restrictions beyond those on other value types.", last clause ("and they shall not be initialized with the initobj instruction"); §II.14.3, the paragraph on binding ("For all other purposes, including verification and execution of code, an unboxed enum freely interconverts with its underlying type."); §III.4.5, Correctness

§II.14.3 says of enumerations that "they shall not be initialized with the initobj instruction". §III.4.5 does not repeat it. Does it forbid a typeTok that names an enumeration, or also the initialization of a location that is declared as one? Author 2 raised this. Author 1's draft accepts both, and does not mention the sentence.

**Working choice.** A typeTok that names an enumeration makes initobj invalid. A location declared as an enumeration may be initialized with the underlying type as typeTok: the address of such a location is tracked as a pointer to the verification type, and §II.14.3 says that an unboxed enumeration "freely interconverts with its underlying type".

**Other readings.**

- Author 2's: the location counts as well. initobj int32 at the address of a location declared as an enumeration over int32 is then invalid. The tracked type of the address does not show it, so the fact is an input. *Effect: it rejects something the working choice accepts.*
- The word "they" stands for the static literal fields named just before, and initobj of an enumeration is allowed. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`initobj.notEnumeration`](rules/initobj.md#initobj.notEnumeration)

## F-144

**Kind.** ambiguous

**About.** §III.3.62, Correctness, sentence 1, and Description ("Type-safe operation requires that the stind instruction be used in a manner consistent with the type of the pointer."); §III.4.13, Verifiability, sentence 1; §III.4.5, Verifiability, sentences 1-2 ("If typeTok is a non-reference type, the definition of subtyping implies that destType and typeTok shall be equal."); §I.8.7.3, rule 3; §I.8.7.2, the definition of pointer-element-compatible-with; §I.8.7, Definitions, "The verification type (§III.1.8.1.2.1) of a type T"; §III.3.44, Verifiability, sentence 1; §III.3.62, Description, paragraph 2 ("Storing into locations smaller than 4 bytes truncates the value as it moves from the stack to memory."); §I.12.1.2, the items on what an instruction does with a short integer ("For pointer dereference (ldind.*), the instruction itself identifies the type of the location"; "Storing into a 1- or 2-byte location truncates to fit and will not generate an overflow error.")

How wide may a load, a store or an initialization be? The paragraphs relate the types by assignable-to and verifier-assignable-to. By rule 3 of §I.8.7.3 two types with one intermediate type are assignable-to each other, so int32 is assignable-to int8 and float64 to float32. stind.i4, ldobj int32 and initobj int32 through an int8& are then accepted, though the type named has four bytes and the type pointed to has one. Is the relation meant as it is printed? What such an access does is not clear either. §III.3.62 and §I.12.1.2 say that a store into a location of one or two bytes truncates the value. If the location is the one that was declared, one byte is written. If the instruction says what the location is, as §I.12.1.2 says of ldind, four are. The rules compute no access, and do not choose. For initobj the text adds that destType and typeTok "shall be equal", which it calls a consequence. Finding F-027 asks the same of ldind. Both authors raised it, and answered differently. Findings F-109 and F-021 are about a store to an argument and to a local variable.

**Working choice.** As printed: assignable-to, or verifier-assignable-to where the text says that. stind.i4, ldobj int32 and initobj int32 through an int8& are accepted, and so are ldobj float64 and initobj float64 through a float32&. The sentence of §III.4.5 on equality is read as a remark on what the sentence before it implies, and adds no condition.

**Other readings.**

- The two types have equal verification types, as for pointer-element-compatible-with (§I.8.7.2). The accesses named above are then rejected. This is author 2's reading for stind, and author 2 makes the failure invalid. initobj bool at the address of a local variable of type bool is still accepted: ldloca tracks that address as int8&, and the verification type of bool is int8. *Effect: it rejects something the working choice accepts.*
- Author 2's for initobj: a typeTok that is not a reference type is the type destType itself. initobj bool at the address of a bool local variable is then rejected too, since destType is int8 there. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`initobj.assignable`](rules/initobj.md#initobj.assignable), [`ldobj.assignable`](rules/ldobj.md#ldobj.assignable), [`stind.correct`](rules/stind.md#stind.correct), [`stind.suffix`](rules/stind.md#stind.suffix)

## F-145

**Kind.** ambiguous

**About.** Augments, Ref Fields, “III.1.1.5.2”, amending §III.1.1.5.2; §III.1.1.5.2, paragraph 1; §III.1.8.1.1, the paragraph on data values

The augments document adds to §III.1.1.5.2 that managed pointers past the end of an object or an array "are permitted but not dereferenceable", and that null managed pointers "are permitted to be dereferenced resulting in a `NullReferenceException`". Is an instruction that dereferences a pointer past the end invalid? Author 2 raised this. Author 1's draft does not mention it.

**Working choice.** Whether a pointer is past the end is a property of a value when the program runs, as alignment is. No rule tests it: a clause of each instruction that reads or writes through the address says so. ldflda computes an address, and has no such clause.

**Other readings.**

- Author 2's: the dereference of a pointer that may be past the end is invalid, on a fact given as input. ldind.i4 through an int32& that is past the end of an array is then rejected. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`initobj.dereference`](rules/initobj.md#initobj.dereference), [`stfld.dereference`](rules/stfld.md#stfld.dereference), [`ldobj.dereference`](rules/ldobj.md#ldobj.dereference), [`stind.dereference`](rules/stind.md#stind.dereference), [`ldind.dereference`](rules/ldind.md#ldind.dereference)

## F-146

**Kind.** conflict

**About.** §I.12.4.1.5.2, last paragraph ("For code to be verifiable (see §I.8.8) byref parameters shall only be passed to other methods or referenced via the appropriate stind or ldind instructions."); §I.12.4.1.5.2, the list after "The CLI provides instructions to support byref parameters", items 2-3; §I.12.1.6.2.3, item 2 ("use the ldarg instruction to load the address of the value type and then the ldobj instruction to load the value type onto the evaluation stack"), which is informative; §I.12.1.6.2.4, paragraph 1, last sentence ("the this pointer on a non-static method of a value type is a byref parameter of the value type rather than an ordinary by-value parameter"), which is informative; §III.4.13, Verifiability

§I.12.4.1.5.2 says that verifiable code may only pass a byref parameter on, or use it with stind or ldind. Is initobj, ldobj, ldflda or stfld through such a parameter unverifiable? Five lines above that sentence, a list of the "instructions to support byref parameters" names "ldind.*, stind.*, ldfld, etc." and "copy value types (ldobj and cpobj)". And the informative §I.12.1.6.2.4 calls the this of a method of a value type a byref parameter, so the sentence taken by its letter would make every access of such a method to a field of its own value unverifiable. Finding F-111 has the storing of such a pointer. Author 2 raised this. Author 1's draft does not mention it. Finding F-340 has the other uses of such a pointer.

**Working choice.** No condition: the two instructions of the sentence stand for the instructions that use what a pointer points to, as the list does. The sections of the four instructions state no such condition. A clause of each of the four says that the origin of the address is not tested.

**Other readings.**

- Author 2's: the sentence is applied to the letter, to the parameter and its copies, on a fact given as input. ldobj of a value type through a byref parameter is then unverifiable. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`initobj.origin`](rules/initobj.md#initobj.origin), [`ldflda.origin`](rules/ldflda.md#ldflda.origin), [`stfld.origin`](rules/stfld.md#stfld.origin), [`ldobj.origin`](rules/ldobj.md#ldobj.origin)

## F-147

**Kind.** silent

**About.** §III.4.6, Description, paragraph 1; §III.4.6, Correctness; §I.8.2.4, the list of boxable types

isinst asks only for "a valid typeref or typedef or typespec token". Its Description reads a value type or a generic parameter as its boxed form. It says nothing of a typeTok that is a pointer type, a method pointer type, a typed reference or void, of which no object is an instance. Both authors raised this and answered alike.

**Working choice.** Such a use is not defined, and is invalid. typeTok shall be a boxable type (`Boxable`): a value type that has a boxed form, a reference type of §I.8.7, or a generic parameter. This applies convention [C-2](../conventions.md).

**Other readings.**

- Any type token is allowed: the test fails for every object, and the result is tracked as typeTok. isinst int32& is then accepted. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`isinst.target`](rules/isinst.md#isinst.target)

**Shared definitions.** [`Objects.Parameter`](definitions.md#Codicil.Objects.Parameter)

## F-148

**Kind.** conflict

**About.** §III.4.6, Description, paragraph 1, sentences 2-3, and paragraph 2, sentence 2; §III.4.6, Verifiability ("Verification tracks the type of result as typeTok.")

The Description interprets a value type or a generic parameter typeTok "as “boxed” typeTok", and Nullable<T> "as “boxed” T". The Verifiability paragraph tracks the result "as typeTok". What is pushed where typeTok is a value type or a generic parameter? Author 1 raised this; author 2's draft gives the same answer without mentioning it.

**Working choice.** The boxed form, typeTok being read as the Description interprets it. isinst returns the object it is given, or null, and an unboxed value is neither.

**Other readings.**

- typeTok itself, unboxed: isinst int32 tracks the result as int32. An add of that result and an int32 is then accepted, which the working choice rejects. The reading rejects uses that the working choice accepts too, such as a store to a slot of type System.Object. So an accepted isinst rests on this choice. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`isinst.result`](rules/isinst.md#isinst.result)

**Shared definitions.** [`Objects.Parameter`](definitions.md#Codicil.Objects.Parameter)

## F-149

**Kind.** ambiguous

**About.** §III.1.8, paragraph 5; §III.4.11, Description, sentence 2 ("obj is either an object, type O, a managed pointer, type &, or an unmanaged pointer, type native int."); §III.4.28, Description, sentence 1; §III.4.20, Description, sentence 2, and Verifiability; §III.4.27, Description, sentence 1, and Verifiability, item 4; §III.4.27, the instruction variant table, stelem.ref, printed page 425 ("Replace array element at index with the ref value on the stack.")

The Descriptions of ldflda and stfld name the types that obj may have, those of newarr and stelem the types of the count and of the index, and the variant table of stelem speaks for stelem.ref of "the ref value on the stack". For the count and the index a Verifiability paragraph says the same again. Is an operand of another type invalid, or only unverifiable? Finding F-022 asks this of the addresses of ldind, stind, initobj and ldobj. Both authors raised it, and answered alike.

**Working choice.** Invalid: normative text names the types, among those tracked by the CLI, that the operand must have. That a Verifiability paragraph repeats the condition does not make it a weaker one. This applies convention [C-1](../conventions.md).

**Other readings.**

- A Description only describes, and a condition that stands outside a Correctness paragraph makes the instruction unverifiable. newarr with an object reference as the count is then unverifiable. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`ldflda.objKind`](rules/ldflda.md#ldflda.objKind), [`stfld.objKind`](rules/stfld.md#stfld.objKind), [`newarr.count`](rules/newarr.md#newarr.count), [`stelem.index`](rules/stelem.md#stelem.index), [`stelem.object`](rules/stelem.md#stelem.object)

**Shared definitions.** [`Objects.Points`](definitions.md#Codicil.Objects.Points)

## F-150

**Kind.** ambiguous

**About.** §III.4.11, Correctness; §III.4.28, Correctness; §III.3.42, Correctness; §III.3.62, Correctness ("Correct CIL ensures that addr is a pointer to T"); §I.12.1.1.1, last paragraph; §III.1.1.5.1, paragraphs 1-2

Where the address or the obj is a native int, the Correctness paragraphs speak of a type that it points to, and the state has none. Must it suit the instruction? Author 2 raised this, and takes the type as an input. Author 1's draft tests nothing.

**Working choice.** Nothing is tested of what a native int points to. Every such use is unverifiable.

**Other readings.**

- Author 2's: the type pointed to is a fact given as input, and one that does not suit makes the instruction invalid. ldind.i4 through a native int that points to an int64 is then invalid. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`ldflda.notNative`](rules/ldflda.md#ldflda.notNative), [`stfld.notNative`](rules/stfld.md#stfld.notNative), [`stind.correct`](rules/stind.md#stind.correct), [`stind.managed`](rules/stind.md#stind.managed), [`ldind.notParameter`](rules/ldind.md#ldind.notParameter), [`ldind.managed`](rules/ldind.md#ldind.managed)

**Shared definitions.** [`Objects.Holder`](definitions.md#Codicil.Objects.Holder)

## F-151

**Kind.** conflict

**About.** §III.4.11, Description, paragraph 2 ("field is a metadata token (a fieldref or fielddef; see Partition II) that shall refer to a field member."); §III.4.11, Correctness ("Correct CIL ensures that field is a valid fieldref token")

For ldflda the Description allows a fieldref or a fielddef, and the Correctness paragraph names a fieldref only. Both authors raised this and answered alike.

**Working choice.** Both are allowed, as for ldsfld and stfld.

**Other readings.**

- Only a fieldref is correct: ldflda with a fielddef token is invalid. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`ldflda.token`](rules/ldflda.md#ldflda.token)

## F-152

**Kind.** ambiguous

**About.** §III.4.11, Correctness ("the type of obj is compatible-with the Class of field"); §III.4.28, Correctness ("obj and value will always have types appropriate for the assignment being performed"); §III.4.11, Description, paragraph 2 ("an instance field (in which case obj shall not be null)"); §III.1.8.1.2.1, paragraph 3; §I.8.7.1, rules 1-9; §I.8.9.7, paragraph 1 ("The members of the class definition define the representation of both"); §II.9.11, the note on access through a generic parameter ("cannot be directly accessed/called via the generic parameter unless it is first boxed")

ldflda asks that "the type of obj is compatible-with the Class of field". For stfld, §III.4.28 names no relation: it asks that obj have a type "appropriate for the assignment being performed". What is compared where obj is a pointer, null, or a boxed value? Compatible-with relates no pointer type to a class, and has no rule for the null type or a boxed type. Both authors raised this. They answered alike on pointers and null, and differently on a boxed value type.

**Working choice.** For a managed pointer, ordinary or controlled-mutability, the type pointed to is compared. The null type is allowed where the class is a reference type (§III.1.8.1.2.1). Any other object reference is compared as it stands, so a boxed value type or generic parameter is compatible-with no class, and the instruction is invalid. The same is taken for obj in stfld.

**Other readings.**

- Author 2's: a boxed value type counts as the value type, since one class definition defines the representation of both. ldflda of a field of a value type V on a boxed V is then accepted. *Effect: it accepts something the working choice rejects.*
- A boxed generic parameter also reaches the fields of a class that is its constraint, by rule 8 of verifier-assignable-to. The note of §II.9.11 supposes so: it says that a field known through a constraint cannot be accessed through the parameter unless it is first boxed. Neither author's draft accepts it. *Effect: it accepts something the working choice rejects.*
- The type pointed to is compared by verifier-assignable-to. A field of System.Boolean is then reached through the address of a bool, which is tracked as int8&. *Effect: it accepts something the working choice rejects.*
- The pointer type itself is compared, and ldflda through a managed pointer is invalid. *Effect: it rejects something the working choice accepts.*
- For an instance field obj "shall not be null", so a value of the null type is invalid. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`ldflda.suits`](rules/ldflda.md#ldflda.suits), [`stfld.suits`](rules/stfld.md#stfld.suits)

**Shared definitions.** [`Objects.Holder`](definitions.md#Codicil.Objects.Holder)

## F-153

**Kind.** ambiguous

**About.** §III.4.11, Verifiability, sentence 2 ("The tracked type of obj shall have, or be a managed pointer to a type which has, a static or instance field."); §III.4.28, Verifiability, sentence 2; §I.8.10.1, paragraph 1 ("A derived object type inherits all of the non-static fields of its base object type."; "Static fields are not inherited.")

The tracked type of obj "shall have … a static or instance field". Which field, and when does a type have it? For an instance field both authors take the types derived from the declaring class to have it. For a static field author 1 does too, and author 2 does not, by §I.8.10.1.

**Working choice.** The field is the one the token names. An instance field is had by every type that is verifier-assignable-to the type that declares it. A static field is had by that type only: ldflda C::f, with f static, on an object of a class derived from C is unverifiable. The null type is allowed for both where the declaring type is a reference type.

**Other readings.**

- Author 1's: a derived type has the static fields of its base classes as well. The ldflda just named is then accepted. *Effect: it accepts something the working choice rejects.*
- As written, any field will do: the ldflda just named is accepted where the derived class has some field of its own. *Effect: it accepts something the working choice rejects.*
- The tracked type is the declaring type exactly, for instance fields too. ldflda of a field of C on an object of a derived class is then unverifiable. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`ldflda.has`](rules/ldflda.md#ldflda.has), [`stfld.has`](rules/stfld.md#stfld.has)

**Shared definitions.** [`Objects.Holder`](definitions.md#Codicil.Objects.Holder)

## F-154

**Kind.** ambiguous

**About.** §III.1.8.1.4, paragraph 2; §III.4.11, Description, sentence 1

Is ldflda on an uninitialized this among the exceptions that §III.1.8.1.4 makes "for storing into and loading from the object’s fields"? It computes the address of a field, and neither stores nor loads. Author 2 raised this. Author 1's draft accepts it, and says that the state does not carry the fact.

**Working choice.** It is neither, and is unverifiable. Finding F-104 has the like for ldarga.

**Other readings.**

- Taking the address of a field is a step in loading from it or storing into it, and is allowed. *Effect: it accepts something the working choice rejects.*
- The prohibition is a condition of correct CIL: the instruction is invalid. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`ldflda.initialized`](rules/ldflda.md#ldflda.initialized)

## F-155

**Kind.** ambiguous

**About.** §I.8.8, paragraph 2, sentence 3 ("Type-safe implementations only access locations that are both visible and accessible to them."); §I.8.5.3, whole section; §I.8.5.3.2, the item family ("For verifiable code (see §I.8.8), there is an additional requirement"); §III.4.11, Verifiability, sentences 4-5, and Exceptions; §III.4.28, Verifiability, sentences 3-4, and Exceptions; §III.4.14, Verifiability, and Exceptions ("System.FieldAccessException is thrown if field is not accessible.")

Is the access of a field that is not accessible unverifiable, or does it only throw? The Verifiability paragraphs of ldflda and stfld say when a field is accessible: "A field is accessible only if every field that overlaps it is also accessible." That of ldsfld does not speak of access. The Exceptions paragraph of each of the three has a FieldAccessException for a field that is not. §I.8.8 says what a type-safe implementation accesses, and that verification is the check that code is type-safe. Both authors raised this. They answered alike on ldflda and stfld, and differently on ldsfld.

**Working choice.** Unverifiable, for all three instructions, by §I.8.8. What makes a field accessible (§I.8.5.3) is input. The exception is for code that is run without having been verified. For family access §I.8.5.3.2 asks more of verifiable code, about the item through which the field is reached: "the reference shall be made through an item whose exact type supports the exact type of the referent". That depends on the type of the obj on the stack, which ldflda and stfld take and ldsfld does not. It is not part of the input, and no rule tests it; finding F-287 says the same of the calls.

**Other readings.**

- Author 1's: verification tests access where the Verifiability paragraph speaks of it. ldsfld of a private field of another class is then accepted, and throws when it is run. *Effect: it accepts something the working choice rejects.*
- Access is no condition of verification: the sentence only says when the exception is thrown. ldflda and stfld of such a field are accepted too. *Effect: it accepts something the working choice rejects.*
- Access that is denied makes the instruction invalid. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`ldflda.accessible`](rules/ldflda.md#ldflda.accessible), [`ldsfld.accessible`](rules/ldsfld.md#ldsfld.accessible), [`stfld.accessible`](rules/stfld.md#stfld.accessible)

## F-156

**Kind.** ambiguous

**About.** §III.1.8.1.2.2, paragraph 2, item 1 ("As the object parameter for an ldfld, ldflda, stfld, call, callvirt, or constrained. callvirt instruction."); §III.2.3, Verifiability ("A controlled-mutability managed pointer must obey the verifier rules given in (2) of §III.1.8.1.2.2."), and the rationale after it; §III.4.11, Verifiability, last sentence

A controlled-mutability managed pointer may be the obj of ldflda. Is the pointer that ldflda then pushes an ordinary one? Author 1 raised this; author 2's draft gives the same answer without mentioning it. And may a pointer that readonly. gives be the obj of ldflda or stfld at all, since §III.2.3 names only (2)? Author 2 raised this; author 1's draft gives the same answer.

**Working choice.** The pointer pushed is ordinary, as the Verifiability paragraph of ldflda says for every obj. And item 1 of the list allows every controlled-mutability managed pointer as the obj, whichever instruction gave it: "(2)" is read as the paragraph with its list.

**Other readings.**

- The address of a field that is reached through such a pointer is itself a controlled-mutability pointer, so that nothing is changed through it. A stind through the result is then invalid, where the working choice accepts it. *Effect: it rejects something the working choice accepts.*
- A pointer that readonly. gives may be used as item 2 of the list says, and in no other way: ldflda and stfld through one are rejected. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`ldflda.result`](rules/ldflda.md#ldflda.result), [`stfld.suits`](rules/stfld.md#stfld.suits)

## F-157

**Kind.** silent

**About.** Augments, Ref Fields, “Ref Fields”; Augments, Ref Fields, “I.8.6.1.2”, amending §I.8.6.1.2; §III.1.1.5.2, the item beginning "A managed pointer cannot point to another managed pointer"; §III.4.11, Verifiability, last sentence

The augments document allows instance fields of managed pointer type in byref-like types, "but support for pointers to ByRef fields or ByRefs to ByRefs is not added to the ECMA specification". ldflda of such a field would push a managed pointer to a managed pointer. Both authors raised this and answered alike. Finding F-105 asks the same of ldarga and ldloca.

**Working choice.** The type that ldflda would push is one the texts say cannot exist, so they give the use no meaning, and the instruction is invalid. This applies convention [C-2](../conventions.md).

**Other readings.**

- The instruction is correct and only unverifiable: the sentence on managed pointers limits what can be verified. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*
- ldflda pushes a managed pointer to the verification type of the field, as for any field, and is accepted. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`ldflda.notReference`](rules/ldflda.md#ldflda.notReference)

## F-158

**Kind.** conflict

**About.** §III.1.1.5.2, the item "Managed pointers cannot be stored in static variables, array elements, or fields of objects or value types."; Augments, Ref Fields, “I.8.2.1.1 Managed pointers and related types”, amending §I.8.2.1.1; Augments, Ref Fields, “Ref Fields”

§III.1.1.5.2 says that managed pointers cannot be stored in fields. The augments document allows managed pointer types for "instance fields of byref-like types", and does not change that item. May stfld store to such a field? Author 2 raised this; author 1's draft gives the same answer without mentioning it.

**Working choice.** Yes: a field that may have the type may be stored to. Which types may declare such a field is a condition on the declaration.

**Other readings.**

- The item stands as printed: stfld to a field of managed pointer type is rejected. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`stfld.correct`](rules/stfld.md#stfld.correct)

## F-159

**Kind.** ambiguous

**About.** §III.1.8.1.4, paragraph 2; §III.4.28, Correctness and Verifiability

§III.1.8.1.4 allows "storing into and loading from the object’s fields" on an uninitialized this. Does that cover stfld to a static field with the uninitialized this as obj, and stfld of the uninitialized this as the value? Author 2 raised this. Author 1's draft accepts both, and says that the section allows stores into the fields. Of the two authors of the judgment method-marks, author 2 refuses a store to a static field through the uninitialized this, and author 1's draft accepts it without a word on static fields.

**Working choice.** Neither. A static field is not one of the object's fields, and a store of the reference itself uses it as an operand (finding F-110 has the like for starg and stloc). stfld to an instance field with the uninitialized this as obj is accepted.

**Other readings.**

- stfld to a static field through the uninitialized this is a store into a field, and is allowed. *Effect: it accepts something the working choice rejects.*
- Storing the reference does nothing to the object, and is allowed. *Effect: it accepts something the working choice rejects.*
- The prohibition is a condition of correct CIL: both are invalid. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`stfld.valueInitialized`](rules/stfld.md#stfld.valueInitialized), [`stfld.objInitialized`](rules/stfld.md#stfld.objInitialized)

## F-160

**Kind.** ambiguous

**About.** §III.4.28, Correctness ("obj and value will always have types appropriate for the assignment being performed, subject to implicit conversion as specified in §III.1.6"); §III.4.28, Verifiability, last sentence; §III.1.6, paragraph 2; §III.1.6, Table III.9, printed pages 305-306, which is informative

Which values are "appropriate for the assignment" that stfld performs? §III.1.6 gives verifier-assignable-to for verified code, and the store of a native int to a managed pointer as correct CIL. Its Table III.9, which is informative, has marks by the kind of the value only. Both authors raised this, and answered differently. It is the question of finding F-109 for starg, F-021 for stloc and F-001 for call and callvirt, and is to be settled with them.

**Working choice.** By convention C-1 and the normative paragraph of §III.1.6: the value is verifier-assignable-to the type of the field, or is a native int and the field has a managed pointer type. Any other value makes the instruction invalid. The second kind of store is correct and unverifiable. This applies convention [C-1](../conventions.md).

**Other readings.**

- Author 2's: correct is also an object reference for a field of any reference type, and any managed pointer for a field of managed pointer type. A value of one class stored to a field of an unrelated class is then unverifiable and not invalid. Table III.9 gives these boxes a mark of validity too. (Its row for a typed reference is marked ✗ throughout; finding F-112 has that conflict.) *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*
- The Correctness sentence states no test: a value that does not suit is only unverifiable, by the last sentence of the Verifiability paragraph. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`stfld.correct`](rules/stfld.md#stfld.correct), [`stfld.verifiable`](rules/stfld.md#stfld.verifiable)

**Shared definitions.** [`Objects.SignatureRow`](definitions.md#Codicil.Objects.SignatureRow)

## F-161

**Kind.** conflict

**About.** §II.16.1.2, the paragraph on initonly ("These fields shall only be mutated inside a constructor.") and the note after it ("However, such code is not valid."); §I.8.6.1.2, the item on the init-only constraint ("after initialization, no value can be stored in the location"; the constraint "shall only be placed on fields (static or instance) of compound types"); §II.10.5.1, the paragraph on instance constructors ("Unlike other methods, instance constructors can write into fields of the type that are marked with the initonly attribute"); §II.10.5.3, paragraph 2 ("Like instance constructors, type initializers can write into static fields of their type that are marked with the initonly attribute"); §III.4.28, Verifiability, the note ("It cannot, however, compromise memory integrity or type safety so it is not tested by verification."); Augments, Init-only static fields, “Init-only static fields”, amending §III.4.28; §III.4.11, Verifiability, sentence 3, and the remark

§II.16.1.2 says where an init-only field may be changed: a static one "only inside the type initializer of the type in which it was declared", an instance one "only in one of the instance constructors of the type in which it was defined". §I.8.6.1.2 says of static and instance fields alike that "after initialization, no value can be stored in the location". §II.10.5.1 and §II.10.5.3 say that constructors and type initializers can write to such fields, and set constructors apart from other methods in this. The note of §III.4.28 says of a static field that a store elsewhere "is not tested by verification". The augments document replaces the note with "Changing the value of a static, init-only field outside the body of the class initializer can compromise memory integrity and type safety", and adds "Init-only instance fields are not affected." Is a stfld elsewhere invalid, unverifiable, or accepted? Both authors raised the question, and answered differently. Author 2 also raised it for a write through an address, by stind or initobj.

**Working choice.** Invalid, by "shall" in §II.16.1.2, for both kinds of field, each with its own place: a static init-only field stored to in an instance constructor is invalid too. Where the instruction stands is input. A write through an address is not tested: ldflda of an init-only field is already unverifiable, and the tracked type of the address does not show where it came from. A clause of stind and one of initobj say so. By the note of §II.16.1.2 such a write is not valid either. The maintainer has not ruled.

**Other readings.**

- Both stores are unverifiable and not invalid: §II.16.1.2 and §I.8.6.1.2 are about the contract of the field. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*
- Only the store to a static field is rejected: the augments document says that init-only instance fields are not affected. That sentence leaves instance fields as they were. The reading has to assume besides that the passages of Partitions I and II on instance fields put no condition on stfld. *Effect: it accepts something the working choice rejects.*
- Author 1's: both are accepted, by the note of §III.4.28, which the augments document replaces. The note is about static fields and about verification. The reading has to extend it to both kinds of field, and to assume that the passages of Partitions I and II put no condition on a store to either. *Effect: it accepts something the working choice rejects.*
- Author 2's, for a write through an address: stind or initobj at the address of an init-only field, elsewhere than in the initializer, is invalid, on a fact given as input. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`initobj.origin`](rules/initobj.md#initobj.origin), [`stfld.initializer`](rules/stfld.md#stfld.initializer), [`stind.origin`](rules/stind.md#stind.origin)

## F-162

**Kind.** ambiguous

**About.** §III.3.62, the instruction variant table ("Store value of type int32 into memory at address"), printed page 388; §III.3.62, Description ("all of the other stind instructions are shortcuts for a stobj instruction that specifies the corresponding built-in value class"; "Type-safe operation requires that the stind instruction be used in a manner consistent with the type of the pointer."); §III.3.62, Correctness and Verifiability; §III.4.29, Verifiability, last sentence ("Finally, srcType shall be verifier-assignable-to typeTok."); §I.12.1.1.2, paragraph 1 ("references shall only be used on operations that indicate that they operate on reference types (e.g., ceq and ldind.ref), or on operations whose metadata indicates that references are allowed"); §I.8.7.3, rules 3-5

Neither the Correctness nor the Verifiability paragraph of stind mentions the type that the form names. How is that type related to the value, and to the type T pointed to? The Description calls the numeric forms shortcuts for stobj, and stobj compares the value with its type operand. §I.12.1.1.2 limits the operations that an object reference may be used on, and a numeric form indicates no reference type. Both authors raised this, and answered differently.

**Working choice.** The value is compared with T only, as both paragraphs say. A native int value stored by stind.i4 through an int32& is accepted, since native int is verifier-assignable-to int32. The type that the form names is assignable-to T, and a failure is unverifiable, since the Description speaks of type-safe operation. The section names neither direction between the two types. For the numeric forms the choice makes no difference: where one is assignable-to the other, they have one intermediate type or are related by rule 4 of §I.8.7.3, which holds both ways ("or vice-versa"). That is argued. Through a native int nothing is compared, and stind.i4 of an object reference is only unverifiable there.

**Other readings.**

- Author 1's rule: the value has the type that the variant table names, so that stind.i4 of a native int is invalid. It is not taken, because the same table says "of type int8" for stind.i1, and no value on the stack has that type. *Effect: it rejects something the working choice accepts.*
- By the shortcut and §I.12.1.1.2: the value is also verifier-assignable-to the type that the form names, or the instruction is invalid, whatever the address is. stind.i4 of an object reference through a native int is then invalid, where the working choice makes it unverifiable. So is stind.i4 of an int64 through an int64&. A native int stored by stind.i4 stays accepted, since it is verifier-assignable-to int32. Nothing that the working choice accepts is rejected: there the value is verifier-assignable-to T, and T and the type of the form are assignable-to each other, by rule 3 of §I.8.7.3 or, for an int32 and a native int, by rule 4. That is argued. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*
- As the two paragraphs are printed, the type that the form names is not related to T. stind.i4 of an int64 through an int64& is then accepted. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`stind.correct`](rules/stind.md#stind.correct), [`stind.suffix`](rules/stind.md#stind.suffix)

**Shared definitions.** [`Objects.Variant`](definitions.md#Codicil.Objects.Variant)

## F-163

**Kind.** conflict

**About.** §I.8.2.1.1, last paragraph ("The use of these types for fields, method return types, the element type of an array, or in boxing is not verifiable (§I.8.8)."); Augments, Ref Fields, “I.8.2.1.1 Managed pointers and related types”, amending §I.8.2.1.1; §II.10.1.7, the production GenParAttribs and the meaning of each special constraint, none of which is about byref-like types; the augments document adds one; Augments, ByRefLike types in generics, “II.10.1.7”, amending §II.10.1.7; §III.4.20, Description, sentence 4 ("The elements of an array can be any type, including value types.")

The 6th edition says that an array of one of two byref-like types is "not verifiable". The augments document replaces that sentence and says that byref-like types "have the same restrictions as byrefs", which "cannot be used … as the element type of an array". Is newarr of a byref-like type invalid? And is it so for a generic parameter that allows byref-like types? Both authors raised both questions. They answered alike on the first, and differently on the second.

**Working choice.** Invalid, for both: the amended text puts byref-like types under the restrictions of managed pointers, and a parameter that allows one may be one.

**Other readings.**

- Unverifiable, as the 6th edition says of the two types it names, and as for box (finding F-142). *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*
- Author 1's: a generic parameter is not a byref-like type, whatever its constraints, and newarr with it as element type is accepted. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`newarr.notByrefLike`](rules/newarr.md#newarr.notByrefLike)

## F-164

**Kind.** conflict

**About.** §III.4.21, Correctness ("the arguments on the stack are assignable-to (§I.8.7.3) the parameters of the constructor"); §III.4.21, Verifiability of creation of non-delegate objects, item 3; §I.8.7.3, paragraph 2 ("A location type T is assignable-to a location type U"); §III.1.8.1.2.3, the note after the rules ("verifier-assignable-to extends assignable-to to deal with types that can occur only on the stack, namely boxed types, controlled-mutability managed pointer types, and the null type."); §III.1.8.1.2.1, paragraph 3; §III.1.6, paragraph 2

The Correctness paragraph of newobj asks that the arguments be assignable-to the parameters. That relation is defined on the types of locations, and relates no boxed value and no null to a parameter. Item 3 of the Verifiability paragraph asks for verifier-assignable-to, which does. Both authors raised this, and answered differently.

**Working choice.** Author 1's: an argument is correct if it is verifier-assignable-to its parameter, or is a native int for a parameter of managed pointer type (§III.1.6). What is verifiable is then correct. Findings F-109 and F-001 have the same question of the verdict, and F-031 the same use of the word.

**Other readings.**

- Author 2's: assignable-to as it is defined, with the null type allowed for a parameter of a reference type. newobj with a boxed int32 for a parameter of type object is then invalid, although item 3 accepts it. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`newobj.correct`](rules/newobj.md#newobj.correct)

**Shared definitions.** [`Newobj.DelegateType`](definitions.md#Codicil.Newobj.DelegateType)

## F-165

**Kind.** conflict

**About.** §II.10.1.4, "abstract specifies that this type shall not be instantiated."; §II.11, paragraph 1 ("an abstract class (§II.10.1.4) shall not be instantiated"); §I.8.9.6.2, the paragraph on instances ("It is an error to attempt to create an instance of an abstract object type, whether or not the type has abstract methods."); §III.4.21, Exceptions ("System.InvalidOperationException is thrown if ctor’s class is abstract."); §III.4.21, Correctness and Verifiability; §III.3.19, Verifiability, item e ("the method is not abstract (i.e., it has an implementation)")

May newobj name a constructor of an abstract class? §II.10.1.4 and §II.11 say that such a class "shall not be instantiated". §III.4.21 gives an exception for it, and neither its Correctness nor its Verifiability paragraph states the condition, where the section of call has such a condition for a method. §I.8.9.6.2 calls the attempt to create an instance "an error", and does not say of what kind: that fits a rejection, and it fits an exception when the instruction is run. Author 2 raised this. Author 1's draft accepts the instruction, and notes the exception.

**Working choice.** Invalid. That is two decisions. The first is to reject the instruction and not to accept it: the text gives no ground to choose, and by convention C-3 the reading that accepts less is taken. The second is that the rejection is invalid and not unverifiable. C-3 does not decide that. It rests on the words "shall not be instantiated" of §II.10.1.4 and §II.11, which say nothing of verification. The maintainer has not ruled. This applies convention [C-3](../conventions.md).

**Other readings.**

- Author 1's: the instruction is accepted, and throws an exception when it is run. *Effect: it accepts something the working choice rejects.*
- It is unverifiable and not invalid. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`newobj.concrete`](rules/newobj.md#newobj.concrete)

## F-166

**Kind.** conflict

**About.** §III.4.21, Verifiability of interface dispatch delegate creation for static and instance methods, item 2a; §III.4.21, Verifiability of virtual dispatch delegate creation, item 6; §III.1.8.1.2.1, paragraph 3; §II.14.6, the list of the delegate methods, item 1 ("the first argument shall be an instance of the class (or one of its derived classes) that defines the target method"); §II.14.6, the paragraph after the example, sentence 2 ("it shall be null if the method is a static method")

May a delegate be made for an instance method with a target of the null type? Items 2a and 6 of §III.4.21 ask that the target be verifier-assignable-to the this signature, and the null type is, where that is a reference type. §II.14.6 says that the first argument "shall be an instance of the class", and keeps null for a static method. Author 2 raised this. Author 1's draft accepts null, and does not mention the question.

**Working choice.** Accepted, by the two items and the rule on the null type. The sentence of §II.14.6 is about the call of the constructor when it is made.

**Other readings.**

- Author 2's: a target known to be null is invalid for an instance method. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`newobj.virtualTarget`](rules/newobj.md#newobj.virtualTarget), [`newobj.directTarget`](rules/newobj.md#newobj.directTarget)

**Shared definitions.** [`Newobj.DelegateType`](definitions.md#Codicil.Newobj.DelegateType)

## F-167

**Kind.** conflict

**About.** §III.4.21, Verifiability of interface dispatch delegate creation for static and instance methods, items 1 and 6; §III.3.19, Verifiability, the paragraph on a non-final virtual method ("When using the call opcode to call a non-final virtual method on an instance other than a boxed value type"); §II.14.5, paragraph 1, sentence 2 ("A pointer to a static or instance method is obtained with the ldftn instruction, while a pointer to a virtual method is obtained with the ldvirtftn instruction."); §II.15.2, the paragraph on abstract virtual methods ("the address of an abstract virtual method shall be computed with the ldvirtftn instruction, and the ldftn instruction shall not be used"), and the rationale after it; Augments, Static Interface Methods, “II.15.2 Static, Instance and Virtual Methods (page 177)”, amending §II.15.2

For the sequence ldftn; newobj, item 1 asks that function be "a methoddef, methodref or methodspec metadata token for a static or non-virtual instance method". Item 6 then has a condition "when function is a non-final virtual method". Item 1 excludes every virtual instance method. May a delegate be made in this way for one? Two passages elsewhere point in opposite directions. §II.14.5 gives ldftn for "a static or instance method" and ldvirtftn for "a virtual method", which speaks for item 1. §II.15.2 forbids ldftn only for an abstract virtual method, and its rationale supposes it for another: "With a concrete virtual method there is always an implementation available from the class that contains the definition, thus there is no need at runtime to have an instance of a class available." That speaks for item 6. A static virtual method, which the augments document adds, is a static method, and passes item 1. Both authors raised the question, and answered differently.

**Working choice.** Item 1 as printed: a virtual instance method makes the instruction unverifiable. The text gives no ground to choose, and by convention C-3 the reading that accepts less is taken. Item 6 is stated as well, for instance methods only: it mirrors the paragraph of §III.3.19, which is about a call on an instance. A static virtual method takes a null target, and the augments document says that a call of one "doesn't involve any instance or `this` pointer". The maintainer has not ruled. This applies convention [C-3](../conventions.md).

**Other readings.**

- Every virtual instance method may pass item 1, and one that is not final is then subject to item 6. A delegate for a non-final virtual method with argument 0 as its target is accepted, and one for a final virtual method with any target of the class. *Effect: it accepts something the working choice rejects.*
- Author 2's: a non-final virtual method passes by item 6, as an exception to item 1, and a final virtual method is rejected by item 1. *Effect: it accepts something the working choice rejects.*
- Author 1's, for static virtual methods: item 6 is taken by its letter, which does not say that the method is an instance method. A delegate for a static virtual method that is not final is then unverifiable, since its target is null and not argument 0. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`newobj.direct`](rules/newobj.md#newobj.direct), [`newobj.argument0`](rules/newobj.md#newobj.argument0)

## F-168

**Kind.** conflict

**About.** §II.14.6, the list of the delegate methods, item 1 ("the first having type System.Object, and the second having type System.IntPtr"; "the second argument shall be a method pointer to the method to be called"); §II.14.6.1, paragraph 2; §III.4.21, Correctness, and Verifiability ("No other cases are verifiable."); §III.3.41, Verifiability; §III.1.8.1.5, the concluding note ("See Partition II for the signature of delegates and a validity requirement regarding the signature of the method used in the constructor"); §II.14.6, the paragraph after the example, last sentence ("with a signature that matches that of the delegate class being instantiated"); §II.14.6.1, the sentence before the list of conditions ("Delegates can only be verifiably bound to target methods where"); §I.8.9.3, paragraph 1 ("methods on particular objects that are delegate-assignable-to (§II.14.6.1) the signature of the delegate")

The constructor of a delegate has a second parameter of type native int, and takes a method pointer for it. The Correctness paragraph of newobj asks that each argument be assignable-to its parameter, and no rule relates a method pointer to native int. Which second arguments are correct, and does it matter whether the instructions form one of the two sequences? Both authors raised the first question. Finding F-121 has the neighbouring question for the operand tables: there a method pointer is no native int. A second question is what a signature that does not fit makes the instruction. The last sentence of §II.14.6 asks for a method pointer whose signature "matches", and a note in §III.1.8.1.5 calls what Partition II asks of the signature "a validity requirement". §II.14.6.1 states the relation, and states it for a delegate that is "verifiably bound".

**Working choice.** A method pointer or a native int is correct for the parameter, in a sequence or not. Outside the two sequences the instruction is unverifiable: "No other cases are verifiable." §II.14.6.1 has method pointers that come from other instructions than ldftn and ldvirtftn ("or one of the load IL instructions"). Anything else is invalid. That includes an int32: it is assignable-to native int, but §II.14.6 asks for a method pointer. In a sequence the instruction before newobj pushes a method pointer, so no valid program has another second argument there. The rule takes the sequence and the stack as separate inputs. It relates the target on the stack to the function of the sequence. It does not check that the second argument is the method pointer that the sequence produced, and accepts a native int with a sequence. A signature that does not fit makes the instruction unverifiable. The passages that say what fits are §II.14.6.1 and item 5 of the two lists of §III.4.21, and both are conditions of verification. §I.8.9.3 also asks that a method be delegate-assignable-to the signature of the delegate, and refers to §II.14.6.1. The word "matches" names no relation, and the passage with "validity" is a note. Outside the two sequences no signature is tested, since the state does not say which method the pointer is for.

**Other readings.**

- Author 1's: a method pointer is correct only within a sequence, so a delegate made from one that was stored and loaded again is invalid. Outside a sequence the working choice makes it unverifiable, so only the verdict changes. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*
- Author 2's: the second argument shall be a method pointer, so a delegate made from a native int is invalid. Outside a sequence only the verdict changes. For the rule alone, a native int given with a sequence is accepted by the working choice and rejected here. No valid program supplies that input. *Effect: it rejects something the working choice accepts.*
- A method pointer is correct, and so is every argument that is assignable-to native int, an int32 included. Outside a sequence only the verdict changes: the instruction is unverifiable and not invalid. For the rule alone, an int32 given with a sequence is rejected by the working choice and accepted here. No valid program supplies that input. *Effect: it accepts something the working choice rejects.*
- The Correctness paragraph by its letter: a method pointer is not assignable-to native int, and every delegate made from one is invalid. *Effect: it rejects something the working choice accepts.*
- Recorded by author 2, who did not take it: §II.14.6 also asks for a method pointer "with a signature that matches that of the delegate class being instantiated", and the note of §III.1.8.1.5 speaks of validity, so a function whose signature is not delegate-assignable-to that of the delegate makes the instruction invalid, and not only unverifiable. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`newobj.signature`](rules/newobj.md#newobj.signature), [`newobj.correct`](rules/newobj.md#newobj.correct)

**Shared definitions.** [`Newobj.DelegateType`](definitions.md#Codicil.Newobj.DelegateType)

## F-169

**Kind.** ambiguous

**About.** §III.4.21, Verifiability of virtual dispatch delegate creation, items 1, 2 and 6; §II.14.6, the list of the delegate methods, item 1; §II.11, the last paragraph, on null ("even though it is not an instance of any particular class")

For the sequence dup; ldvirtftn; newobj, item 2 asks for "a virtual method on type T", T being the type of the target. Is that a method that T declares, or one that T has? Author 1 raised this. Author 2 takes it as a fact given as input, and asks besides that the target be an instance of the declaring class, as a condition of validity (§II.14.6).

**Working choice.** One that T has: function is a virtual instance method, and the target is verifier-assignable-to its this signature (item 6). Nothing more is tested. Author 2 takes two facts as input. The second, that the target is an instance of the class, can be false where item 6 holds: a null target is the case. Whether it can be false for another target, and whether the first, that the method is on the type of the target, can be false there at all, could not be settled.

**Other readings.**

- One that T itself declares: a delegate for a virtual method that T inherits is then unverifiable. *Effect: it rejects something the working choice accepts.*
- Author 2's: the target is an instance of the class that defines the method, or the instruction is invalid. A null is no instance of a class (§II.11), so a delegate with a target of the null type, which the working choice accepts (finding F-166), is rejected. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`newobj.virtual`](rules/newobj.md#newobj.virtual), [`newobj.virtualTarget`](rules/newobj.md#newobj.virtualTarget)

## F-170

**Kind.** ambiguous

**About.** §III.4.21, Verifiability of virtual dispatch delegate creation, item 7 ("no branch instructions target the ldvirtftn or newobj instructions within the sequence"); §III.1.8.1.5, paragraph 2 ("The verification algorithm shall fail if a branch target is within these instruction sequences (other than at the start of the sequence)."); §III.1.7.3, paragraph 1 ("The starting address of a protected block, filter clause, or handler shall be a valid branch target"); §I.12.4.2.8.1, the paragraphs on entry ("it is not valid for control to fall through into such blocks"; "at which time the evaluation stack shall be empty")

Which entries into a sequence that makes a delegate count as branch targets? Author 2 raised this; author 1's draft gives the same answer without mentioning it.

**Working choice.** The targets of branch instructions, as the numbered items say.

**Other readings.**

- The start of a protected block, a filter or a handler counts as well, since §III.1.7.3 calls it a branch target. For the rule alone, a sequence with one inside it is then unverifiable. No valid method shows the difference. Inside a sequence the stack holds a target or a method pointer, and control falls through from one instruction to the next. By §I.12.4.2.8.1 control may not fall through into a filter or a handler, and into a protected block only with an empty stack. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`newobj.noBranch`](rules/newobj.md#newobj.noBranch)

## F-171

**Kind.** ambiguous

**About.** §III.4.21, Verifiability of creation of non-delegate objects, last sentence ("Verification tracks the type of obj as T."); §I.8.7, Definitions, "The intermediate type of a type T"; §III.1.8.1.2.1, paragraph 1

newobj of a constructor of a built-in value type leaves a value on the stack that is tracked "as T". Is that T itself, or its intermediate type, as a load would push? Author 2 raised this; author 1's draft gives the same answer without mentioning it.

**Working choice.** T itself, as the sentence says: newobj of a constructor of unsigned int32 pushes unsigned int32.

**Other readings.**

- The intermediate type of T: int32 in the example. The rules here ask for the kind of a value (`Numeric.kindOf`), which is the same for both, and the relations treat a type and its intermediate type alike. So no verdict is known to change. That is argued, and not proved in the library. *Effect: it has no established effect on a verdict.*

**Ruling.** None yet.

**Clauses.** None yet. No clause cites this finding. Its other reading changes the name of the type that newobj pushes for a built-in value type, and no verdict that is known. Author 2 recorded that it accepts more, since author 2's rule for newarr took no short integer as a count; the rule here takes one.

## F-172

**Kind.** ambiguous

**About.** §III.4.27, Correctness ("the type in the instruction is array-element-compatible-with its declared element type"); §III.4.27, the instruction variant table, stelem.ref, printed page 425; §III.4.27, Description, paragraph 4 ("Note that stelem.ref implicitly casts value to the element type of array before assigning the value to the array element.")

The Correctness paragraph compares "the type in the instruction" with the element type of the array. stelem.ref names no type. What is asked of the element type? Both authors raised this and answered alike.

**Working choice.** That it is a reference type (§I.8.7): the instruction stores an object reference, and casts it to the element type when it is run.

**Other readings.**

- The type in the instruction is System.Object, which shall be array-element-compatible-with the element type. stelem.ref to an array of strings is then invalid. *Effect: it rejects something the working choice accepts.*
- Nothing is asked. stelem.ref of a class to an array of int32 is then only unverifiable, by the Verifiability paragraph. And stelem.ref of a null to one, which fails no other condition, is accepted. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`stelem.element`](rules/stelem.md#stelem.element)

**Shared definitions.** [`Objects.Variant`](definitions.md#Codicil.Objects.Variant)

## F-173

**Kind.** ambiguous

**About.** §III.4.27, Verifiability, item 1 ("the tracked type of array is T[], for some T"); §III.4.27, Exceptions ("System.NullReferenceException is thrown if array is null."); §III.4.27, Correctness ("Correct CIL requires that array be a zero-based, one-dimensional array"); §III.1.8.1.2.1, paragraph 3; §III.4.26, Correctness ("array shall be null or a single dimensional array."), and Verifiability, item 1; §III.4.7, Correctness ("array shall be either null or a single dimensional, zero-based array."), and Verifiability, item 1

May the array of stelem.ref be a value of the null type? The tracked type is then T[] for no T. The sections of stelem and ldelem allow null in their Correctness paragraphs, and have the same words on T[] in their Verifiability paragraphs. Both authors raised this, and answered differently.

**Working choice.** Author 2's: accepted. §III.1.8.1.2.1 allows the null type where a value of a reference type is required, and the Exceptions paragraph says what happens. The index and the value are tested as for any array; what compares the value with T is not.

**Other readings.**

- Author 1's: the null type is not T[] for any T, and the permission is for a value of "some particular reference type". stelem.ref with a null array is unverifiable. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`stelem.array`](rules/stelem.md#stelem.array)

## F-174

**Kind.** ambiguous

**About.** §III.4.27, Verifiability, item 2 ("for stelem.ref the tracked type of value is a reference type and is (array-element-)compatible-with T"); §I.8.7, Definitions, "A type T is a reference type if and only if", and the note after them; §I.8.7.1, array-element-compatible-with; §III.1.8.1.2.3, the note after the rules

May a boxed value be stored by stelem.ref? A boxed type is not a reference type by §I.8.7, and array-element-compatible-with relates it to no class. So a boxed int32 cannot be stored in an array of object in verifiable code, by the letter. Author 2 raised this. Author 1's draft gives the same answer, and does not say so.

**Working choice.** By the letter: unverifiable. A value of the null type is accepted (§III.1.8.1.2.1). Whether the relation is array-element-compatible-with or compatible-with, which the parenthesis leaves open, makes no difference for a value of a reference type; that is argued.

**Other readings.**

- The value is compared as verifier-assignable-to does, which takes a boxed value to its base class and its interfaces. stelem.ref of a boxed int32 to an array of object is then accepted. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`stelem.reference`](rules/stelem.md#stelem.reference), [`stelem.compatible`](rules/stelem.md#stelem.compatible)

## F-175

**Kind.** ambiguous

**About.** §I.8.6.1.2, the item on the literal constraint ("Fields that are so marked are not permitted to be referenced from CIL (they shall be in-lined to their constant value at compile time), but are available using reflection and tools that directly deal with the metadata."); §III.4.17, Description ("The value pushed on the stack can be used in calls to reflection methods in the system class library"); §II.16.1.2, the paragraph on literal ("literal fields become part of the metadata, but cannot be accessed by the code.")

May ldtoken name a literal field? §I.8.6.1.2 says that such a field is "not permitted to be referenced from CIL", and that it is "available using reflection". ldtoken names the field in CIL, and pushes a handle that is for use by reflection. Neither author raised this. Neither draft has a condition, so both accept it.

**Working choice.** Accepted. ldtoken does not access the field: it gives the handle by which reflection reaches it, and §I.8.6.1.2 allows that. ldflda, ldsfld and stfld do access the field, and are invalid for a literal one.

**Other readings.**

- §I.8.6.1.2 is taken by its letter: a token in the instruction is a reference from CIL, whatever it is used for. ldtoken of a literal field is then invalid. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`ldtoken.literalField`](rules/ldtoken.md#ldtoken.literalField)

## F-176

**Kind.** conflict

**About.** §II.14.6, the list of the delegate methods, item 1 ("the first having type System.Object"; "the first argument shall be an instance of the class (or one of its derived classes) that defines the target method"); §II.14.6, the paragraph after the example, sentence 2 ("The first argument to the constructor shall be the object on which the method is to be called"); §II.14.6.1, paragraph 2 ("an object reference, if the target is an instance method"), and the list of conditions for a binding, item 2; §III.4.21, Correctness, and Verifiability of virtual dispatch delegate creation, item 6; §III.4.21, Verifiability of interface dispatch delegate creation for static and instance methods, items 2a and 6; §I.8.6.1.5, the item on the type of the this pointer, sub-items 2 and 3; §I.8.9.7, item 1, paragraphs 1 and 2; §II.13.3, paragraph 2 ("instance and virtual methods of value types shall be coded to expect a managed pointer")

Can a delegate be made verifiably for an instance method of a value type V? §II.14.6 gives the constructor of a delegate a first parameter of type System.Object, and says that its argument is the object on which the method is to be called. §II.14.6.1 speaks of "an object reference, if the target is an instance method", and makes no exception for a value type. Both that section and the two lists of §III.4.21 ask that the target be verifier-assignable-to the this signature of the method. For a method of V that is not virtual §I.8.6.1.5 and §I.8.9.7 give V& for that signature. By the letter no target then suits. A V& is not verifier-assignable-to System.Object, so newobj of the delegate is invalid. Neither boxed V nor null is verifier-assignable-to V&, so with one of them it is unverifiable. For a virtual method of V the answer depends on its this signature. §I.8.6.1.5 gives boxed V, which boxed V suits, and §II.13.3 speaks for V&, which it does not. Findings F-102 and F-268 have that question. Item 6 of the list for ldftn speaks of a target that is a boxed value type, and so supposes that there can be one. A method that is named on System.Object, or on another base class or an interface of boxed V, has that type for its this signature, and boxed V suits it. The project's advisor raised this after the drafts were reconciled. Neither author's draft mentions it.

**Working choice.** By the letter, with no exception for a value type: the target is verifier-assignable-to the this signature of function, and correct for a parameter of type System.Object. The this signature is an input of the rule. Where it is V&, no target makes a verifiable delegate. For a method of V that is not virtual the input is V&. For a virtual one, after dup; ldvirtftn, a boxed V is accepted if the input is boxed V, and unverifiable if it is V&, which is what the working choices of F-102 and F-268 give. After ldftn a virtual method is unverifiable in any case (finding F-167).

**Other readings.**

- The object on which the method is called is the boxed V, since "A class definition for a value type defines both the (unboxed) value type and the associated boxed type" (§I.8.9.7), and a call through the delegate passes the method a pointer to the value in it. For a target, the this signature of every instance method of V is then read as boxed V. A delegate for such a method with a boxed V as its target is accepted, after ldftn for a method that is not virtual, and after dup; ldvirtftn for a virtual one. Nothing that the working choice accepts is rejected, since it accepts no target where the this signature is V&. Against this reading, §II.13.3 states the conversion of a boxed value to a managed pointer for a virtual method only. *Effect: it accepts something the working choice rejects.*
- The same for a virtual method only, by sub-item 3 of §I.8.6.1.5 and by the conversion of §II.13.3. A boxed V is then the target of a verifiable delegate after dup; ldvirtftn, also where the working choices of F-102 and F-268 give V&. For a method that is not virtual there is still no verifiable delegate. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`newobj.virtualTarget`](rules/newobj.md#newobj.virtualTarget), [`newobj.directTarget`](rules/newobj.md#newobj.directTarget)

**Shared definitions.** [`Newobj.DelegateType`](definitions.md#Codicil.Newobj.DelegateType)

## F-200

**Kind.** ambiguous

**About.** §III.1.7.2, paragraph 1, sentence 1; §III.1.7.6, the heading ("Branch verification constraints") and its one sentence; §III.2, paragraph 1, the sentence beginning "It is not valid CIL to branch"; §III.3.15, Description, paragraph 2, and Correctness; §III.3.46, Correctness

The target of a branch, a switch or a leave is not the first byte of an instruction of the method. Is the instruction invalid, or only unverifiable? The sentence "The target of all branch instruction shall be a valid branch target (see§III.1.7.2) within the method holding that branch instruction" stands under the heading "Branch verification constraints". But §III.1.7.2 says that the first bytes of the instructions are "the only valid instruction targets"; §III.2 says that "It is not valid CIL to branch to the instruction following the prefix"; the Correctness paragraph of leave says that "Correct CIL requires the computed destination lie within the current method"; and those of the branches ask for "all of the control transfer rules specified above", the rule on prefixes among them.

**Working choice.** Invalid, for every branch, switch and leave. Both authors answered so.

**Other readings.**

- Only unverifiable where no Correctness paragraph names the condition: a branch or a switch to an address outside the method, or within an instruction, is correct CIL that is not verifiable. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`br.target`](rules/br.md#br.target), [`brfalse.target`](rules/brfalse.md#brfalse.target), [`brtrue.target`](rules/brtrue.md#brtrue.target), [`beq.target`](rules/beq.md#beq.target), [`bge.target`](rules/bge.md#bge.target), [`bgeUn.target`](rules/bge.un.md#bgeUn.target), [`bgt.target`](rules/bgt.md#bgt.target), [`bgtUn.target`](rules/bgt.un.md#bgtUn.target), [`ble.target`](rules/ble.md#ble.target), [`bleUn.target`](rules/ble.un.md#bleUn.target), [`blt.target`](rules/blt.md#blt.target), [`bltUn.target`](rules/blt.un.md#bltUn.target), [`bneUn.target`](rules/bne.un.md#bneUn.target), [`switch.targets`](rules/switch.md#switch.targets), [`leave.target`](rules/leave.md#leave.target), [`method-flow.targetsBegin`](judgments/method-flow.md#method-flow.targetsBegin)

**Shared definitions.** [`Branches.ValidTarget`](definitions.md#Codicil.Branches.ValidTarget)

## F-201

**Kind.** silent

**About.** §III.3.17, Description, sentence 1; §III.3.18, Description, paragraphs 1 and 2; §III.3.66, Description, paragraph 2; §I.12.3.2.1, paragraph 3, the list of what the evaluation stack holds

The stack can hold a value of a user-defined value type or a typed reference. The sections of brfalse and brtrue name the types of their operand among those the CLI tracks, that of switch names none, and none of the three speaks of these values. May one of them be the operand? Finding F-007 asks the same of the instructions that read an operand type table. For throw the question is not open: its Correctness paragraph says that "Correct CIL ensures that object is always either null or an object reference (i.e., of type O)" (§III.4.31), and by convention C-1 any other operand is invalid. Nor is it for endfilter, whose value "shall be of type int32" (§III.3.34); what a value of any other type makes the code is finding F-214. Author 1 raised the question for this batch. Author 2's draft gives the working choice and records no question.

**Working choice.** No: the use is invalid. It is in none of the lists, and no source says what it would mean. This applies convention [C-2](../conventions.md).

**Other readings.**

- Such an operand makes brfalse, brtrue or switch unverifiable, and not invalid. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`brfalse.operand`](rules/brfalse.md#brfalse.operand), [`brtrue.operand`](rules/brtrue.md#brtrue.operand), [`switch.operand`](rules/switch.md#switch.operand)

**Shared definitions.** [`Branches.KindIn`](definitions.md#Codicil.Branches.KindIn)

## F-202

**Kind.** ambiguous

**About.** §III.1.8.1.4, paragraph 2; §III.3.5, Description, sentence 2 ("The effect is identical to performing a ceq instruction followed by a brtrue target."); §III.3.17, Description, sentence 1; §III.4.31, Verifiability; §III.3.57, Verifiability; §II.10.5.1, paragraph 1, sentence 3

May an uninitialized this be the operand of one of these instructions? §III.1.8.1.4 says that "No operations can be performed on an uninitialized this except for storing into and loading from the object’s fields". The sections of the instructions state no exception for a constructor. The question decides whether brfalse, brtrue, beq and bne.un may test the reference, and whether throw may throw it. For ret it makes no difference to a valid method: only a constructor has an uninitialized this, and an instance constructor "shall not return a value" (§II.10.5.1). Neither draft has a clause on this. Author 1 does not mention the question, and author 2 leaves it to the analysis of the method. The project's lead added the clause, under the working choice that the maintainer let stand for the loads and stores and that finding F-120 follows for the numeric instructions.

**Working choice.** Every instruction that takes the value as an operand is an operation on it, and is unverifiable. beq so agrees with ceq (finding F-120), as §III.3.5 says it does.

**Other readings.**

- Testing the reference does nothing to the object, and is allowed; so is throwing it. The rules of both drafts accept these uses. *Effect: it accepts something the working choice rejects.*
- The prohibition is a condition of correct CIL: the instruction is invalid. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`brfalse.initialized`](rules/brfalse.md#brfalse.initialized), [`brtrue.initialized`](rules/brtrue.md#brtrue.initialized), [`beq.initialized`](rules/beq.md#beq.initialized), [`bneUn.initialized`](rules/bne.un.md#bneUn.initialized), [`ret.initialized`](rules/ret.md#ret.initialized), [`throw.initialized`](rules/throw.md#throw.initialized)

## F-203

**Kind.** ambiguous

**About.** §III.3.17, Description, sentence 1, and Correctness; §III.3.18, Description, paragraphs 1 and 2, and Correctness; §III.1.8, paragraph 5

The Description of brfalse lists the types of value, and that of brtrue names two. As to the operand, the Correctness paragraphs of both require only "a minimum of one item on the stack". Is an operand of another type, an F for example, invalid, or only unverifiable? Author 2 raised the question. Author 1's draft gives the working choice and records no question.

**Working choice.** Invalid: the Description is normative text that names the types, among those the CLI tracks, that the operand has. This applies convention [C-1](../conventions.md).

**Other readings.**

- The Correctness paragraph is complete, and the types of the Description bind verification only: an operand of another type is unverifiable. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`brfalse.operand`](rules/brfalse.md#brfalse.operand), [`brtrue.operand`](rules/brtrue.md#brtrue.operand)

## F-204

**Kind.** ambiguous

**About.** §III.3.18, Description, paragraphs 1 and 2; §III.3.17, Description, sentence 1; §III.3.5, Description, sentence 2; §III.3.21, Description, paragraph 1

Which types may the operand of brtrue have? §III.3.18 says "value (of type native int)", and goes on: "If the value is an object reference (type O) then brinst (an alias for brtrue) transfers control if it represents an instance of an object". It names no other type. The section of the opposite instruction, brfalse, says "value (of type int32, int64, object reference, managed pointer, unmanaged pointer or native int)". And §III.3.5 says of beq that "The effect is identical to performing a ceq instruction followed by a brtrue target", where ceq pushes an int32 (§III.3.21). The two authors answered differently.

**Working choice.** int32, native int and O, which is author 2's answer. The int32 is needed for what §III.3.5 says of beq. No sentence says that brtrue takes an int64 or a managed pointer, and either is invalid. The question is open for the maintainer. This applies convention [C-2](../conventions.md).

**Other readings.**

- The words of §III.3.18 as printed: native int and O only. brtrue of an int32, the result of ceq for example, is then invalid. *Effect: it rejects something the working choice accepts.*
- Author 1's: the list of brfalse in §III.3.17, since brtrue is its opposite. An int64 and a managed pointer are then accepted too. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`brtrue.operand`](rules/brtrue.md#brtrue.operand)

**Shared definitions.** [`Branches.KindIn`](definitions.md#Codicil.Branches.KindIn)

## F-205

**Kind.** conflict

**About.** §III.1.5, Table III.4, the box O by O and footnote 2; §III.3.9, Description, paragraph 1; §III.1.1.4, sentence 2

The box of Table III.4 for two object references lists beq, bne.un and ceq, and its footnote adds cgt.un. §III.3.9 says of bgt.un that "The effect is identical to performing a cgt.un instruction followed by a brtrue target". Is bgt.un allowed on two object references? Both authors raised the question.

**Working choice.** No. The list and its footnote name the instructions, and bgt.un is not among them. §III.1.1.4 agrees: "the only comparison operations permitted are equality and inequality between two object references".

**Other readings.**

- bgt.un of two object references is accepted, as the cgt.un and the brtrue that it is said to be identical to are. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`bgtUn.table`](rules/bgt.un.md#bgtUn.table)

## F-206

**Kind.** ambiguous

**About.** §III.1.5, Table III.4, the box & by & and footnote 1; §I.12.1.5, the paragraph beginning "Arithmetic operations upon managed pointers", informative

The box of Table III.4 for two managed pointers has a check mark and is not shaded. Its footnote says that, except for the tests of equality, "these combinations make sense if both operands are known to be pointers to elements of the same array", and that "there is no security issue for a CLI that does not check this constraint". Is it a condition on an ordering branch that the two pointers point into one array? Both authors raised the question. That the informative §I.12.1.5 lists only the unsigned comparisons of managed pointers is in finding F-224.

**Working choice.** No. The footnote says when the comparison makes sense, and that it need not be checked. Whether two pointers point into one array is a fact about values, and verification "does not take advantage of any data values" (§III.1.8.1.1).

**Other readings.**

- It is a condition of verifiability. The types do not show that it holds, so an ordering branch on two managed pointers is unverifiable. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`bge.table`](rules/bge.md#bge.table), [`bgeUn.table`](rules/bge.un.md#bgeUn.table), [`bgt.table`](rules/bgt.md#bgt.table), [`bgtUn.table`](rules/bgt.un.md#bgtUn.table), [`ble.table`](rules/ble.md#ble.table), [`bleUn.table`](rules/ble.un.md#bleUn.table), [`blt.table`](rules/blt.md#blt.table), [`bltUn.table`](rules/blt.un.md#bltUn.table)

## F-207

**Kind.** silent

**About.** §III.3.66, Stack Transition, Description, paragraphs 1 and 2, Correctness and Verifiability

§III.3.66 names no type for the operand of switch. It says that switch "pops value off the stack and compares it, as an unsigned integer, to n", the number of targets, which is an unsigned int32 in the instruction stream. Which types may value have?

**Working choice.** int32, int64 and native int, each of which can be compared as an unsigned integer. The section does not say what the comparison would mean for an F, an object reference or a managed pointer, and each is invalid. Both authors answered so. Author 2 named convention C-1. The section names no type, so it is C-2. This applies convention [C-2](../conventions.md).

**Other readings.**

- int32 only, the type of n. *Effect: it rejects something the working choice accepts.*
- int32 and native int only, which can be combined with one another (§III.1.1.1), and not int64. *Effect: it rejects something the working choice accepts.*
- A value that is no integer makes the switch unverifiable, and not invalid. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`switch.operand`](rules/switch.md#switch.operand)

**Shared definitions.** [`Branches.KindIn`](definitions.md#Codicil.Branches.KindIn)

## F-208

**Kind.** ambiguous

**About.** §III.3.57, Description, paragraph 1, last sentence; §III.3.57, Correctness; §I.12.4, the list of restrictions, item 3; §III.1.8, paragraph 5

The stack "shall be empty except for the value to be returned" (§III.3.57), and "shall be empty after the return value is popped by a ret instruction" (§I.12.4). What is a ret that leaves something on the stack: invalid, or only unverifiable? The Correctness paragraph of ret speaks of "control constraints", and §III.1.8 asks for "the top items on the stack" only. Author 1 raised the question. Author 2's draft gives the working choice and records no question.

**Working choice.** Invalid. Both sentences say what shall be, §I.12.4 gives its sentence among the restrictions that "shall be observed", and neither stands under Verifiability.

**Other readings.**

- Unverifiable: this is no control constraint, and the top of the stack is what the diagram shows. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`ret.rest`](rules/ret.md#ret.rest)

## F-209

**Kind.** ambiguous

**About.** §III.3.57, Verifiability; §III.3.57, Description, paragraph 1, sentence 2; §III.1.8, paragraph 5

The value returned is not verifier-assignable-to the declared return type. Is ret invalid, or only unverifiable? The Verifiability paragraph states the condition: "Verification requires that the type of retVal is verifier-assignable-to the declared return type of the current method." The Description says that the return type "determines the type of value to be fetched from the top of the stack". The two authors divided the matter differently.

**Working choice.** Unverifiable, in every case, which is author 1's answer. The one condition on the type is stated with verifier-assignable-to in a Verifiability paragraph. The same question is open for the arguments of a call (F-001), for stloc (F-021) and for starg (F-109), and the four are to be ruled on together. This applies convention [C-1](../conventions.md).

**Other readings.**

- Author 2's: a value whose basic type differs from that of the return type is invalid, apart from an int32 for a native int and the reverse. Finer mismatches are unverifiable. An int64 returned from a method that returns int32 is then invalid. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*
- The same division, as author 2's draft states it, with what follows for a generic parameter X: a value of type boxed X returned as a constraint of X that is its own verification type and is not a reference type, int8 for example, is rejected, as invalid, since boxed X is an object reference and the constraint is not, although the relation verifier-assignable-to holds ("a boxed generic parameter is assignable-to" its constraint types, §III.1.8.1.1). That it holds rests on the working choice of finding F-040, and finding F-031 has the case of a constraint that is not its own verification type. *Effect: it rejects something the working choice accepts.*
- The basic types must be the same, and an int32 is not returned where a native int is declared, or the reverse. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`ret.verifiable`](rules/ret.md#ret.verifiable)

## F-210

**Kind.** conflict

**About.** §I.8.2.1.1, paragraph 1, last sentence, and the rationale after it; §III.1.8.1.2.1, the paragraph after the informative table, and its rationale; Augments, Ref Fields, “I.8.2.1.1 Managed pointers and related types”, amending §I.8.2.1.1; Augments, ByRefLike types in generics, “II.10.1.7”, amending §II.10.1.7; §I.8.6.1.3, the paragraph on the typed reference; Augments, Ref Fields, “I.8.6.1.1”, amending §I.8.6.1.1; Augments, Ref Fields, “I.8.6.1.3”, amending §I.8.6.1.3; §II.14.4.2, the list on managed pointers, item 1, informative

May verifiable code return a managed pointer, a typed reference or a value of another byref-like type? §I.8.2.1.1 says: "Using a managed pointer type for the return type of methods (§I.8.6.1.5) is not verifiable (§I.8.8)." §III.1.8.1.2.1 says: "A method can be defined as returning a managed pointer, but calls upon such methods are not verifiable. When returning byrefs, verification is done at the return site, not at the call site." Its rationale says that some of these returns are "perfectly verifiable" and some not, and that telling them apart "is a burden, and therefore not included in this standard". The augments document says that "Byref-like types have the same restrictions as byrefs", and that a typed reference is a byref-like type. For the accepting reading speak the words "verification is done at the return site"; the informative §II.14.4.2, by which a managed pointer can be returned as a value; and, for a typed reference, the amended §I.8.6.1.1: "This type shall only be used for parameters, the type of a field, return values and local variables." The two authors answered differently.

**Working choice.** No: such a ret is unverifiable, for all three. This is author 2's answer. A generic parameter that allows byref-like types counts as one of them. Whether the declared return type is a byref-like type other than the typed reference is an input.

**Other readings.**

- Author 1's: a managed pointer is returned like any other value, and the ret is verifiable if the value is verifier-assignable-to the return type. Verification rejects the call of such a method, and not the return. *Effect: it accepts something the working choice rejects.*
- The ret is verifiable where the pointer is shown to outlive the method, such as one to a field of an object. *Effect: it accepts something the working choice rejects.*
- The return is not correct CIL either, and the ret is invalid. For a managed pointer this rests on §I.8.2.1.1, by which managed pointer types "are only allowed for" the uses it lists. The augments document adds to the list instance fields of byref-like types, and not return types. For a typed reference the 6th edition had a prohibition by name: "nor shall it be used as the type of a field, element of an array, or return value" (§I.8.6.1.3). The augments document removes it, and its §I.8.6.1.1 lists return values among the uses of the type. What is left for this reading, for a typed reference as for any byref-like type, is that such types have "the same restrictions as byrefs" (§I.8.2.1.1, as amended). *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`ret.holdsNoAddress`](rules/ret.md#ret.holdsNoAddress)

**Shared definitions.** [`Ret.HoldsAddress`](definitions.md#Codicil.Ret.HoldsAddress), [`Method.Marks.Tracked`](definitions.md#Codicil.Method.Marks.Tracked)

## F-211

**Kind.** ambiguous

**About.** §III.1.8.1.4, paragraph 2, sentence 1; §III.1.8.1, last paragraph

"An object constructor shall not return unless a constructor for the base class or a different construct for the object’s class has been called on the newly constructed object." Is a ret that breaks this invalid, or only unverifiable? The sentence is in the description of the verification algorithm, and the section of ret does not repeat it. Both authors raised the question. The two authors of the judgment method-marks differ in the same way: for author 1 such a ret is invalid, for author 2 unverifiable.

**Working choice.** Unverifiable. The sentence says what verification asks, and §III.1.8.1 says that validity conditions are given with the instructions and in Partition II.

**Other readings.**

- Invalid: "shall not return" binds the constructor, and not only the verifier. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`ret.constructed`](rules/ret.md#ret.constructed)

## F-212

**Kind.** ambiguous

**About.** §III.1.8.1.4, paragraph 2, sentence 1; §I.8.9.9, paragraph 1, sentence 1

System.Object "does not inherit from any other object type" (§I.8.9.9), so its constructor has no constructor of a base class to call. Is it exempt from the condition that a constructor calls another before it returns? Author 2 raised the question. Author 1's draft makes no exemption and records no question. Both authors of the judgment method-marks exempt it: in their drafts the constructor of System.Object starts with no constructor owed. That judgment follows the working choice here, and does not tell System.Object apart.

**Working choice.** No exemption: the text states none.

**Other readings.**

- The constructor of System.Object may return at once: there is nothing to call. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`ret.constructed`](rules/ret.md#ret.constructed), [`method-marks.owedAtStart`](judgments/method-marks.md#method-marks.owedAtStart)

**Shared definitions.** [`Method.Marks.AtEntry`](definitions.md#Codicil.Method.Marks.AtEntry)

## F-213

**Kind.** ambiguous

**About.** Augments, Ref Fields, “III.1.7.7 Opt-in restrictions › III.1.7.7.1 (Version 11 and above) Escaping `this` from value type instance methods”; §III.3.57, Description, paragraph 1

In a module that opts in, with version 11 or above in its RefSafetyRulesAttribute, "Valid IL shall ensure that the `this` argument of an instance method on a value type does not escape the method" unless one of two conditions holds. The first is an annotation: "The method and any method it overrides are annotated with `System.Diagnostics.CodeAnalysis.UnscopedRefAttribute`. For a property accessor, the annotation may be applied to the property instead." The second is about where the instance is: "The value type instance resides in unmanaged memory, stack-allocated storage, or pinned GC heap storage." Returning the pointer, or one derived from it, is one way to escape. What does the rule for ret make of it? Whether a value comes from this is a fact about the data flow of the whole method, and where the instance resides is a fact of run time. Author 1's draft has one input, that the value escapes and the exemption by annotation does not hold, makes such a ret invalid, and does not count the exemption by residence. Author 2's draft has inputs for the escape and for each of the exemptions, and makes a ret invalid where the value escapes and no exemption holds.

**Working choice.** The rule for ret states no condition and takes no input. It records the passage. The judgment method-marks, which says what is kept along the paths of a method, keeps nothing of where a pointer came from (finding F-340), so that no judgment states the condition.

**Other readings.**

- Author 1's: ret is invalid if the value returned is this, or is derived from it, unless the exemption by annotation holds in full (the method, any method it overrides, or the property of an accessor), wherever the instance resides. *Effect: it rejects something the working choice accepts.*
- Author 2's: the same, unless the instance is given to reside in unmanaged memory, stack-allocated storage or pinned storage. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`ret.escape`](rules/ret.md#ret.escape)

## F-214

**Kind.** ambiguous

**About.** §III.3.34, Description, sentence 2; §III.3.34, Correctness and Verifiability

The value that endfilter takes "shall be of type int32". Is one of another type invalid, or only unverifiable? The sentence is in the Description; the Correctness paragraph speaks only of "control transfer restrictions"; and the Verifiability paragraph names the type again. Author 1 raised the question. Author 2's draft gives the working choice and records no question.

**Working choice.** Invalid, a native int included: normative text names the type, among those the CLI tracks, that the operand must have. This applies convention [C-1](../conventions.md).

**Other readings.**

- Unverifiable: the Verifiability paragraph states the condition, and the Correctness paragraph does not. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`endfilter.operand`](rules/endfilter.md#endfilter.operand)

## F-215

**Kind.** conflict

**About.** §III.3.34, Stack Transition; §III.3.34, Verifiability; §III.1.8, paragraph 5

The stack transition diagram of endfilter shows items beneath the value. Its Verifiability paragraph says that "The stack shall contain exactly one item (of type int32)." What is an endfilter with more than one item on the stack? Both authors raised the question.

**Working choice.** Unverifiable. The condition is in the Verifiability paragraph, and the diagram allows the other items.

**Other readings.**

- Invalid: "The verifiability section specifies only requirements for correct CIL generation that are not captured in that diagram" (§III.1.8, paragraph 5), so the sentence is a requirement of correct CIL. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*
- Accepted: the diagram governs, and the sentence is about the type of the item. Author 1 recorded this reading. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`endfilter.onlyItem`](rules/endfilter.md#endfilter.onlyItem)

## F-216

**Kind.** ambiguous

**About.** §III.3.34, Description, sentences 2 and 3, the list, and the sentence after it; §III.1.8.1.1, the paragraph on data values

The value that endfilter takes shall be "one of a specific set of values", 0 or 1. "The result of using any other integer value is unspecified." Must verification know that the value is 0 or 1? Author 2 raised the question. Author 1's draft gives the working choice, and says so where it says what the clause on the type leaves out.

**Working choice.** No. The types on the stack do not show the value, and verification "does not take advantage of any data values" (§III.1.8.1.1).

**Other readings.**

- Yes: an endfilter is unverifiable unless the value is shown to be 0 or 1. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`endfilter.value`](rules/endfilter.md#endfilter.value)

## F-217

**Kind.** conflict

**About.** §III.1.8.1.1, the paragraph beginning "With the exception of the unconditional branch instructions", sentence 1; §I.12.4.2.8.1, the note beginning "Most instructions can allow control to fall through"; §III.3.34, Description, paragraph 2, last sentence; §III.3.35, Description, paragraph 2, sentence 2; §III.3.46, Description, paragraph 1, sentence 1

"With the exception of the unconditional branch instructions, throw, rethrow, and ret, there is a control flow path from every instruction to the subsequent instruction" (§III.1.8.1.1). The sentence does not name leave, endfilter or endfinally. The note in §I.12.4.2.8.1 names all three among the instructions that do not fall through. Do they have a fall-through successor, that is, a path to the next instruction besides any transfer to a target? (A leave with offset zero names that instruction as its target.) Both authors raised the question for endfilter and endfinally, and author 1 for leave too.

**Working choice.** No. leave "unconditionally transfers control to target", so it is an unconditional branch; and the sections of endfilter and endfinally say that control goes back to the exception mechanism.

**Other readings.**

- Yes, by the words of §III.1.8.1.1: the state also goes to the next instruction, and has to be merged with the state there. A method that is accepted without that path can then be rejected. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`endfilter.result`](rules/endfilter.md#endfilter.result), [`endfinally.result`](rules/endfinally.md#endfinally.result), [`leave.result`](rules/leave.md#leave.result), [`method-flow.insideMethod`](judgments/method-flow.md#method-flow.insideMethod), [`method-flow.noFallIntoHandler`](judgments/method-flow.md#method-flow.noFallIntoHandler), [`method-flow.noFallOutOfBlock`](judgments/method-flow.md#method-flow.noFallOutOfBlock), [`method-flow.arrivals`](judgments/method-flow.md#method-flow.arrivals)

**Shared definitions.** [`Branches.exits`](definitions.md#Codicil.Branches.exits), [`Method.Flow.FallClassOf`](definitions.md#Codicil.Method.Flow.FallClassOf), [`Method.Flow.ArrivesFrom`](definitions.md#Codicil.Method.Flow.ArrivesFrom)

## F-218

**Kind.** ambiguous

**About.** §III.1.8.1.5, paragraph 2; §III.4.21, Verifiability, item 7 of each list on the creation of a delegate; §III.3.46, Description, paragraphs 1 and 2; §I.12.4.2.8.2.7, the heading

Verification fails "if a branch target is within these instruction sequences (other than at the start of the sequence)", those that create a delegate. Is the target of a leave a branch target in this sense? §I.12.4.2.8.2.7 has a heading "Branches" that does not list leave, which has a subclause of its own. Author 2 raised the question. Author 1's draft states no condition on these sequences for any instruction.

**Working choice.** Yes: leave "is similar to the br instruction" and transfers control to its target, and the condition is about where control can arrive.

**Other readings.**

- No: leave is no branch, and a leave to an address within such a sequence is accepted. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`leave.delegate`](rules/leave.md#leave.delegate)

## F-219

**Kind.** ambiguous

**About.** §I.12.4, the list of restrictions, item 5; §III.1.7.5, paragraphs 1-3; Augments, Backward branch constraints, “Backward branch constraints”

The augments document deletes the section "Backward branch constraints", and gives its number as II.1.7.5, for §III.1.7.5. Item 5 of the list in §I.12.4 makes a like demand: that the stack "shall normally be empty at the instruction following an unconditional control transfer instruction". The augments document does not mention it. Does it still stand? Both authors raised the question. Both authors of the judgment method-flow raised it again, and answered differently: author 2's draft states item 5, author 1's does not.

**Working choice.** It stands: the deletion is of §III.1.7.5 only.

**Other readings.**

- Author 1's, for the whole method: the reason that the augments document gives for the deletion (“These constraints were not enforced by any mainstream .NET runtime”) covers item 5 too, and it is no longer a condition. The method `br 3; pop; ret; ldnull; br 1` is then accepted, where the working choice makes it invalid: the last branch brings a null to address 1, which follows a br and which no earlier instruction names. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`method-flow.emptyAfterTransfer`](judgments/method-flow.md#method-flow.emptyAfterTransfer)

**Shared definitions.** [`Method.Flow.EmptyAfterTransfer`](definitions.md#Codicil.Method.Flow.EmptyAfterTransfer)

## F-220

**Kind.** conflict

**About.** §III.3.57, Verifiability, the note; §III.1.1.1, the item "Short integers", the list of when a value is truncated

The value returned is an int32 and the return type is a short integer. Is the value truncated? §III.1.1.1 counts the return from a method among the cases of truncation. The note in §III.3.57 says that "as the operation is stack-to-stack no representation changes occur". Author 2 raised the question.

**Working choice.** It is truncated: the note is informative.

**Other readings.**

- It is not truncated, and the caller may find a value outside the range of the type. *Effect: it has no established effect on a verdict.*

**Ruling.** None yet.

**Clauses.** None yet. No clause cites this finding. It is about the value that the caller receives. The rule for ret tracks types, and gives the same outcome under both readings.

## F-221

**Kind.** conflict

**About.** §III.3.6, Description, sentence 2, and the list after it

The Description of bge says first that its effect "is identical to performing a clt.un instruction followed by a brfalse target", and then that for integers it is that of clt followed by brfalse. Which holds for integers? Author 2 raised the question.

**Working choice.** clt: the list says so of integers by name.

**Other readings.**

- clt.un, for integers too. *Effect: it has no established effect on a verdict.*

**Ruling.** None yet.

**Clauses.** None yet. No clause cites this finding. It is about which way the branch goes, and the rule gives a successor for each way. The rows of Table III.4 are the same for clt and clt.un.

## F-222

**Kind.** conflict

**About.** §I.12.4, the list of restrictions, item 6; §III.4.24, Description; §I.12.4.2.8.1, the note beginning "Most instructions can allow control to fall through"

"All paths shall terminate with one of these instructions: ret, throw, jmp, or (tail. followed by call, calli, or callvirt)." The list leaves out rethrow. May a path end with one? Author 2 raised the question.

**Working choice.** Yes: a rethrow throws, and control does not go on to the next instruction.

**Other readings.**

- No: the list is complete, and a method with a path that ends in a rethrow is not valid. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`method-flow.pathEnds`](judgments/method-flow.md#method-flow.pathEnds)

**Shared definitions.** [`Method.Flow.EndsPath`](definitions.md#Codicil.Method.Flow.EndsPath)

## F-223

**Kind.** ambiguous

**About.** §I.12.1.5, the list on object references, item 3, informative ("beq, beq.s, bne, bne.s, ceq"); §III.3.14, the Format table; §II.15.4.1, the grammar of MethodBodyItem, the item Instr

The informative §I.12.1.5 names the instructions bne and bne.s. §III.3.14 has bne.un and bne.un.s only. Are bne and bne.s further names of these? Author 2 raised the question.

**Working choice.** No: they are a loose way of writing bne.un and bne.un.s.

**Other readings.**

- Yes: both are further spellings of the instruction in the assembly syntax. The grammar of Partition II does not exclude them: it lists no instruction, and for one it refers to Partition VI (§II.15.4.1, the item Instr), which is not among the sources that this project reads. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** None yet. No clause cites this finding. It is about the text form of the instruction, and the rules take the decoded one.

## F-224

**Kind.** conflict

**About.** §III.1.5, Table III.4, the box & by & and footnote 1; §I.12.1.5, the list on managed pointers, item 3, informative

Are the signed ordered comparisons allowed on two managed pointers? The box of Table III.4 for two managed pointers has a check mark, for all the instructions, where the informative §I.12.1.5 names only the unsigned ordered comparisons besides equality. That list does not say that it is complete, and the two texts conflict only if it is read so. Until 2026-12-22 this question was a part of finding F-134. The ruling on that finding does not cover it.

**Working choice.** The check mark for two managed pointers holds for every instruction of the table.

**Other readings.**

- The signed ordered comparisons are not allowed on two managed pointers. The branches bge, bgt, ble and blt on two managed pointers are then invalid. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`bge.table`](rules/bge.md#bge.table), [`bgt.table`](rules/bgt.md#bgt.table), [`ble.table`](rules/ble.md#ble.table), [`blt.table`](rules/blt.md#blt.table)

**Shared definitions.** [`Numeric.ComparisonTable`](definitions.md#Codicil.Numeric.ComparisonTable)

## F-004

**Kind.** silent

**About.** §III.3.46, Verifiability; §III.1.8, whole section; §I.12.4.2.8.2, the sentence beginning "If all rules are satisfied"

The Verifiability paragraph of leave says only "See §III.1.8 for details", and §III.1.8 does not mention leave. The conditions on leave are in §I.12.4.2.8.2.8. The subclause above it, §I.12.4.2.8.2, says that an instruction which satisfies all such rules is valid with respect to exception handling.

**Working choice.** Every condition of §I.12.4.2.8.2.8 is a validity condition. The finding is about these alone. leave has one condition of verifiability beside them, on the sequences of instructions that create a delegate (§III.1.8.1.5), which is under finding F-218.

**Other readings.**

- The conditions of §I.12.4.2.8.2.8 are what the Verifiability paragraph of leave refers to: a leave that fails one is unverifiable, and not invalid. Against this reading, §I.12.4.2.8.2 states its rules as rules of validity, and the reference to §III.1.8 gives no ground to set that aside. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`leave.srcSealed`](rules/leave.md#leave.srcSealed), [`leave.srcProtected`](rules/leave.md#leave.srcProtected), [`leave.srcCatch`](rules/leave.md#leave.srcCatch), [`leave.tgtHandler`](rules/leave.md#leave.tgtHandler), [`leave.tgtProtected`](rules/leave.md#leave.tgtProtected)

**Shared definitions.** [`Exceptions.LeaveAllowed`](definitions.md#Codicil.Exceptions.LeaveAllowed)

## F-005

**Kind.** ambiguous

**About.** §I.12.4.2.8.2.8, source, rules 2 and 3

The phrase "the first instruction of a disjoint protected block" does not say what the block is disjoint from. In source rule 2 of §I.12.4.2.8.2.8, the block is presumably disjoint from the protected block that contains the source, the leave instruction. In source rule 3 the source is in a handler, and the candidates are that handler, its associated protected block, or the whole exception entry. §I.12.4.2.7 defines "disjoint" for pairs of exception entries, not for pairs of blocks. The candidates give different results only for a protected block that overlaps the handler, or its associated protected block, without lying within it. §I.12.4.2.7 allows no such block. By its rules for pairs of exception entries, a protected block that shares an address with one of those two regions lies within it, or is the associated protected block itself, or encloses the whole entry. In the first two cases the target is within the handler or within the associated protected block, which rule 3 allows in any case; in the third no candidate calls the block disjoint. So the candidates agree on every exception table that §I.12.4.2.7 allows. That is argued here; it is not a theorem of the library. The rule takes the exception table as given and does not check it against §I.12.4.2.7, so on a table that subclause forbids the candidates can differ. Whether such a table is valid is finding F-068.

**Working choice.** The protected block in that phrase is disjoint from the block that contains the source: in rule 2 the protected block that contains it, and in rule 3 the handler that contains it. Two blocks are disjoint when they share no address.

**Other readings.**

- In rule 3 the block is disjoint from the handler's associated protected block. The reading changes the answer both ways, on tables that §I.12.4.2.7 forbids. It accepts a leave from the handler to the first instruction of a protected block that overlaps the handler, starts before it and shares no address with the associated protected block. It rejects a leave from the handler to the first instruction of a protected block that overlaps the associated protected block, starts before it and shares no address with the handler. *Effect: it rejects something the working choice accepts.*
- In rule 3 the block is disjoint from the whole exception entry: from the handler and from its associated protected block. On a table that §I.12.4.2.7 forbids, a leave from the handler to the first instruction of a protected block that overlaps the associated protected block, starts before it and shares no address with the handler is then rejected. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`leave.srcCatch`](rules/leave.md#leave.srcCatch)

**Shared definitions.** [`Exceptions.DisjointProtected`](definitions.md#Codicil.Exceptions.DisjointProtected), [`Exceptions.LeaveOutward`](definitions.md#Codicil.Exceptions.LeaveOutward), [`Exceptions.LeaveSource3`](definitions.md#Codicil.Exceptions.LeaveSource3)

## F-010

**Kind.** conflict

**About.** §III.3.46, Description, paragraph 2; §I.12.4.2.8.2.8, source, rule 1, and the note after it

According to its description, leave "can be used to exit a try, filter, or catch block". Partition I disagrees. Its §I.12.4.2.8.2.8 says that if the source is within a filter the target shall be within the same filter. The note that follows says control "cannot be transferred out of a filter, fault handler, or finally handler via the leave(.s) instruction".

**Working choice.** Follow §I.12.4.2.8.2.8, which states the rule: leave cannot exit a filter.

**Other readings.**

- Follow the description of leave in Partition III: leave can exit a filter. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`leave.srcSealed`](rules/leave.md#leave.srcSealed)

**Shared definitions.** [`Exceptions.LeaveSource1`](definitions.md#Codicil.Exceptions.LeaveSource1)

## F-020

**Kind.** conflict

**About.** §III.3.34, Description, the sentence beginning "In particular"; §III.3.35, Description, the sentence beginning "In particular"; §I.12.4.2.8.2.8, source, rule 1; §I.12.4.2.8.2, the sentence in parentheses beginning "Obviously"

The description of endfilter says that "it is not valid to execute a ret or leave instruction within a filter block", and that of endfinally that it is not valid "to execute a ret or leave instruction within a finally (or fault) block". Yet source rule 1 of §I.12.4.2.8.2.8 allows a leave whose source is within a filter, fault handler or finally handler, if its target is within the same one. §I.12.4.2.8.2 says that an instruction its rules allow "shall still follow all other validity rules". Read together, these passages say that no leave within such a region is valid, even one that source rule 1 allows.

**Working choice.** The rule written so far follows source rule 1 alone: it accepts a leave within a filter, fault handler or finally handler whose target is within the same one. That accepts what the descriptions of endfilter and endfinally call not valid.

**Other readings.**

- The descriptions of endfilter and endfinally govern as well: a leave whose source is within a filter, a fault handler or a finally handler is invalid, wherever its target is. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`leave.srcSealed`](rules/leave.md#leave.srcSealed)

**Shared definitions.** [`Exceptions.LeaveSource1`](definitions.md#Codicil.Exceptions.LeaveSource1), [`Exceptions.LeaveAllowed`](definitions.md#Codicil.Exceptions.LeaveAllowed), [`Exceptions.LeaveNotInFilterFinallyOrFault`](definitions.md#Codicil.Exceptions.LeaveNotInFilterFinallyOrFault)

## F-011

**Kind.** ambiguous

**About.** §III.3.42, Description, paragraph 1; §III.3.62, Description, paragraph 1; §I.12.1.1.1, last paragraph; §I.8.7, the definitions of reduced type and verification type; §I.8.7.2, paragraph 3 (pointer-element-compatible-with); §III.3.44, Verifiability, sentence 1; §III.1.1, paragraph 1, the list of basic CLI types ("Pointer types ( native unsigned int and &)"); §III.1.1.5.1, paragraphs 1-2 (unmanaged pointers "can be used in any way that an integer can be used"); §I.12.3.2.1, paragraph 3 (what the evaluation stack holds); Augments, Transient pointers, “Transient pointers”, amending §I.12.3.2.1; §III.1.1.5, paragraph 1 and the sentence after its list ("None of these operations is allowed in verifiable code."); §III.1.8, the paragraph beginning "It is perfectly acceptable to generate correct CIL code that is not verifiable"

The description of ldind gives addr as "an unmanaged pointer, native int, or managed pointer, &", as if an unmanaged pointer and a native int were different stack types. The description of stind gives it as "an unmanaged pointer, type native int, or managed pointer, type &". §I.12.1.1.1 says of the unmanaged pointer types of the metadata that "these types are translated into type native unsigned int for use by the VES", and §I.8.7 gives native unsigned int the reduced type native int, which is also its verification type.

**Working choice.** An unmanaged pointer on the stack has type native int, as stind says and as §I.12.1.1.1 and §I.8.7 together imply. ldind accepts as an address a managed pointer or a native int. Native int is the verification type of an unmanaged pointer type, and native int& is that of a managed pointer to one. The second of these follows a decision of the maintainer of 2026-12-21 on this working choice. Its ground: §I.12.1.1.1 translates an unmanaged pointer type into native unsigned int "for use by the VES"; rule 1 of the verification type (§I.8.7) gives native unsigned int the verification type native int; and rule 2 gives native int& for a managed pointer whose element has the reduced type native int. The letter of rule 2 does not give it. That rule is for "a managed pointer type S&" where the reduced type of S is one of the types it lists, and int32* is not one of them, so without the decision rule 3 applies, "Otherwise, the verification type is itself", and int32*& is its own verification type. The decision does not touch the reduced type, and so not the element type of an array. On the loads and stores: ldloca pushes a managed pointer to "the verification type (§I.8.7) of the local variable" (§III.3.44), which for a local variable of type int32* is native int&. That address may be stored to a local variable of type int32*& and to one of type native int&. ldarga and starg behave alike. A consequence of the decision: int32*& and int64*& have the same verification type, so a managed pointer to one unmanaged pointer type is pointer-element-compatible-with (§I.8.7.2) a managed pointer to any other (`unmanaged_byref_pointer`), and may be stored where the other is expected. The unmanaged pointer types themselves are related in the same way under this choice (`unmanaged_native_both`). The finding stays open for observation. Request OR-021 has cases on the stores, and request OR-016 has one on arithmetic. What follows about the other readings is said of a program in which no type is declared to implement, as an interface, an unmanaged pointer type or a managed pointer to one. The library's type of programs admits such a declaration, and no interface is such a type. There is one exception besides: where a generic parameter X is constrained to an unmanaged pointer type, or to a managed pointer to one, another reading may accept a store that this choice rejects. An example: take X whose only constraint is int32*, and a store of boxed X to a slot of type int32*. Under each other reading int32* is its own verification type, and rule 8 of verifier-assignable-to takes boxed X to it. Under this choice the slot has the verification type native int, and no rule takes boxed X to that (`boxed_param_unmanaged_constraint`). Whether a program may declare such a constraint is not settled; finding F-031 gives the passages of §II.9.11.

**Other readings.**

- An unmanaged pointer is a stack type of its own, distinct from native int, and ldind accepts an address of that type as correct CIL. This reading rests on the letter of §I.8.7, whose rule 3 of the verification type, "Otherwise, the verification type is itself", leaves an unmanaged pointer type as it is, and on the punctuation of the description of ldind (§III.3.42). Against it are §I.12.1.1.1, §III.1.1 and §III.1.1.5.1, which treat an unmanaged pointer as an unsigned integer of native size, and §I.12.3.2.1, whose list of what the evaluation stack holds names no unmanaged pointer type but the transient pointer, which the augments document deletes. Its effect on arithmetic: under the working choice a value loaded from a location of unmanaged pointer type is a native int, and adding an int32 or a native int to it is verifiable (Table III.2). Under this reading a rule can tell that the operand is a pointer, and §III.1.1.5 says of adding an integer to a pointer that "None of these operations is allowed in verifiable code"; §III.1.8 names "the pointer arithmetic versions of add" among the uses that are not verifiable. So this reading makes unverifiable an add that the working choice accepts. The rules for add and sub state the condition, for an operand whose type is an unmanaged pointer type: the clauses `add.addresses` and `sub.addresses`, under finding F-123. Its effect on the loads and stores (`Reading.unmanagedAsOwnType`): ldarg of an int32* argument pushes int32*, and ldarga and ldloca of an int32* slot push int32*&. The store of a native int to a slot of type int32*, which the working choice accepts, is rejected, and so is the store of an int32*& that ldloca pushed to a slot of type native int&. The store of that address to a slot of type int32*& is accepted, as under the working choice. A managed pointer to one unmanaged pointer type may not be stored as a managed pointer to another. So the reading rejects some stores that the working choice accepts. It accepts none that the working choice rejects, in a program of the kind that the working choice above names and with the exception given there (`verifier_working_of_other` and `pushed_alike`). *Effect: it rejects something the working choice accepts.*
- An unmanaged pointer type is its own verification type, by rule 3 of the definition in §I.8.7, and only its intermediate type is native int (`Reading.unmanagedNativeAtIntermediate`). ldarg of an int32* argument then pushes native int, as under the working choice, and a native int may be stored to an int32* slot. ldarga and ldloca of an int32* slot push int32*& and not native int&. The store of that address to a slot of type int32*& is accepted, as under the working choice, and its store to a slot of type native int&, which the working choice accepts, is rejected. A managed pointer to one unmanaged pointer type may not be stored as a managed pointer to another. So this reading too rejects some stores that the working choice accepts. It accepts none that the working choice rejects, in a program of the same kind and with the same exception (`verifier_working_of_other` and `pushed_alike`). *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`ldloc.result`](rules/ldloc.md#ldloc.result), [`ldloca.result`](rules/ldloca.md#ldloca.result), [`stloc.verifiable`](rules/stloc.md#stloc.verifiable), [`ldarg.result`](rules/ldarg.md#ldarg.result), [`ldarga.result`](rules/ldarga.md#ldarga.result), [`starg.correct`](rules/starg.md#starg.correct), [`starg.verifiable`](rules/starg.md#starg.verifiable), [`add.addresses`](rules/add.md#add.addresses), [`sub.addresses`](rules/sub.md#sub.addresses), [`box.assignable`](rules/box.md#box.assignable), [`initobj.assignable`](rules/initobj.md#initobj.assignable), [`ldflda.result`](rules/ldflda.md#ldflda.result), [`ldsfld.result`](rules/ldsfld.md#ldsfld.result), [`stfld.correct`](rules/stfld.md#stfld.correct), [`stfld.verifiable`](rules/stfld.md#stfld.verifiable), [`ldobj.assignable`](rules/ldobj.md#ldobj.assignable), [`ldobj.result`](rules/ldobj.md#ldobj.result), [`stind.correct`](rules/stind.md#stind.correct), [`stind.suffix`](rules/stind.md#stind.suffix), [`newobj.signature`](rules/newobj.md#newobj.signature), [`newobj.correct`](rules/newobj.md#newobj.correct), [`newobj.verifiable`](rules/newobj.md#newobj.verifiable), [`ret.verifiable`](rules/ret.md#ret.verifiable), [`call.calls.tailResult`](rules/call.md#call.calls.tailResult), [`call.calls.thisCorrect`](rules/call.md#call.calls.thisCorrect), [`call.calls.thisVerifiable`](rules/call.md#call.calls.thisVerifiable), [`call.calls.correct`](rules/call.md#call.calls.correct), [`call.calls.verifiable`](rules/call.md#call.calls.verifiable), [`call.calls.result`](rules/call.md#call.calls.result), [`callvirt.calls.tailResult`](rules/callvirt.md#callvirt.calls.tailResult), [`callvirt.calls.thisCorrect`](rules/callvirt.md#callvirt.calls.thisCorrect), [`callvirt.calls.thisVerifiable`](rules/callvirt.md#callvirt.calls.thisVerifiable), [`callvirt.calls.correct`](rules/callvirt.md#callvirt.calls.correct), [`callvirt.calls.verifiable`](rules/callvirt.md#callvirt.calls.verifiable), [`callvirt.pointsTo`](rules/callvirt.md#callvirt.pointsTo), [`callvirt.calls.result`](rules/callvirt.md#callvirt.calls.result), [`ldind.assignable`](rules/ldind.md#ldind.assignable), [`method-flow.sameKinds`](judgments/method-flow.md#method-flow.sameKinds), [`method-flow.merge`](judgments/method-flow.md#method-flow.merge)

**Shared definitions.** [`Numeric.ExplicitAddress`](definitions.md#Codicil.Numeric.ExplicitAddress), [`Types.Reading`](definitions.md#Codicil.Types.Reading), [`Types.Pointee`](definitions.md#Codicil.Types.Pointee), [`Types.Verification`](definitions.md#Codicil.Types.Verification), [`Types.Intermediate`](definitions.md#Codicil.Types.Intermediate), [`Types.unmanaged_native_both`](definitions.md#Codicil.Types.unmanaged_native_both), [`Types.unmanaged_loaded_as`](definitions.md#Codicil.Types.unmanaged_loaded_as), [`Types.unmanaged_byref_verification`](definitions.md#Codicil.Types.unmanaged_byref_verification), [`Types.unmanaged_byref_pointer`](definitions.md#Codicil.Types.unmanaged_byref_pointer), [`Types.verifier_working_of_other`](definitions.md#Codicil.Types.verifier_working_of_other), [`Types.boxed_param_unmanaged_constraint`](definitions.md#Codicil.Types.boxed_param_unmanaged_constraint), [`Types.Decide.verifierApart`](definitions.md#Codicil.Types.Decide.verifierApart), [`Types.Decide.Apart.region_all`](definitions.md#Codicil.Types.Decide.Apart.region_all), [`Calls.Pushed`](definitions.md#Codicil.Calls.Pushed), [`Method.Flow.SlotKindOf`](definitions.md#Codicil.Method.Flow.SlotKindOf)

## F-022

**Kind.** ambiguous

**About.** §III.3.42, Description, paragraph 1; §III.3.62, Description, paragraph 1; §III.4.5, Description, sentence 3 ("dest is an unmanaged pointer (native int), or a managed pointer (&)."); §III.4.13, Description, sentence 3 ("src is an unmanaged pointer (native int), or a managed pointer (&)."); §III.3.62, Correctness, sentence 1 ("Correct CIL ensures that addr is a pointer to T"); §III.1.1.5.2, the item "Managed pointers are not interchangeable with object references."; §III.1.8, paragraph 5

The Description of ldind says what addr is. It is not a Correctness paragraph, and the standard does not say whether an addr of another type, such as an object reference, makes the instruction invalid or only unverifiable. The same question arises for the address of stind, initobj and ldobj, whose Descriptions name the same two types. For stind the Correctness paragraph says besides that addr is "a pointer to T". Both authors raised the question, for all four, and answered alike.

**Working choice.** An address that is neither a managed pointer nor a native int makes the instruction invalid: the Description names the types, among those tracked by the CLI, that the operand must have. This applies convention [C-1](../conventions.md).

**Other readings.**

- Only the Correctness paragraph states conditions of validity. For ldind, initobj and ldobj, an address of another type makes the instruction unverifiable, by the Verifiability paragraph, and not invalid. For stind it stays invalid: the Correctness paragraph asks for a pointer, and an object reference is none. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`initobj.address`](rules/initobj.md#initobj.address), [`ldobj.address`](rules/ldobj.md#ldobj.address), [`stind.address`](rules/stind.md#stind.address), [`ldind.address`](rules/ldind.md#ldind.address)

## F-027

**Kind.** ambiguous

**About.** §III.3.42, Correctness, sentence 1; §III.3.42, Verifiability, paragraph 2; §III.1.8, paragraph 5

The Correctness paragraph of ldind asks that the instruction be used "in a manner consistent with the type of the pointer". It does not say at which level of type that is stated, or by what relation. The Verifiability paragraph names a relation, assignable-to, but for verification only.

**Working choice.** A pointer to a type that is not assignable-to the type the instruction names makes ldind unverifiable. The requirement of the Correctness paragraph has no clause of its own, so such an ldind is reported as unverifiable even where another reading would call it invalid. This is the third draft's rule. Both authors, neither of whom saw it, made the sentence a condition of validity, each over a relation of its own: the two other readings are theirs. ldind.i4 through an int8& is accepted under the working choice, since int8 is assignable-to int32 (rule 3 of §I.8.7.3). Finding F-144 asks how wide a store or an initialization may be. This applies convention [C-1](../conventions.md).

**Other readings.**

- Author 1's: the Correctness sentence is a condition of validity, and consistent means what the Verifiability paragraph asks: the type pointed to is assignable-to the type the instruction names, and a reference type for ldind.ref. An ldind through a pointer whose type fails it is invalid. The same loads are accepted. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*
- Author 2's: the Correctness sentence is a condition of validity, over a relation narrower than assignable-to: the type pointed to and the type the instruction names have the same verification type (§I.8.7), which keeps the storage widths apart; for ldind.ref the type pointed to is one of object references. ldind.i4 through an int8& is then invalid, and so is ldind.r8 through a float32&, where the working choice accepts both. Against this reading, §III.1.8 says that verification tests the requirements for correct CIL as well, and the Verifiability paragraph of ldind tests only assignable-to. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`ldind.reference`](rules/ldind.md#ldind.reference), [`ldind.assignable`](rules/ldind.md#ldind.assignable)

## F-014

**Kind.** conflict

**About.** Augments, Backward branch constraints, “Backward branch constraints”, amending §III.1.7.5; §III.1.7.5, whole section

The augments document says that “Section "II.1.7.5 Backward branch constraints" is deleted”. The section with that title is §III.1.7.5, not a section of Partition II.

**Working choice.** Read as §III.1.7.5: that section is deleted.

**Other readings.**

- Read as printed: the text deletes a section of Partition II that does not exist, and §III.1.7.5 stands. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`method-flow.emptyAfterTransfer`](judgments/method-flow.md#method-flow.emptyAfterTransfer)

**Shared definitions.** [`Method.Flow.EmptyAfterTransfer`](definitions.md#Codicil.Method.Flow.EmptyAfterTransfer)

## F-015

**Kind.** conflict

**About.** Augments, Unsigned data conversion with overflow detection, “III.3.19, conv.ovf.to type.un (page 354)”, amending §III.3.29; §III.3.29, whole section; §III.3.19, whole section

A heading of the augments document reads "III.3.19, conv.ovf.to type.un (page 354)". §III.3.19 is call. Both the instruction the heading names and the page it gives are those of §III.3.29, `conv.ovf.<to type>.un`.

**Working choice.** Read as §III.3.29. The text under the heading does not amend call.

**Other readings.**

- Read as printed: the text under the heading amends §III.3.19, call. What that would change in the rule for call has not been worked out: the text is about converting a value, and call converts none. *Effect: it has no established effect on a verdict.*

**Ruling.** None yet.

**Clauses.** None yet. No rule for `conv.ovf.<to type>.un` is written yet.

## F-016

**Kind.** conflict

**About.** Augments, Signatures, “3. Custom modifiers can go in more places than specified”; Augments, Signatures, “5. TypeSpecs can encode more than specified”; §II.23.2.12, whole section

Under "Signatures", items 3 and 5 of the augments document refer to "II.23.21.12" for the grammar of Type. The grammar of Type is §II.23.2.12.

**Working choice.** Read as §II.23.2.12.

**Other readings.**

- Read as printed: the reference names no section of the standard, and the two items say nothing about §II.23.2.12. No rule reads the signature grammars, so no verdict of a rule written so far would change. *Effect: it has no established effect on a verdict.*

**Ruling.** None yet.

**Clauses.** None yet. The signature grammars define metadata, which the checker takes as given. No rule cites them.

## F-008

**Kind.** conflict

**About.** §III.1.8.1.3, paragraph 2 ("the compatibility function defined in §III.1.8.1.2.2"); §III.1.8.1.2.3, whole section; §III.1.8.1.2, paragraph 1

The merge rules, and the introduction to the verification type system, cite §III.1.8.1.2.2 for the type compatibility rules. That subclause is about controlled-mutability managed pointers; the relation is defined in §III.1.8.1.2.3.

**Working choice.** Read both citations as §III.1.8.1.2.3.

**Other readings.**

- Read as printed: the merge uses what §III.1.8.1.2.2 defines. That subclause defines no compatibility function. On merging it says only: “At control flow points, a controlled-mutability managed pointer can be merged with a managed pointer of the same type to yield a controlled-mutability managed pointer.” Rules 1 and 2 of the merge would then have no defined meaning. The merges the text defines would be that one and rule 3, which merges two object types to their closest common supertype. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`method-flow.merge`](judgments/method-flow.md#method-flow.merge)

**Shared definitions.** [`Types.Merge`](definitions.md#Codicil.Types.Merge)

## F-060

**Kind.** conflict

**About.** §I.12.4.2.8.2.2, source, rule 1, and the note after it (“The catch handler need not be the innermost enclosing exception-handling block. For example, the rethrow may be within a finally that is within a catch.”); §III.4.24, Correctness (“Correct CIL uses this instruction only within the body of a catch handler (not of any exception handlers embedded within that catch handler).”); §I.12.4.2.8.2, paragraph 2, the sentence in parentheses (“Obviously, the instruction shall still follow all other validity rules.”); §I.4.2, the list of markers of informative text (“[Note: … end note]”) and the last sentence (“Unless text is identified as being informative, it is normative.”)

Partition I allows a rethrow within a finally handler that is within a catch handler: its rule asks only that the rethrow be enclosed in a catch handler, and its note gives this case as an example. §III.4.24 says that correct CIL uses rethrow only within the body of a catch handler, “not of any exception handlers embedded within that catch handler”. May a rethrow stand in a handler that is nested within a catch handler? Author 1 allowed it; author 2 did not.

**Working choice.** §III.4.24 applies as well: such a rethrow is not allowed. The rethrow is in the body of a catch handler and in no other handler embedded within that catch handler (`RethrowNotInEmbeddedHandler`, part of `RethrowAllowed`). The rule of Partition I says only “Shall be enclosed in a catch handler”; what allows the embedded case is a note, and notes are informative (§I.4.2), while the Correctness paragraph of §III.4.24 is normative. A rethrow within a protected block nested in the catch handler stays allowed: a protected block is not a handler.

**Other readings.**

- Partition I alone: a rethrow is allowed when some catch handler encloses it, whatever lies between, as the note of §I.12.4.2.8.2.2 says (`RethrowAllowedPartitionI`). *Effect: it accepts something the working choice rejects.*
- The innermost block enclosing the rethrow, of any kind, shall be a catch handler, so that a protected block between the catch handler and the rethrow is not allowed either. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`rethrow.notEmbedded`](rules/rethrow.md#rethrow.notEmbedded)

**Shared definitions.** [`Exceptions.RethrowSource`](definitions.md#Codicil.Exceptions.RethrowSource), [`Exceptions.RethrowNotInEmbeddedHandler`](definitions.md#Codicil.Exceptions.RethrowNotInEmbeddedHandler), [`Exceptions.RethrowAllowed`](definitions.md#Codicil.Exceptions.RethrowAllowed)

## F-061

**Kind.** conflict

**About.** §I.12.4.2.8.2.2, source, rule 1 (“Shall be enclosed in a catch handler”); §III.4.24, Description, sentence 1, and Correctness; §III.3.34, Description, the paragraph beginning “Control cannot be transferred into a filter block” (“Control cannot be transferred out of a filter block except through the use of a throw instruction or executing the final endfilter instruction.”); §I.12.4.2.7, paragraph 6, bullet 1 (“the enclosing region shall not be a filter”), and paragraph 8 (a filter and a handler are distinct kinds of exception-handling block); §II.19, paragraph 2, sentence 1 (“No two handlers (fault, filter, catch, or finally) can have the same starting address.”)

An exception entry may nest within the handler of another, so a filter may lie within a catch handler. A rethrow in that filter is enclosed in the catch handler, as the rule of Partition I asks. May it stand there? No text decides it, and the question has two layers. First: is a filter one of the “exception handlers embedded within that catch handler” of §III.4.24? §II.19 lists “handlers (fault, filter, catch, or finally)”, while §I.12.4.2.7 distinguishes a filter from a handler region. Second: is rethrow among the exits §III.3.34 allows from a filter, “except through the use of a throw instruction or executing the final endfilter instruction”? Its later sentence speaks of an exception “thrown inside the filter block” being intercepted. Author 2 raised this; author 1 allowed it without a finding.

**Working choice.** Not allowed: the rethrow is not within a filter that lies within the catch handler (`RethrowNotInFilterWithinCatch`, part of `RethrowAllowed`). This is taken under convention C-3: the text gives no ground to choose between the readings, the other reading accepts everything this one accepts and more, and the project's advisor, reading the passages independently, agrees that the text gives no ground. This applies convention [C-3](../conventions.md).

**Other readings.**

- The rethrow is allowed, since the catch handler encloses it and a filter is not a handler embedded in it, and rethrow throws (`RethrowAllowedNoEmbedded`, or `RethrowAllowedPartitionI` if F-060 is ruled the other way too). *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`rethrow.notInFilter`](rules/rethrow.md#rethrow.notInFilter)

**Shared definitions.** [`Exceptions.RethrowSource`](definitions.md#Codicil.Exceptions.RethrowSource), [`Exceptions.RethrowNotInFilterWithinCatch`](definitions.md#Codicil.Exceptions.RethrowNotInFilterWithinCatch), [`Exceptions.RethrowAllowed`](definitions.md#Codicil.Exceptions.RethrowAllowed)

## F-062

**Kind.** conflict

**About.** §I.12.4.2, paragraph 2, sentence 2 (“A single protected block shall have exactly one handler associated with it”); §II.19, paragraph 1, sentence 3 (“It can then associate one or more handlers with that try block.”); §I.12.4.2.7, paragraph 6, bullet 3 (“They mutually protect”)

§I.12.4.2 says a single protected block shall have exactly one handler. §II.19 says one or more handlers can be associated with a try block, and §I.12.4.2.7 allows two entries to “mutually protect”: “the protected blocks are the same”. Is a method whose exception table has two entries with the same protected block allowed? Both authors raised this and answered alike.

**Working choice.** Yes. The sentence of §I.12.4.2 is read as saying that each exception entry has exactly one handler; this holds by the form of an entry. Two entries may share a protected block when they mutually protect, as §I.12.4.2.7 states.

**Other readings.**

- No two entries may have the same protected block: the condition “mutually protect” of §I.12.4.2.7 can then never be met. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`method-flow.pairAllowed`](judgments/method-flow.md#method-flow.pairAllowed)

**Shared definitions.** [`Exceptions.Entry`](definitions.md#Codicil.Exceptions.Entry), [`Exceptions.Table`](definitions.md#Codicil.Exceptions.Table), [`Exceptions.NestsWithin`](definitions.md#Codicil.Exceptions.NestsWithin)

## F-063

**Kind.** ambiguous

**About.** §I.12.4.2.7, paragraph 2, bullet 1 (“Optional: a type token (the type of exception to be handled) or filterstart”); §I.12.4.2.7, paragraph 7 (“only a filtered handler … can have a filter”); §II.19.3, the production for catch (“catch TypeReference HandlerBlock”); §II.19.4, the productions for filter

§I.12.4.2.7 lists the type token or the filterstart of an entry as optional. Is each optional for every kind of handler, or does a catch handler always have a type token and a filtered handler always a filterstart? Author 2 raised this; author 1 required the datum by the form of a handler without a finding.

**Working choice.** A catch handler has a type token and a filtered handler a filterstart; a finally or fault handler has neither. “Optional” covers the union of the kinds. The form of `Handler` builds this in.

**Other readings.**

- A catch handler without a type token, or a filtered handler without a filter, is allowed. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** None yet. No clause cites this finding. It bears on what an entry of an exception table holds, which the form of `Handler` fixes before any instruction is looked at.

**Shared definitions.** [`Exceptions.HandlerKind`](definitions.md#Codicil.Exceptions.HandlerKind)

## F-064

**Kind.** ambiguous

**About.** §I.12.4.2.7, paragraph 5 (“Each region must begin and end on an instruction boundary.”); §III.1.7.3, sentences 2 and 3; §II.19.1, the paragraph after the TryBlock table (“the second label is the instruction just beyond the last one to be protected”)

“Instruction boundary” is not defined. Is the address just past the last instruction of the method (the end of the instruction block) a boundary on which a region may end? Both authors raised this and answered alike.

**Working choice.** Yes. A region ends on a boundary when its end is the address of an instruction or the end of the instruction block. A region begins only at the address of an instruction, since §III.1.7.3 requires its start to be a valid branch target.

**Other readings.**

- Only the address of an instruction is a boundary, as for a branch target, so no region may end at the end of the method. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`method-flow.endsOnBoundary`](judgments/method-flow.md#method-flow.endsOnBoundary)

**Shared definitions.** [`Exceptions.EndsOnBoundary`](definitions.md#Codicil.Exceptions.EndsOnBoundary)

## F-065

**Kind.** silent

**About.** §I.12.4.2.7, paragraph 1, sentences 1 and 3; §III.1.7.3, sentence 3 (“It is invalid for a protected block, filter clause, or handler to end without forming a complete last instruction.”)

The texts describe a protected region and a handler region by their first and last instructions, and speak of a region's “complete last instruction”, but no text says whether a region of length 0 is allowed. Both authors raised this and answered alike.

**Working choice.** A protected block and a handler region shall each contain at least one instruction; one of length 0 makes the method invalid. A filter, when present, is never empty, since filterstart strictly precedes handlerstart. This applies convention [C-2](../conventions.md).

**Other readings.**

- A region of length 0 is allowed; it contains no address. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`method-flow.nonEmpty`](judgments/method-flow.md#method-flow.nonEmpty)

**Shared definitions.** [`Exceptions.NonEmpty`](definitions.md#Codicil.Exceptions.NonEmpty)

## F-066

**Kind.** ambiguous

**About.** §I.12.4.2.7, paragraph 1 (the tryend and handlerend follow the last instruction) and paragraph 6, bullet 1 (“within a single region of the other entry”); §I.12.4.2.8.2, paragraph 2, sentence 3 (“An instruction is considered to be within a block even if the source of the instruction is at the very start of that block.”); §I.12.4.2.8.2.9, Example 1 (two protected blocks that start at the same instruction, and a handler that ends where the protected block around it ends)

The standard uses “within” and “encloses” without defining them. Is an address at the end of a region within it, and may a region within another share its start or its end? Author 2 raised this; author 1 answered alike in its text without a finding.

**Working choice.** An address is within a region from the region's start, inclusive, up to its end, exclusive. A region is within another when every address within the first is within the second, so the two may share their start, as the two protected blocks of Example 1 do, or their end, as the inner handler and the outer protected block of that example do.

**Other readings.**

- A region within another shall leave a margin at both ends, which makes the table of Example 1 not well formed. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`rethrow.notEmbedded`](rules/rethrow.md#rethrow.notEmbedded), [`rethrow.notInFilter`](rules/rethrow.md#rethrow.notInFilter), [`endfinally.innermost`](rules/endfinally.md#endfinally.innermost), [`leave.srcProtected`](rules/leave.md#leave.srcProtected), [`leave.srcCatch`](rules/leave.md#leave.srcCatch), [`method-flow.pairAllowed`](judgments/method-flow.md#method-flow.pairAllowed), [`method-flow.innerTryBlocksFirst`](judgments/method-flow.md#method-flow.innerTryBlocksFirst), [`method-flow.handlerEnds`](judgments/method-flow.md#method-flow.handlerEnds)

**Shared definitions.** [`Exceptions.Within`](definitions.md#Codicil.Exceptions.Within), [`Exceptions.NestsWithin`](definitions.md#Codicil.Exceptions.NestsWithin), [`Method.Flow.Completes`](definitions.md#Codicil.Method.Flow.Completes)

## F-067

**Kind.** ambiguous

**About.** §I.12.4.2.7, paragraph 3, sentence 4 (“If there is no filterstart then the filter is empty (hence it does not overlap with any region).”); §I.12.4.2.7, paragraph 6, bullet 1 (“all three regions of one entry shall be within a single region of the other entry”)

Two entries nest when “all three regions” of one are within a single region of the other. How does an entry without a filter take part in this test? Author 2 raised this; author 1 answered alike without a finding.

**Working choice.** An absent filter is the empty region and contributes no address: an entry without a filter nests when its protected block and its handler region are within a single region of the other entry.

**Other readings.**

- The test needs three actual regions in the inner entry, so that an entry without a filter can never nest within another. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`method-flow.pairAllowed`](judgments/method-flow.md#method-flow.pairAllowed)

**Shared definitions.** [`Exceptions.Entry.tryRegion`](definitions.md#Codicil.Exceptions.Entry.tryRegion), [`Exceptions.NestsWithin`](definitions.md#Codicil.Exceptions.NestsWithin)

## F-068

**Kind.** silent

**About.** §I.12.4.2.7, paragraphs 3 to 6; §I.12.4.2.5, the bullet list after “Some things to notice are”, bullet 1; §II.19, paragraph 2, sentence 1; §III.1.8.1, the last paragraph (“Validity conditions are specified on a per-CIL instruction basis (see §III.3), and on the overall file format in Partition II.”)

The conditions on an exception table in §I.12.4.2.7, §I.12.4.2.5, §II.19 and §III.3.34 say “must”, “shall”, “can” and “hence there can only be”. For some a text names the consequence: §III.1.7.3 says “It is invalid …”, §III.3.34 says “It is not valid to embed a try block within a filter block”, and its Correctness paragraph says that “Correct CIL guarantees the control transfer restrictions specified above”. For the conditions stated only in §I.12.4.2.7, §I.12.4.2.5 and §II.19, no text says whether a table that breaks them makes the method invalid or only unverifiable. Both authors raised this and answered alike.

**Working choice.** Invalid: they are conditions on the form of the method, and those of them for which a text names the consequence (§III.1.7.3, §III.3.34) are conditions of validity.

**Other readings.**

- Unverifiable: the method is correct CIL outside the verifiable subset. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`method-flow.beginsOnInstruction`](judgments/method-flow.md#method-flow.beginsOnInstruction), [`method-flow.nonEmpty`](judgments/method-flow.md#method-flow.nonEmpty), [`method-flow.filterPrecedesHandler`](judgments/method-flow.md#method-flow.filterPrecedesHandler), [`method-flow.filterEndsWithEndfilter`](judgments/method-flow.md#method-flow.filterEndsWithEndfilter), [`method-flow.singleEndfilter`](judgments/method-flow.md#method-flow.singleEndfilter), [`method-flow.regionsOfEntryDisjoint`](judgments/method-flow.md#method-flow.regionsOfEntryDisjoint), [`method-flow.pairAllowed`](judgments/method-flow.md#method-flow.pairAllowed), [`method-flow.innerTryBlocksFirst`](judgments/method-flow.md#method-flow.innerTryBlocksFirst), [`method-flow.handlerStartsDistinct`](judgments/method-flow.md#method-flow.handlerStartsDistinct)

**Shared definitions.** [`Exceptions.BeginsOnInstruction`](definitions.md#Codicil.Exceptions.BeginsOnInstruction), [`Exceptions.NonEmpty`](definitions.md#Codicil.Exceptions.NonEmpty), [`Exceptions.FilterPrecedesHandler`](definitions.md#Codicil.Exceptions.FilterPrecedesHandler), [`Exceptions.FilterEndsWithEndfilter`](definitions.md#Codicil.Exceptions.FilterEndsWithEndfilter), [`Exceptions.SingleEndfilter`](definitions.md#Codicil.Exceptions.SingleEndfilter), [`Exceptions.RegionsOfEntryDisjoint`](definitions.md#Codicil.Exceptions.RegionsOfEntryDisjoint), [`Exceptions.NestsWithin`](definitions.md#Codicil.Exceptions.NestsWithin), [`Exceptions.InnerTryBlocksFirst`](definitions.md#Codicil.Exceptions.InnerTryBlocksFirst), [`Exceptions.HandlerStartsDistinct`](definitions.md#Codicil.Exceptions.HandlerStartsDistinct), [`Exceptions.WellFormed`](definitions.md#Codicil.Exceptions.WellFormed)

## F-069

**Kind.** ambiguous

**About.** §I.12.4.2.5, the bullet list after “Some things to notice are”, bullet 1 (“If handlers are nested, the most deeply nested try blocks shall come before the try blocks that enclose them.”)

Which pairs of entries does the ordering condition bind, and is it a condition at all? It speaks of nested handlers, but of try blocks that enclose try blocks; and it stands in a list of “things to notice”. Both authors raised this and answered alike.

**Working choice.** It is a condition. It binds a pair of entries when the protected block of one lies within the protected block of the other and the two are not the same: that entry shall come first. An entry nested only within a handler of another is not bound.

**Other readings.**

- It binds every pair of entries that nest in the sense of §I.12.4.2.7: an entry nested within any region of another entry (for example within its handler) shall come before it. *Effect: it rejects something the working choice accepts.*
- It binds only the most deeply nested try blocks of all, and leaves the order of the intermediate ones free. *Effect: it accepts something the working choice rejects.*
- It is a remark on how the search of §I.12.4.2.5 works and puts no condition on the table. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`method-flow.innerTryBlocksFirst`](judgments/method-flow.md#method-flow.innerTryBlocksFirst)

**Shared definitions.** [`Exceptions.InnerTryBlocksFirst`](definitions.md#Codicil.Exceptions.InnerTryBlocksFirst)

## F-070

**Kind.** ambiguous

**About.** §II.19, paragraph 2, sentence 1 (“No two handlers (fault, filter, catch, or finally) can have the same starting address.”); §I.12.4.2.7, paragraph 6

§II.19 says: “No two handlers (fault, filter, catch, or finally) can have the same starting address.” §I.12.4.2.7 does not forbid it: an entry nested within the handler of another may have its handler start where the enclosing handler starts. Is the sentence of §II.19, in the chapter on assembler syntax, a condition on the exception table; and does “filter” in it, named among the handlers, mean a filtered handler, or a filter? Both authors raised this and answered alike, comparing the starts of handler regions only.

**Working choice.** It is a condition on the table: the handler regions of two distinct entries do not start at the same address. “filter” names the kind of handler (a filtered handler); the start of a filter is not a handler's starting address.

**Other readings.**

- The start of a filter also counts as a handler's starting address, so no filter may start where another filter or a handler starts. *Effect: it rejects something the working choice accepts.*
- The sentence binds only assembler source (ilasm), and puts no condition on the exception table. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`method-flow.handlerStartsDistinct`](judgments/method-flow.md#method-flow.handlerStartsDistinct)

**Shared definitions.** [`Exceptions.HandlerStartsDistinct`](definitions.md#Codicil.Exceptions.HandlerStartsDistinct)

## F-071

**Kind.** silent

**About.** §I.12.4.2.8.1, the paragraph “Entry to protected blocks can be accomplished by fall-through, at which time the evaluation stack shall be empty.”; §I.12.4.2.8.1, the paragraph “Exit from protected blocks, filters, or handlers cannot be accomplished via fall through.”; §III.3.35, Description (“it is not valid to “fall out” of a finally (or fault) block”); §III.3.34, Description (“Control cannot be transferred out of a filter block except through the use of a throw instruction or executing the final endfilter instruction.”) and Correctness

Of the restrictions on fall through in §I.12.4.2.8.1, only the one on entering a filter or handler says what breaking it makes the code (“it is not valid”). Partition III settles two more cases. §III.3.35 says that “it is not valid to “fall out” of a finally (or fault) block”. §III.3.34 says that control cannot be transferred out of a filter except by a throw or by the final endfilter, and its Correctness paragraph makes that a condition of correct CIL. Is code that enters a protected block by fall through with a non-empty stack, or leaves a protected block, a catch handler or a filtered handler by fall through, invalid or only unverifiable? Author 1 raised this; author 2 made both invalid without a finding.

**Working choice.** Invalid, like the restriction beside them, and like every rule of §I.12.4.2.8.2 (“valid with respect to exception-handling”).

**Other readings.**

- Unverifiable, in the cases the question names; falling out of a filter, or of a finally or fault handler, is invalid under both readings. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`method-flow.noFallOutOfBlock`](judgments/method-flow.md#method-flow.noFallOutOfBlock), [`method-flow.fallsIntoTryEmpty`](judgments/method-flow.md#method-flow.fallsIntoTryEmpty)

**Shared definitions.** [`Exceptions.FallThroughEntryStackEmpty`](definitions.md#Codicil.Exceptions.FallThroughEntryStackEmpty), [`Exceptions.NoFallThroughExit`](definitions.md#Codicil.Exceptions.NoFallThroughExit), [`Exceptions.FallThroughAllowed`](definitions.md#Codicil.Exceptions.FallThroughAllowed), [`Method.Flow.FallsIntoTryEmpty`](definitions.md#Codicil.Method.Flow.FallsIntoTryEmpty)

## F-072

**Kind.** silent

**About.** §I.12.4.2.8.1, the paragraph “Entry to protected blocks can be accomplished by fall-through, at which time the evaluation stack shall be empty.”; §I.12.4.2.8.2.7, target, rule 1

A protected block may be entered by fall through only with an empty evaluation stack. A branch to its first instruction is also allowed; no text says whether the stack must then be empty. Both authors raised this and answered alike.

**Working choice.** The rules for branches put no condition on the stack; the text states the condition for fall through only. (Convention C-2 does not apply: the use is defined, and the text is silent only about a further condition.)

**Other readings.**

- Entry to a protected block by a branch also requires an empty evaluation stack. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`br.protectedTarget`](rules/br.md#br.protectedTarget), [`brfalse.protectedTarget`](rules/brfalse.md#brfalse.protectedTarget), [`brtrue.protectedTarget`](rules/brtrue.md#brtrue.protectedTarget), [`beq.protectedTarget`](rules/beq.md#beq.protectedTarget), [`bge.protectedTarget`](rules/bge.md#bge.protectedTarget), [`bgeUn.protectedTarget`](rules/bge.un.md#bgeUn.protectedTarget), [`bgt.protectedTarget`](rules/bgt.md#bgt.protectedTarget), [`bgtUn.protectedTarget`](rules/bgt.un.md#bgtUn.protectedTarget), [`ble.protectedTarget`](rules/ble.md#ble.protectedTarget), [`bleUn.protectedTarget`](rules/ble.un.md#bleUn.protectedTarget), [`blt.protectedTarget`](rules/blt.md#blt.protectedTarget), [`bltUn.protectedTarget`](rules/blt.un.md#bltUn.protectedTarget), [`bneUn.protectedTarget`](rules/bne.un.md#bneUn.protectedTarget), [`switch.protectedTarget`](rules/switch.md#switch.protectedTarget)

**Shared definitions.** [`Exceptions.FallThroughEntryStackEmpty`](definitions.md#Codicil.Exceptions.FallThroughEntryStackEmpty), [`Exceptions.BranchTarget1`](definitions.md#Codicil.Exceptions.BranchTarget1)

## F-073

**Kind.** conflict

**About.** §I.12.4.2.8.2.7, target, rule 1 and the note after rule 2 (“Code can branch to the first instruction of a protected block, but not into the middle of one.”); §I.12.4.2.8.2.9, Examples 1 and 2; §III.3.15, Description (“Control transfers into and out of try, catch, filter, and finally blocks cannot be performed by this instruction.”); the same sentence is in §III.3.5 to §III.3.14, §III.3.17, §III.3.18 and §III.3.66

Partition I allows a branch from outside a protected block to its first instruction. The pages of Partition III for br, the conditional branches and switch say that “control transfers into … try … blocks cannot be performed by this instruction”, with no exception for the first instruction, and their Correctness paragraphs make this a condition of correct CIL. Both authors raised this and answered alike.

**Working choice.** Partition I: a branch may target the first instruction of a protected block from outside it. The rule of Partition I is the detailed one, the pages of Partition III refer to it (“see Partition I for details”), and its Examples 1 and 2 apply it.

**Other readings.**

- Partition III: no branch may enter a protected block, even at its first instruction (`BranchNoEntryIII`). *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`br.protectedTarget`](rules/br.md#br.protectedTarget), [`brfalse.protectedTarget`](rules/brfalse.md#brfalse.protectedTarget), [`brtrue.protectedTarget`](rules/brtrue.md#brtrue.protectedTarget), [`beq.protectedTarget`](rules/beq.md#beq.protectedTarget), [`bge.protectedTarget`](rules/bge.md#bge.protectedTarget), [`bgeUn.protectedTarget`](rules/bge.un.md#bgeUn.protectedTarget), [`bgt.protectedTarget`](rules/bgt.md#bgt.protectedTarget), [`bgtUn.protectedTarget`](rules/bgt.un.md#bgtUn.protectedTarget), [`ble.protectedTarget`](rules/ble.md#ble.protectedTarget), [`bleUn.protectedTarget`](rules/ble.un.md#bleUn.protectedTarget), [`blt.protectedTarget`](rules/blt.md#blt.protectedTarget), [`bltUn.protectedTarget`](rules/blt.un.md#bltUn.protectedTarget), [`bneUn.protectedTarget`](rules/bne.un.md#bneUn.protectedTarget), [`switch.protectedTarget`](rules/switch.md#switch.protectedTarget)

**Shared definitions.** [`Exceptions.BranchTarget1`](definitions.md#Codicil.Exceptions.BranchTarget1), [`Exceptions.BranchAllowed`](definitions.md#Codicil.Exceptions.BranchAllowed), [`Exceptions.BranchNoEntryIII`](definitions.md#Codicil.Exceptions.BranchNoEntryIII)

## F-074

**Kind.** ambiguous

**About.** §I.12.4.2.8.2.2, source, rule 1 (“Shall be enclosed in a catch handler”); §III.4.24, Description, sentence 1, and Correctness; §I.12.4.2.7, paragraph 2, bullet 3 (“There are four kinds of handler regions: catch handlers, filtered handlers, finally handlers, and fault handlers.”); §I.12.4.2.5, paragraph 2, the second item of the search (“Is a catch handler block and”)

Does “catch handler” in the rule for rethrow include a filtered handler? §I.12.4.2.7 counts catch handlers and filtered handlers as distinct kinds, and the rules for leave name both where they mean both; but §I.12.4.2.5 calls every handler that the search may choose a “catch handler block”. Both authors raised this and answered alike.

**Working choice.** No: only a catch handler (a typed handler) satisfies the rule; a rethrow within a filtered handler and no catch handler is invalid.

**Other readings.**

- A filtered handler is a catch handler for this rule. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`rethrow.inCatch`](rules/rethrow.md#rethrow.inCatch), [`rethrow.notEmbedded`](rules/rethrow.md#rethrow.notEmbedded), [`rethrow.notInFilter`](rules/rethrow.md#rethrow.notInFilter)

**Shared definitions.** [`Exceptions.RethrowSource`](definitions.md#Codicil.Exceptions.RethrowSource)

## F-075

**Kind.** silent

**About.** §I.12.4.2.8.2.6, source, rule 1 (“The innermost enclosing protected block, filter, or handler shall be a finally or fault handler”); §I.12.4.2.8.2.5, the second note (“the innermost exception-handling block enclosing an endfilter instruction shall be a filter”)

“Innermost enclosing” block is not defined. Author 1 raised this; author 2 took the same reading under its finding on shared ends. By author 1's argument, not proved, the readings differ only on tables that break the nesting rules of §I.12.4.2.7, and whether such a table is valid is finding F-068.

**Working choice.** A block that encloses the address and whose region lies within the region of every block that encloses the address (a least block under inclusion of regions). Where no such block exists, there is no innermost block and the rule fails.

**Other readings.**

- A block that encloses the address such that no other block that encloses it lies strictly within it (a minimal block). By author 1's argument, not proved, it differs from the working choice only for tables in which two enclosing blocks overlap without one lying within the other, which the conditions on the table reject. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`endfinally.innermost`](rules/endfinally.md#endfinally.innermost), [`method-flow.handlerEnds`](judgments/method-flow.md#method-flow.handlerEnds)

**Shared definitions.** [`Exceptions.InnermostEnclosing`](definitions.md#Codicil.Exceptions.InnermostEnclosing), [`Exceptions.EndfinallySource`](definitions.md#Codicil.Exceptions.EndfinallySource), [`Exceptions.HandlerEndsNormally`](definitions.md#Codicil.Exceptions.HandlerEndsNormally), [`Method.Flow.Completes`](definitions.md#Codicil.Method.Flow.Completes)

## F-076

**Kind.** silent

**About.** §I.12.4.2.8.2.8, source, rule 2 (“within an enclosing protected block”); §I.12.4.2.8.2.8, source, rule 3 (“within a protected block that encloses the catch handler or filtered handler”)

In leave source rule 2, an “enclosing protected block” is not said to enclose anything in particular: the protected block under consideration, or the source of the leave? Author 1 raised this; author 2 took the same side without a finding. By author 1's argument, not proved, the readings differ only on tables that break the nesting rules of §I.12.4.2.7, and whether such a table is valid is finding F-068.

**Working choice.** A protected block whose region contains the region of the protected block under consideration (the one that encloses the source), as rule 3 says outright for a catch handler (“a protected block that encloses the catch handler”).

**Other readings.**

- Any protected block that encloses the source of the leave. By author 1's argument, not proved, it differs from the working choice only for tables in which two protected blocks overlap without one lying within the other, which the conditions on the table reject. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`leave.srcProtected`](rules/leave.md#leave.srcProtected)

**Shared definitions.** [`Exceptions.EnclosingProtected`](definitions.md#Codicil.Exceptions.EnclosingProtected), [`Exceptions.LeaveOutward`](definitions.md#Codicil.Exceptions.LeaveOutward)

## F-077

**Kind.** ambiguous

**About.** §I.12.4.2.8.2.8, source, rule 3 (“within the associated protected block”) and target, rule 2 (“within the associated catch handler or filtered handler”); §I.12.4.2.7, paragraph 6, bullet 3 (“They mutually protect: the protected blocks are the same”); §III.3.46, Description, the sentence “To ease code generation for exception handlers it is valid from within a catch block to use a leave instruction to transfer control to any instruction within the associated try block.”

When entries mutually protect, they have the same protected block and several handlers. Is each of those handlers “the associated catch handler or filtered handler” of the shared protected block, or only the handler of the same entry? Both authors raised this and answered alike; the earlier worked rule for leave read it the same way.

**Working choice.** Each of them: a handler is associated with every protected block whose region is the protected region of the handler's entry. A protected block is identified by its region.

**Other readings.**

- Only the handler of the same entry. Since the target rules are applied for every enclosing protected block, and the shared block appears once per entry, a leave from one of the handlers into the middle of the shared protected block then fails for the other entries. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`leave.tgtProtected`](rules/leave.md#leave.tgtProtected)

**Shared definitions.** [`Exceptions.Block.associatedProtected`](definitions.md#Codicil.Exceptions.Block.associatedProtected), [`Exceptions.LeaveTarget2`](definitions.md#Codicil.Exceptions.LeaveTarget2)

## F-078

**Kind.** ambiguous

**About.** §III.3.46, Description, the sentence “To ease code generation for exception handlers it is valid from within a catch block to use a leave instruction to transfer control to any instruction within the associated try block.”; §I.12.4.2.8.2.8, source, rule 3; §I.12.4.2.8.2.9, Example 3

§III.3.46 says that it is valid to leave from a catch block to any instruction within the associated try block. Does that permission override the rules for the other blocks that enclose the source or the target? Author 2 raised this; author 1 took the same side without a finding.

**Working choice.** No. Every rule holds for every block that encloses the source or the target, as Example 3 applies them: the leave at EX4 is invalid although its target is within the protected block associated with the outer catch handler.

**Other readings.**

- The permission has priority: a leave from a catch handler to any instruction of its associated protected block is valid, which admits the leave at EX4 of Example 3 and a leave into the middle of a nested protected block. Read to the letter, it also admits a leave to a handler nested in that protected block, and a leave out of a finally handler that is nested in the catch handler, although the sentence before the permission in §III.3.46 says “It is not valid to use a leave instruction to exit a finally block.” *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`leave.srcSealed`](rules/leave.md#leave.srcSealed), [`leave.srcProtected`](rules/leave.md#leave.srcProtected), [`leave.srcCatch`](rules/leave.md#leave.srcCatch), [`leave.tgtHandler`](rules/leave.md#leave.tgtHandler), [`leave.tgtProtected`](rules/leave.md#leave.tgtProtected)

**Shared definitions.** [`Exceptions.LeaveSource3`](definitions.md#Codicil.Exceptions.LeaveSource3), [`Exceptions.LeaveAllowed`](definitions.md#Codicil.Exceptions.LeaveAllowed)

## F-079

**Kind.** conflict

**About.** §II.19.5, the sentence after the grammar (“The last possible CIL instruction that can be executed in a finally handler shall be endfinally.”); §II.19.6, the sentence after the grammar (“The last possible CIL instruction that can be executed in a fault handler shall be endfault.”); §I.12.4.2.8.2.6, the second note (“a finally or fault handler might not require an endfinally/endfault at all if all control-flow paths terminate through other means. This can happen if, for example, the finally or fault handler throws.”); §III.3.35, Description (“Control cannot be transferred out of a finally (or fault) block except through the use of a throw instruction or executing the endfinally (or endfault) instruction.”)

§II.19.5 and §II.19.6 say the last instruction that can be executed in a finally (fault) handler shall be endfinally (endfault). Partition I and §III.3.35 allow a finally or fault handler to be left by throw. Both authors raised this and answered alike; author 2 also stated the requirement as a predicate.

**Working choice.** The requirement binds each normal completion of a finally or fault handler: where the handler returns control to the exception mechanism, the instruction is endfinally or endfault (`HandlerEndsNormally`). A path that ends by throw needs no endfinally, and a handler may contain none.

**Other readings.**

- §II.19.5 read as a rule on every path: every path through a finally or fault handler shall end in endfinally, so a throw that leaves the handler is invalid. *Effect: it rejects something the working choice accepts.*
- §II.19.5 read lexically: the last instruction of a finally or fault handler shall be endfinally, even where no path reaches it. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`throw.anywhere`](rules/throw.md#throw.anywhere), [`method-flow.handlerEnds`](judgments/method-flow.md#method-flow.handlerEnds)

**Shared definitions.** [`Exceptions.ThrowSource`](definitions.md#Codicil.Exceptions.ThrowSource), [`Exceptions.HandlerEndsNormally`](definitions.md#Codicil.Exceptions.HandlerEndsNormally), [`Method.Flow.Completes`](definitions.md#Codicil.Method.Flow.Completes)

## F-080

**Kind.** ambiguous

**About.** §III.4.24, Correctness (“If a rethrow occurs elsewhere, an exception will be thrown, but precisely which exception, is undefined”); §III.3.37, Description (“The jmp instruction cannot be used to transferred control out of a try, filter, catch, fault or finally block; or out of a synchronized region. If this is done, results are undefined.”), Correctness and Verifiability; §III.1.8, the paragraph beginning “The verifiability section of each operation description” (“The operation of CIL sequences that do not meet the CIL correctness requirements is unspecified.”)

Both authors made a rethrow outside a catch handler, and a jmp out of a protected block, filter or handler, invalid, and neither recorded a finding. But the texts say what happens then: for rethrow “an exception will be thrown, but precisely which exception, is undefined”; for jmp “results are undefined”. Do these sentences make the code invalid, or do they describe correct code whose effect is left open?

**Working choice.** Invalid. Each sentence stands beside a Correctness paragraph that asks correct CIL to obey the restriction, and the operation of a sequence that does not meet the correctness requirements is unspecified (§III.1.8); “undefined” says no more than that.

**Other readings.**

- A rethrow outside a catch handler is correct CIL that throws some exception: the rule for rethrow rejects nothing. *Effect: it accepts something the working choice rejects.*
- A jmp out of a protected block, filter or handler is correct CIL with an unspecified result. Since jmp “is never verifiable” (§III.3.37, Verifiability), this changes only the verdict, from invalid to unverifiable. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`rethrow.inCatch`](rules/rethrow.md#rethrow.inCatch), [`rethrow.notEmbedded`](rules/rethrow.md#rethrow.notEmbedded), [`rethrow.notInFilter`](rules/rethrow.md#rethrow.notInFilter)

**Shared definitions.** [`Exceptions.RethrowSource`](definitions.md#Codicil.Exceptions.RethrowSource), [`Exceptions.JmpSource`](definitions.md#Codicil.Exceptions.JmpSource)

## F-028

**Kind.** silent

**About.** §III.1.8.1.3, paragraph 2, rule 3; §I.8.9.9, paragraph 1 ("The graph of the inherits-relation shall form a singly rooted tree with System.Object at the base"); §I.8.9.11, paragraph 1 ("Object types form a single inheritance tree; interface types do not")

Rule 3 of the merge reads "Otherwise, if S and T are both object types, then let V be the closest common supertype of S and T then U=V." The standard does not define "closest common supertype": neither the order in which one type is closer than another, nor what happens where no single closest one exists.

**Working choice.** The first type on the chain of base classes of S that is also on the chain of T: the nearest common base class (`Closest`, used by `Merge`). Object types form a singly rooted tree, so among them it exists and is unique, and rule 3, which presupposes one closest supertype, always has one. An interface is never the result. The law that a successful merge gives a least upper bound then fails (finding F-034).

**Other readings.**

- Author 1's: a type to which both S and T are verifier-assignable-to and which is verifier-assignable-to every other such type (`LeastClosest`, used by `MergeLeast`); where there is none, the merge fails. The law of a least upper bound then holds by this definition (`mergeLeast_isLUB`). It rejects merges the working choice accepts (two classes extending B that both implement an interface I that B does not), and it can give an interface where the working choice gives a class, so that a later use of the merged value as that interface is accepted. *Effect: it rejects something the working choice accepts.*
- Any minimal common supertype, where there are several: the merge is then not a function. Neither author takes it. It can give an interface or a class, and so accepts some later uses and rejects others. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`method-flow.merge`](judgments/method-flow.md#method-flow.merge)

**Shared definitions.** [`Types.Closest`](definitions.md#Codicil.Types.Closest), [`Types.Merge`](definitions.md#Codicil.Types.Merge), [`Types.StackMerge`](definitions.md#Codicil.Types.StackMerge), [`Types.mergeLeast_isLUB`](definitions.md#Codicil.Types.mergeLeast_isLUB), [`Types.Siblings.typeCounterexample`](definitions.md#Codicil.Types.Siblings.typeCounterexample), [`Types.Siblings.mergedLeast`](definitions.md#Codicil.Types.Siblings.mergedLeast), [`Types.Vectors.array_not_least`](definitions.md#Codicil.Types.Vectors.array_not_least), [`Method.merge_keeps_iff`](definitions.md#Codicil.Method.merge_keeps_iff), [`Method.merge_upper`](definitions.md#Codicil.Method.merge_upper), [`Method.managed_base_breaks_upper`](definitions.md#Codicil.Method.managed_base_breaks_upper), [`Method.verifier_line`](definitions.md#Codicil.Method.verifier_line), [`Method.StoreAll`](definitions.md#Codicil.Method.StoreAll), [`Method.storeAll_upper`](definitions.md#Codicil.Method.storeAll_upper), [`Method.Orders.order_decides_success`](definitions.md#Codicil.Method.Orders.order_decides_success), [`Method.Orders.order_decides_result`](definitions.md#Codicil.Method.Orders.order_decides_result), [`Method.mergeLeast_orders_agree`](definitions.md#Codicil.Method.mergeLeast_orders_agree), [`Method.classes_orders_agree`](definitions.md#Codicil.Method.classes_orders_agree), [`Method.DeclaredClass.needed`](definitions.md#Codicil.Method.DeclaredClass.needed)

## F-029

**Kind.** ambiguous

**About.** §III.1.8.1.3, paragraph 2, rule 3 ("if S and T are both object types"); §I.8.9, the note after the list of explicit type definers ("Array types, explicitly defined object types, and boxed types are object types"); §I.8.2.4, paragraph 1, sentence 4 ("A boxed type is an object type and a boxed value is an object"); §III.1.8.1.1, the paragraph "In the verification semantics" ("This notion of boxed type is extended to generic parameters"); §II.9.11, the paragraph after the first note ("if none is specified, the CLI defaults to inheriting from System.Object")

Is the boxed form of a generic parameter an object type for rule 3 of the merge? The sentence that calls boxed types object types is a note, and §I.8.2.4 says it of the boxed form of a value type. Of the supertypes of a boxed generic parameter the relations name only its declared constraints (rule 8 of verifier-assignable-to); whether the default of §II.9.11, System.Object, is one of them is finding F-041.

**Working choice.** No (`ObjectType`): only the boxed forms of value types are object types. The merge of a boxed generic parameter with a type it is not already related to fails. The text gives no ground to choose between the readings. Under the working choice of finding F-028 the other reading gives the same merges. Together with either other reading of F-028 it accepts more, and this choice would then fall under convention C-3: the reading that accepts less. The convention is not applied while the two readings accept the same.

**Other readings.**

- Author 1's: every boxed type is an object type, the boxed form of a generic parameter included (`ObjectTypeWithBoxedParams`). Under author 1's reading of finding F-028, a boxed X constrained to an interface I merges with a class D that implements I, to I. Under the working choice of F-028 a boxed generic parameter has no base class, so the merge fails either way. The reading accepts more only together with author 1's reading of F-028 or with the reading that takes any minimal common supertype, so its own effect is recorded as not established. *Effect: it has no established effect on a verdict.*

**Ruling.** None yet.

**Clauses.** None yet. No clause cites this finding. It is about the merge of stack states, and the effect of its other reading is not established.

**Shared definitions.** [`Types.ObjectType`](definitions.md#Codicil.Types.ObjectType), [`Types.Merge`](definitions.md#Codicil.Types.Merge)

## F-030

**Kind.** ambiguous

**About.** §I.8.7.1, rules 5 and 6; §I.8.9.1, the paragraph after CLS Rule 16 ("a vector is distinct from a single-dimensional array of the same element type that has a non-zero lower bound")

Rule 6 of compatible-with reads "T is an array with rank r and element type V, and U is an array with the same rank r and element type W, and V is array-element-compatible-with W." Does it relate vectors, which rule 5 already covers, to general arrays of rank 1?

**Working choice.** No (`Rule6Shapes` under `Reading.working`): rule 6 relates general arrays of the same rank. In a program that declares no general array as a base type or an interface, a vector is then compatible-with no general array (`vector_not_compatible_general`). Under the other reading rule 5 would say nothing that rule 6 does not, and the standard treats a vector and a general array of rank 1 as different types.

**Other readings.**

- Author 2's (`Reading.vectorsInRule6`): rule 6 relates any two arrays of the same rank. int32[] and a general array of rank 1 of int32 are each compatible-with the other, and through rule 7 such a general array is compatible-with IList<int32>. So the store of an int32[] to a slot whose type is the general array of rank 1 of int32 is accepted, where the working choice rejects it. *Effect: it accepts something the working choice rejects.*

**Ruling.** [R-001](../../RULINGS.md#r-001).

**Clauses.** [`stloc.verifiable`](rules/stloc.md#stloc.verifiable), [`starg.correct`](rules/starg.md#starg.correct), [`starg.verifiable`](rules/starg.md#starg.verifiable), [`box.assignable`](rules/box.md#box.assignable), [`initobj.assignable`](rules/initobj.md#initobj.assignable), [`stfld.correct`](rules/stfld.md#stfld.correct), [`stfld.verifiable`](rules/stfld.md#stfld.verifiable), [`ldobj.assignable`](rules/ldobj.md#ldobj.assignable), [`stind.correct`](rules/stind.md#stind.correct), [`newobj.signature`](rules/newobj.md#newobj.signature), [`newobj.correct`](rules/newobj.md#newobj.correct), [`newobj.verifiable`](rules/newobj.md#newobj.verifiable), [`newobj.virtualTarget`](rules/newobj.md#newobj.virtualTarget), [`newobj.directTarget`](rules/newobj.md#newobj.directTarget), [`stelem.compatible`](rules/stelem.md#stelem.compatible), [`ret.verifiable`](rules/ret.md#ret.verifiable), [`call.calls.tailResult`](rules/call.md#call.calls.tailResult), [`call.calls.thisCorrect`](rules/call.md#call.calls.thisCorrect), [`call.calls.thisVerifiable`](rules/call.md#call.calls.thisVerifiable), [`call.calls.correct`](rules/call.md#call.calls.correct), [`call.calls.verifiable`](rules/call.md#call.calls.verifiable), [`callvirt.calls.tailResult`](rules/callvirt.md#callvirt.calls.tailResult), [`callvirt.subclass`](rules/callvirt.md#callvirt.subclass), [`callvirt.calls.thisCorrect`](rules/callvirt.md#callvirt.calls.thisCorrect), [`callvirt.calls.thisVerifiable`](rules/callvirt.md#callvirt.calls.thisVerifiable), [`callvirt.calls.correct`](rules/callvirt.md#callvirt.calls.correct), [`callvirt.calls.verifiable`](rules/callvirt.md#callvirt.calls.verifiable), [`method-flow.merge`](judgments/method-flow.md#method-flow.merge)

**Shared definitions.** [`Types.Reading`](definitions.md#Codicil.Types.Reading), [`Types.Compatible`](definitions.md#Codicil.Types.Compatible), [`Types.vector_not_compatible_general`](definitions.md#Codicil.Types.vector_not_compatible_general), [`Types.Decide.verifierApart`](definitions.md#Codicil.Types.Decide.verifierApart), [`Types.Decide.Apart.Rows`](definitions.md#Codicil.Types.Decide.Apart.Rows)

## F-031

**Kind.** conflict

**About.** §III.1.8.1.1, "To accommodate generics", the bullets on generic parameters and boxed generic parameters; §I.8.7.3, paragraph 2 ("A location type T is assignable-to a location type U if one of the following holds"); §III.1.8.1.2.3, rules 3, 8 and 9, and the note after them; §I.8.7, Informative text, "transient types"; §III.3.45, Verifiability ("produces a value of the null type (§III.1.8.1.2) that is assignable-to (§I.8.7.3)any other reference type"); §II.9.11, paragraph 1 ("assignable-to (§I.8.7.3) (when boxed) each of the declared constraints"); Augments, Static Interface Methods, “II.9.11, Constraints on Generic Parameters”, amending §II.9.11

§III.1.8.1.1 says "boxed generic parameters: a boxed generic parameter is assignable-to (§I.8.7.3)the constraint types declared on the generic parameter." Rule 8 of verifier-assignable-to says the same of verifier-assignable-to. Is it a rule of assignable-to? Two more passages use assignable-to of a type that occurs only on the stack: §III.3.45 says that the null type is assignable-to any other reference type, which rule 9 of verifier-assignable-to says of verifier-assignable-to, and §II.9.11 asks that a generic argument be assignable-to, when boxed, each declared constraint. The sentence of §II.9.11 is about the generic arguments an instantiation supplies, and is not confined to a boxed generic parameter; the augments document amends its paragraph and keeps the word.

**Working choice.** No: a boxed generic parameter is verifier-assignable-to each of its constraints that is its own verification type, by rule 8, and assignable-to only itself (`boxed_param_not_assignable`, proved for a constraint that is its own verification type). §I.8.7.3 defines assignable-to on location types, and a boxed type occurs only on the stack. If assignable-to already held, rule 8 would add nothing to rule 3 of verifier-assignable-to; the same is true of rule 9 and the sentence of §III.3.45 on the null type. Those two sentences are read as saying in prose what rules 8 and 9 state, and the words of §II.9.11 as meaning verifier-assignable-to, since a boxed type occurs only on the stack. The bullet before it, "a generic parameter is only assignable-to (§I.8.7.3) itself", restates a consequence of §I.8.7.3 and adds no rule. Against this reading, three normative sentences name assignable-to and its section. One qualification: rule 8 relates boxed X to the constraint as it is declared, and verifier-assignable-to compares verification types. So a constraint that is not its own verification type does not by itself make boxed X verifier-assignable-to it under this choice. The other reading below gives a case in which boxed X is not: a parameter whose only constraint is unsigned int32.

**Other readings.**

- Author 2's: the sentence adds a rule to assignable-to (`BoxedConstraintRule`), for a boxed generic parameter only; the rule does not add the null type to assignable-to. Where every constraint of X is its own verification type, as a class is, the reading adds no store. That is argued here, and not proved in the library. Each pair the rule adds starts at boxed X, and verifier-assignable-to already takes boxed X to its constraints, by rule 8. The rule for method signatures does compare parameters and return types by assignable-to. But a signature with a boxed generic parameter in it is none that a program can write, since the boxed forms of generic parameters "cannot be explicitly specified using metadata signatures" (§III.1.8.1.1), and none that ldftn pushes. Where a constraint is not its own verification type, as with unsigned int32 or an enumeration, the reading accepts more. Take X constrained to unsigned int32, and a store of boxed X to a slot of type unsigned int32. The verification type of the slot is int32. Under this reading boxed X is assignable-to unsigned int32, and unsigned int32 is assignable-to int32 by rule 3 of §I.8.7.3; so boxed X is assignable-to int32, and the store is accepted. Under the working choice rule 8 takes boxed X to unsigned int32 only, which is the verification type of no slot, and no other rule takes boxed X to another type; the store is rejected. Whether a program may declare such a constraint is not settled. §II.9.11 says that a generic parameter "can be constrained by one or more types", and a note there says: "There are no other restrictions on generic parameter constraints." But what follows the note speaks only of inheriting from a base class and of implementing interfaces. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`stloc.verifiable`](rules/stloc.md#stloc.verifiable), [`starg.correct`](rules/starg.md#starg.correct), [`starg.verifiable`](rules/starg.md#starg.verifiable), [`box.assignable`](rules/box.md#box.assignable), [`stfld.correct`](rules/stfld.md#stfld.correct), [`stfld.verifiable`](rules/stfld.md#stfld.verifiable), [`stind.correct`](rules/stind.md#stind.correct), [`newobj.correct`](rules/newobj.md#newobj.correct), [`newobj.verifiable`](rules/newobj.md#newobj.verifiable), [`ret.verifiable`](rules/ret.md#ret.verifiable), [`call.calls.thisCorrect`](rules/call.md#call.calls.thisCorrect), [`call.calls.thisVerifiable`](rules/call.md#call.calls.thisVerifiable), [`call.calls.correct`](rules/call.md#call.calls.correct), [`call.calls.verifiable`](rules/call.md#call.calls.verifiable), [`callvirt.calls.thisCorrect`](rules/callvirt.md#callvirt.calls.thisCorrect), [`callvirt.calls.thisVerifiable`](rules/callvirt.md#callvirt.calls.thisVerifiable), [`callvirt.calls.correct`](rules/callvirt.md#callvirt.calls.correct), [`callvirt.calls.verifiable`](rules/callvirt.md#callvirt.calls.verifiable), [`method-flow.merge`](judgments/method-flow.md#method-flow.merge)

**Shared definitions.** [`Types.Assignable`](definitions.md#Codicil.Types.Assignable), [`Types.BoxedConstraintRule`](definitions.md#Codicil.Types.BoxedConstraintRule), [`Types.boxed_param_unmanaged_constraint`](definitions.md#Codicil.Types.boxed_param_unmanaged_constraint), [`Types.boxed_param_not_assignable`](definitions.md#Codicil.Types.boxed_param_not_assignable)

## F-032

**Kind.** ambiguous

**About.** §I.8.7, Definitions, "The verification type", rule 2 ("If T is a managed pointer type S&"); §I.8.7.2, rules 1 and 2 ("managed pointer types"); §III.1.8.1.2.2, paragraph 1 ("Unlike ordinary managed pointer types"); §III.1.8.1.2.3, rules 4 and 5, and the note after them

Do the rules of §I.8.7 for managed pointer types, rule 2 of the verification type and the rules of §I.8.7.2, apply to a controlled-mutability managed pointer? §III.1.8.1.2.2 sets these pointers apart from "ordinary managed pointer types", and the note after §III.1.8.1.2.3 counts them among the types that occur only on the stack.

**Working choice.** No (`Reading.working`): a controlled-mutability pointer is its own verification type, and for §I.8.7.2 it is not a managed pointer type, so compatible-with on location types is reflexive on every type (`location_refl`). Only rules 4 and 5 of verifier-assignable-to, which name these pointers, relate them to others.

**Other readings.**

- Author 2's (`Reading.controlledAsOrdinary`): the element of a controlled-mutability pointer is reduced as rule 2 says, and the pointer counts as a managed pointer type for §I.8.7.2. A controlled pointer to unsigned int32 is then assignable-to one to int32, and no rule relates a controlled pointer to itself as a location type (`location_not_refl_controlledAsOrdinary`): author 2's rule for two managed pointers is written for ordinary ones only. On these examples verifier-assignable-to gives the same answers, by its rules 4 and 5; that it does everywhere is not proved, since the rule for method signatures compares parameters by assignable-to. For the loads and stores it changes nothing. A judgment that it changes either relates two controlled-mutability pointers or compares method signatures that have one in them, and no argument or local variable has a type of either kind. That is argued, and not proved in the library. It changes no verdict of the rules written so far for arithmetic, comparison and conversion instructions; that too is argued. It does change the type that an instruction pushes, where that is a controlled-mutability managed pointer to an element type that is not its own verification type. Take an enumeration over int32: the pointer pushed is to the enumeration under the working choice, and to int32 here. An instruction that reaches a field through the pointer tells the two apart. One that reaches the instance field of the enumeration is accepted under the working choice and rejected here. One that reaches a field that the type int32 itself declares is rejected under the working choice and accepted here. So the reading rejects some code that the working choice accepts, and accepts some that it rejects. The second case supposes a field of int32 that the code may reach. The sources name none, and §III.1.8.1.2.2 says that the classes representing primitive types "do not expose mutators". The field of the examples is an instance field of the type int32 itself, which no valid declaration has: "A struct shall have an acyclic finite flattening graph" (§II.13). So the second case shows what the rules do with such a field, and not that a valid program has one. The effect recorded rests on the first case. The types pushed, and both cases for each kind of pointer, are checked on examples. That no other rule written so far tells the two pointers apart is argued: what a pointer points to is otherwise compared only in ways that treat a type and its verification type alike. *Effect: it rejects something the working choice accepts.*
- The rules of §I.8.7 apply to both kinds of managed pointer, each kind kept apart: the element is reduced as rule 2 says, and two controlled-mutability pointers are compatible-with each other as location types when their verification types are identical. A controlled pointer is then compatible-with itself, and never with an ordinary pointer. Neither author took this reading, and the library does not define it. For the loads and stores it changes nothing, for the reason given under the first reading; that too is argued. The same holds of the rules written so far for arithmetic, comparison and conversion instructions. It reduces the element as the first reading does, and so changes the type that an instruction pushes in the same way. For an element type that is not its own verification type, such as an enumeration over int32, an instruction that reaches the instance field of the enumeration through the pointer is accepted under the working choice and rejected here, and one that reaches a field that the type int32 itself declares is rejected under the working choice and accepted here. So this reading too rejects some code that the working choice accepts, and accepts some that it rejects, with the same reserve on the second case as under the first reading. That it pushes the same pointer as the first reading is argued, since the library does not define it. What each pointer reaches is checked on examples. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`call.calls.result`](rules/call.md#call.calls.result), [`callvirt.calls.result`](rules/callvirt.md#callvirt.calls.result)

**Shared definitions.** [`Types.Reading`](definitions.md#Codicil.Types.Reading), [`Types.Verification`](definitions.md#Codicil.Types.Verification), [`Types.Location`](definitions.md#Codicil.Types.Location), [`Types.location_refl`](definitions.md#Codicil.Types.location_refl), [`Types.location_not_refl_controlledAsOrdinary`](definitions.md#Codicil.Types.location_not_refl_controlledAsOrdinary), [`Types.boxed_param_not_assignable`](definitions.md#Codicil.Types.boxed_param_not_assignable), [`Types.controlled_assignable_differs`](definitions.md#Codicil.Types.controlled_assignable_differs), [`Types.controlled_not_verifier_byref`](definitions.md#Codicil.Types.controlled_not_verifier_byref), [`Types.Decide.verifierApart`](definitions.md#Codicil.Types.Decide.verifierApart), [`Types.Decide.Apart.region_all`](definitions.md#Codicil.Types.Decide.Apart.region_all), [`Calls.Pushed`](definitions.md#Codicil.Calls.Pushed), [`Method.merge_upper`](definitions.md#Codicil.Method.merge_upper), [`Method.managed_base_breaks_upper`](definitions.md#Codicil.Method.managed_base_breaks_upper), [`Method.verifier_line`](definitions.md#Codicil.Method.verifier_line), [`Method.storeAll_upper`](definitions.md#Codicil.Method.storeAll_upper), [`Method.classes_orders_agree`](definitions.md#Codicil.Method.classes_orders_agree)

## F-033

**Kind.** ambiguous

**About.** §III.1.8.1.2.3, rules 6 and 7; §I.8.2.4, paragraph 1, sentence 1 ("For every value type, the CTS defines a corresponding reference type called the boxed type."); §III.4.1, Description ("If typeTok is a reference type, the box instruction does returns val unchanged as obj."); §III.4.1, Verifiability, sentences 2-3, and the last sentence ("The type operand typeTok shall not be a byref-like type."); §III.1.8.1.1, the paragraph "In the verification semantics"; §I.8.2.4, the list of boxable types, item 1 ("A value type (including instantiations of generic value types) excluding typed references"); §I.8.6.1.3, paragraph 4 ("It shall not be boxed"); Augments, Ref Fields, “I.8.6.1.3”, amending §I.8.6.1.3; §I.8.6.1.1, paragraph 1, to which the augments document adds the paragraphs on the typed reference; Augments, Ref Fields, “I.8.6.1.1”, amending §I.8.6.1.1; Augments, Ref Fields, “I.8.2.1.1 Managed pointers and related types”, amending §I.8.2.1.1

Rules 6 and 7 of verifier-assignable-to speak of "boxed V". What is the boxed form of a type that is neither a value type nor a generic parameter, such as a class C, and what is it verifier-assignable-to? §III.2.1 speaks of "a boxed thisType" where thisType may be a reference type. And has a typed reference, which is a value type, a boxed form? §I.8.2.4 defines a boxed type "For every value type", but excludes typed references from the boxable types, and §I.8.6.1.3 says of the typed reference type that "It shall not be boxed", words the augments document keeps where it moves the sentence.

**Working choice.** The boxed form is defined for value types other than a typed reference, and for generic parameters, only (`HasBoxedForm`, `BoxableValue`), and the relations say nothing of any other: rules 6 and 7 apply only when the boxed content is a value type that can be boxed, and boxed C has no base class and no interfaces. A typed reference has no boxed form (`typedref_no_boxed_form`). The text: §I.8.2.4 defines the boxed type "For every value type"; §III.1.8.1.1 extends the notion to generic parameters and to nothing else; and of box, §III.4.1 says "When typeTok represents a non-nullable value type or a generic parameter, the resulting type is “boxed” typeTok; when typeTok is Nullable<T>, the resulting type is “boxed” T." and, of a reference type, "the resulting type is typeTok."

**Other readings.**

- Author 1's: rule 6 takes the base class of whatever V is, so boxed C, for a class C extending B, is verifier-assignable-to B. This differs from the ruled reading only for a value whose type is the boxed form of a class, or of another type that has none by the ruling. No instruction produces such a value, so no valid program supplies one. On such a value the reading adds relations and removes none. That is argued, and not proved in the library. Whether a rule forms "a boxed thisType" for a reference type is the question of finding F-013. *Effect: it accepts something the working choice rejects.*
- Author 2's: every boxed type other than a boxed enumeration or generic parameter has System.ValueType as its base, so rule 6 gives System.ValueType for boxed C, whatever class C extends. What is said of the first reading holds of this one: it differs from the ruled reading only for such a value, no valid program supplies one, and it adds relations and removes none (argued). The question of finding F-013 is apart here too. *Effect: it accepts something the working choice rejects.*
- A typed reference has a boxed form like any other value type, with the base System.ValueType, as "For every value type" in §I.8.2.4 says when read alone. The definitions were written so before the ruling. Where a rule asks whether a type has a boxed form, a typed reference then meets the condition, and under the ruled reading it does not. The sources have a sentence of their own on byref-like types and box, which this reading leaves as it is: the augments document says that typed references "are byref-like types" (§I.8.2.1.1), and §III.4.1 says that "The type operand typeTok shall not be a byref-like type." That is argued, and not proved in the library. *Effect: it accepts something the working choice rejects.*

**Ruling.** [R-002](../../RULINGS.md#r-002).

**Clauses.** [`box.boxable`](rules/box.md#box.boxable), [`isinst.target`](rules/isinst.md#isinst.target), [`callvirt.boxed`](rules/callvirt.md#callvirt.boxed), [`callvirt.subclass`](rules/callvirt.md#callvirt.subclass), [`method-flow.catchTypeSuits`](judgments/method-flow.md#method-flow.catchTypeSuits), [`method-flow.throughExceptions`](judgments/method-flow.md#method-flow.throughExceptions)

**Shared definitions.** [`Objects.Parameter`](definitions.md#Codicil.Objects.Parameter), [`Types.BoxableValue`](definitions.md#Codicil.Types.BoxableValue), [`Types.ValueType`](definitions.md#Codicil.Types.ValueType), [`Types.DirectBase`](definitions.md#Codicil.Types.DirectBase), [`Types.Verifier`](definitions.md#Codicil.Types.Verifier), [`Types.ObjectType`](definitions.md#Codicil.Types.ObjectType), [`Types.typedref_no_boxed_form`](definitions.md#Codicil.Types.typedref_no_boxed_form), [`Callvirt.Compared`](definitions.md#Codicil.Callvirt.Compared), [`Method.Flow.CatchTypesSuit`](definitions.md#Codicil.Method.Flow.CatchTypesSuit), [`Method.Flow.CaughtAs`](definitions.md#Codicil.Method.Flow.CaughtAs)

## F-034

**Kind.** a law that does not hold

**About.** §III.1.8.1.3, paragraph 2, rule 3; §III.1.8.1.2.3, rules 1-9

Is a successful merge a least upper bound, under verifier-assignable-to, of the two types, and slot by slot of the two stack states? Under the working choice of finding F-028 it is not. Classes Left and Right extend System.Object and both implement an interface Shared; they merge to System.Object, and Shared is an upper bound that System.Object is not verifier-assignable-to (`Siblings.typeCounterexample`, and `Siblings.stackCounterexample` for stacks of one slot). The passage responsible is rule 3 of §III.1.8.1.3, read as finding F-028's working choice reads it.

**Working choice.** The merge is defined as the working choice of finding F-028 reads the text, and the law is recorded as failing. Where rule 1 or rule 2 applies the result is a least upper bound (`comparable_least`).

**Other readings.**

- Under author 1's reading of finding F-028 the law holds, for types and for stacks (`mergeLeast_isLUB`, `stackMergeLeast_isLUB`): Left and Right merge to Shared (`Siblings.mergedLeast`). The effect is that of finding F-028's first other reading. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`method-flow.merge`](judgments/method-flow.md#method-flow.merge)

**Shared definitions.** [`Types.Siblings.typeCounterexample`](definitions.md#Codicil.Types.Siblings.typeCounterexample), [`Method.Orders.order_decides_result`](definitions.md#Codicil.Method.Orders.order_decides_result)

## F-035

**Kind.** a law that does not hold

**About.** §III.1.8.1.3, paragraph 2, rules 3 and 4; §III.1.8.1.2.3, rules 1-9

Do two types that have a least upper bound under verifier-assignable-to always merge? No, under either reading of finding F-028. Interfaces I1 and I2 both require I0; I0 is their least upper bound, but neither is verifier-assignable-to the other and interfaces are not object types, so rule 4 makes the merge fail (`Interfaces.not_complete`, `merge_not_complete`). The passage responsible is rule 3 of §III.1.8.1.3, which applies to object types only.

**Working choice.** The merge is defined as the text states it, and the law is recorded as failing.

**Other readings.**

- Interface types count as object types in rule 3: under author 1's reading of finding F-028 the counterexample then merges, to I0. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`method-flow.merge`](judgments/method-flow.md#method-flow.merge)

**Shared definitions.** [`Types.merge_not_complete`](definitions.md#Codicil.Types.merge_not_complete), [`Method.Orders.order_decides_success`](definitions.md#Codicil.Method.Orders.order_decides_success)

## F-036

**Kind.** conflict

**About.** §I.8.7, Definitions, "A type T is a reference type if and only if", rules 1-2; §I.8.2.1, the list item "Reference types"; §I.8.9.2, paragraph 2, sentence 1 ("While pointer types are reference types"); §I.8.2.4, paragraph 1, sentence 4; §III.1.8.1.2.3, rule 9

§I.8.7 says that a type is a reference type "if and only if" it is a possibly-instantiated object, delegate or interface, or an array type. §I.8.2.1 and §I.8.9.2 count pointer types as reference types, and §I.8.2.4 makes boxed types object types. Which set is meant in rules 3 and 4 of compatible-with and rule 9 of verifier-assignable-to, where the null type may go? Both authors raised this and answered alike.

**Working choice.** The definition of §I.8.7 (`Reference`): named classes, delegates and interfaces, and arrays. Pointer types, boxed types, generic parameters and the null type are not reference types.

**Other readings.**

- Pointer types and boxed types are reference types too. Rule 9 then makes the null type verifier-assignable-to those of them that are their own verification type, such as a boxed type or a managed pointer to a class. Under the working choice of finding F-011 the verification type of an unmanaged pointer type is native int, which no reading counts as a reference type. The null type pushed by ldnull may then be stored to a slot of type C&, for a class C, which the working choice rejects. The reading changes no verdict of the rules written so far for arithmetic, comparison and conversion instructions. That is argued, and not proved in the library. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`stloc.verifiable`](rules/stloc.md#stloc.verifiable), [`starg.correct`](rules/starg.md#starg.correct), [`starg.verifiable`](rules/starg.md#starg.verifiable), [`box.boxable`](rules/box.md#box.boxable), [`box.assignable`](rules/box.md#box.assignable), [`isinst.target`](rules/isinst.md#isinst.target), [`stfld.correct`](rules/stfld.md#stfld.correct), [`stfld.verifiable`](rules/stfld.md#stfld.verifiable), [`stind.correct`](rules/stind.md#stind.correct), [`newobj.correct`](rules/newobj.md#newobj.correct), [`newobj.verifiable`](rules/newobj.md#newobj.verifiable), [`stelem.element`](rules/stelem.md#stelem.element), [`stelem.reference`](rules/stelem.md#stelem.reference), [`stelem.compatible`](rules/stelem.md#stelem.compatible), [`ret.verifiable`](rules/ret.md#ret.verifiable), [`call.calls.thisCorrect`](rules/call.md#call.calls.thisCorrect), [`call.calls.thisVerifiable`](rules/call.md#call.calls.thisVerifiable), [`call.calls.correct`](rules/call.md#call.calls.correct), [`call.calls.verifiable`](rules/call.md#call.calls.verifiable), [`callvirt.domain`](rules/callvirt.md#callvirt.domain), [`callvirt.subclass`](rules/callvirt.md#callvirt.subclass), [`callvirt.calls.thisCorrect`](rules/callvirt.md#callvirt.calls.thisCorrect), [`callvirt.calls.thisVerifiable`](rules/callvirt.md#callvirt.calls.thisVerifiable), [`callvirt.calls.correct`](rules/callvirt.md#callvirt.calls.correct), [`callvirt.calls.verifiable`](rules/callvirt.md#callvirt.calls.verifiable), [`method-flow.merge`](judgments/method-flow.md#method-flow.merge)

**Shared definitions.** [`Types.Reference`](definitions.md#Codicil.Types.Reference), [`Types.Compatible`](definitions.md#Codicil.Types.Compatible), [`Types.Verifier`](definitions.md#Codicil.Types.Verifier)

## F-037

**Kind.** conflict

**About.** §I.8.7, Definitions, "The reduced type of a type T", rule 2; §I.8.7, Informative text, "reduced types" ("The reduced types are a subset of the underlying types"); §I.8.5.2, the paragraph on enums ("Instances of an enum, however, shall be assignable-to the underlying type, and vice versa"); §II.14.3, paragraph 1, and the paragraph on binding ("an unboxed enum freely interconverts with its underlying type")

Rule 2 of the reduced type reads "Otherwise, the reduced type is itself." For an enumeration over bool or char, taken as T itself, the enumeration is its own reduced, verification and intermediate type, and is not assignable-to its underlying type, against §I.8.5.2; and the reduced types would not be a subset of the underlying types. Both authors raised this and answered alike.

**Working choice.** "Itself" is the underlying type of T (`Reduced`): an enumeration over bool or char reduces to bool or char, and its verification type is int8 or int16.

**Other readings.**

- "Itself" is T: such an enumeration is its own reduced, verification and intermediate type, and is not assignable-to bool, char or int32. Take a slot of a type E, an enumeration over bool. The store of an int32 to it is then rejected, where the working choice accepts it. ldarg of the slot pushes E, where the working choice pushes int32, and ldarga and ldloca push E&, where it pushes int8&. No verdict of the rules written so far for arithmetic, comparison and conversion instructions changes under this reading. That is argued, and not proved in the library. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`ldloc.result`](rules/ldloc.md#ldloc.result), [`ldloca.result`](rules/ldloca.md#ldloca.result), [`stloc.verifiable`](rules/stloc.md#stloc.verifiable), [`ldarg.result`](rules/ldarg.md#ldarg.result), [`ldarga.result`](rules/ldarga.md#ldarga.result), [`starg.correct`](rules/starg.md#starg.correct), [`starg.verifiable`](rules/starg.md#starg.verifiable), [`box.assignable`](rules/box.md#box.assignable), [`initobj.assignable`](rules/initobj.md#initobj.assignable), [`ldflda.result`](rules/ldflda.md#ldflda.result), [`ldsfld.result`](rules/ldsfld.md#ldsfld.result), [`stfld.correct`](rules/stfld.md#stfld.correct), [`stfld.verifiable`](rules/stfld.md#stfld.verifiable), [`ldobj.assignable`](rules/ldobj.md#ldobj.assignable), [`ldobj.result`](rules/ldobj.md#ldobj.result), [`stind.correct`](rules/stind.md#stind.correct), [`stind.suffix`](rules/stind.md#stind.suffix), [`newobj.signature`](rules/newobj.md#newobj.signature), [`newobj.correct`](rules/newobj.md#newobj.correct), [`newobj.verifiable`](rules/newobj.md#newobj.verifiable), [`stelem.compatible`](rules/stelem.md#stelem.compatible), [`ret.verifiable`](rules/ret.md#ret.verifiable), [`call.calls.tailResult`](rules/call.md#call.calls.tailResult), [`call.calls.thisCorrect`](rules/call.md#call.calls.thisCorrect), [`call.calls.thisVerifiable`](rules/call.md#call.calls.thisVerifiable), [`call.calls.correct`](rules/call.md#call.calls.correct), [`call.calls.verifiable`](rules/call.md#call.calls.verifiable), [`call.calls.result`](rules/call.md#call.calls.result), [`callvirt.calls.tailResult`](rules/callvirt.md#callvirt.calls.tailResult), [`callvirt.calls.thisCorrect`](rules/callvirt.md#callvirt.calls.thisCorrect), [`callvirt.calls.thisVerifiable`](rules/callvirt.md#callvirt.calls.thisVerifiable), [`callvirt.calls.correct`](rules/callvirt.md#callvirt.calls.correct), [`callvirt.calls.verifiable`](rules/callvirt.md#callvirt.calls.verifiable), [`callvirt.pointsTo`](rules/callvirt.md#callvirt.pointsTo), [`callvirt.calls.result`](rules/callvirt.md#callvirt.calls.result), [`ldind.assignable`](rules/ldind.md#ldind.assignable), [`method-flow.sameKinds`](judgments/method-flow.md#method-flow.sameKinds), [`method-flow.merge`](judgments/method-flow.md#method-flow.merge)

**Shared definitions.** [`Types.Reduced`](definitions.md#Codicil.Types.Reduced), [`Types.Pointee`](definitions.md#Codicil.Types.Pointee), [`Types.Verification`](definitions.md#Codicil.Types.Verification), [`Calls.Pushed`](definitions.md#Codicil.Calls.Pushed), [`Method.Flow.SlotKindOf`](definitions.md#Codicil.Method.Flow.SlotKindOf)

## F-038

**Kind.** ambiguous

**About.** §I.8.7.1, paragraph 1 ("Formally, the compatible-with relation is the smallest relation that is closed under the following rules"); §I.8.7.3, paragraph 2 ("if one of the following holds"); §III.1.8.1.2.3, paragraph 2 ("if and only if")

Only compatible-with is said to be the smallest relation closed under its rules. Assignable-to is introduced with "if", and verifier-assignable-to with "if and only if" over rules that refer to the relation itself. Is each the least relation closed under its rules? Both authors raised this and answered alike.

**Working choice.** Yes: each relation is the least closed under its rules, an inductive definition (`Holds`), with finite derivations.

**Other readings.**

- A larger relation that satisfies the rules is allowed, so that pairs no finite use of the rules relates may be related. For example, a value of one class could be stored to a slot of an unrelated class: with T for V, rule 2 of verifier-assignable-to gives a pair from the pair itself. The reading does not say which pairs a larger relation has. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`stloc.verifiable`](rules/stloc.md#stloc.verifiable), [`starg.correct`](rules/starg.md#starg.correct), [`starg.verifiable`](rules/starg.md#starg.verifiable), [`box.assignable`](rules/box.md#box.assignable), [`initobj.assignable`](rules/initobj.md#initobj.assignable), [`ldflda.suits`](rules/ldflda.md#ldflda.suits), [`ldflda.has`](rules/ldflda.md#ldflda.has), [`stfld.suits`](rules/stfld.md#stfld.suits), [`stfld.correct`](rules/stfld.md#stfld.correct), [`stfld.has`](rules/stfld.md#stfld.has), [`stfld.verifiable`](rules/stfld.md#stfld.verifiable), [`ldobj.assignable`](rules/ldobj.md#ldobj.assignable), [`stind.correct`](rules/stind.md#stind.correct), [`stind.suffix`](rules/stind.md#stind.suffix), [`newobj.signature`](rules/newobj.md#newobj.signature), [`newobj.correct`](rules/newobj.md#newobj.correct), [`newobj.verifiable`](rules/newobj.md#newobj.verifiable), [`newobj.virtualTarget`](rules/newobj.md#newobj.virtualTarget), [`newobj.directTarget`](rules/newobj.md#newobj.directTarget), [`stelem.compatible`](rules/stelem.md#stelem.compatible), [`ret.verifiable`](rules/ret.md#ret.verifiable), [`call.calls.tailResult`](rules/call.md#call.calls.tailResult), [`call.calls.thisCorrect`](rules/call.md#call.calls.thisCorrect), [`call.calls.thisVerifiable`](rules/call.md#call.calls.thisVerifiable), [`call.calls.correct`](rules/call.md#call.calls.correct), [`call.calls.verifiable`](rules/call.md#call.calls.verifiable), [`callvirt.calls.tailResult`](rules/callvirt.md#callvirt.calls.tailResult), [`callvirt.subclass`](rules/callvirt.md#callvirt.subclass), [`callvirt.calls.thisCorrect`](rules/callvirt.md#callvirt.calls.thisCorrect), [`callvirt.calls.thisVerifiable`](rules/callvirt.md#callvirt.calls.thisVerifiable), [`callvirt.calls.correct`](rules/callvirt.md#callvirt.calls.correct), [`callvirt.calls.verifiable`](rules/callvirt.md#callvirt.calls.verifiable), [`ldind.assignable`](rules/ldind.md#ldind.assignable), [`method-flow.merge`](judgments/method-flow.md#method-flow.merge)

**Shared definitions.** [`Types.Compatible`](definitions.md#Codicil.Types.Compatible), [`Types.Assignable`](definitions.md#Codicil.Types.Assignable), [`Types.Verifier`](definitions.md#Codicil.Types.Verifier), [`Types.Decide.decide`](definitions.md#Codicil.Types.Decide.decide), [`Types.Decide.Universe.judge`](definitions.md#Codicil.Types.Decide.Universe.judge), [`Types.Decide.Local.answer`](definitions.md#Codicil.Types.Decide.Local.answer), [`Types.Decide.Local.test`](definitions.md#Codicil.Types.Decide.Local.test), [`Types.Decide.Universe.UniverseCloses`](definitions.md#Codicil.Types.Decide.Universe.UniverseCloses), [`Types.Decide.Universe.Suffices`](definitions.md#Codicil.Types.Decide.Universe.Suffices), [`Types.Decide.Universe.GoalsClose`](definitions.md#Codicil.Types.Decide.Universe.GoalsClose), [`Types.Decide.Universe.UpsFlat`](definitions.md#Codicil.Types.Decide.Universe.UpsFlat), [`Types.Decide.Local.Adequate`](definitions.md#Codicil.Types.Decide.Local.Adequate), [`Types.Decide.Local.conclusive`](definitions.md#Codicil.Types.Decide.Local.conclusive), [`Types.Decide.verifierApart`](definitions.md#Codicil.Types.Decide.verifierApart), [`Types.Decide.Apart.region_all`](definitions.md#Codicil.Types.Decide.Apart.region_all), [`Types.Decide.Apart.Rows`](definitions.md#Codicil.Types.Decide.Apart.Rows)

## F-039

**Kind.** silent

**About.** §III.1.8.1.2.3, rules 4 and 5; §I.8.7.2, paragraph 3 (pointer-element-compatible-with)

Rules 4 and 5 of verifier-assignable-to use "V is pointer-element-assignable-to W", which no passage defines. Both authors raised this and answered alike.

**Working choice.** V& is pointer-element-compatible-with W& (§I.8.7.2): the two ordinary managed pointers have the same verification type.

**Other readings.**

- V is assignable-to W: a pointer to int32 could then flow to a controlled-mutability pointer to native int. *Effect: it accepts something the working choice rejects.*
- V is verifier-assignable-to W: a controlled-mutability pointer to a class is then verifier-assignable-to one to its base class. *Effect: it accepts something the working choice rejects.*
- Rules 4 and 5 are unusable, the term being undefined; the merge of the last paragraph of §III.1.8.1.3 still holds by its own sentence. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`method-flow.merge`](judgments/method-flow.md#method-flow.merge)

**Shared definitions.** [`Types.Verifier`](definitions.md#Codicil.Types.Verifier)

## F-040

**Kind.** ambiguous

**About.** §III.1.8.1.2.3, rule 8

Rule 8 of verifier-assignable-to reads "T is boxed X for a generic parameter X and V is a generic constraint declared on parameter X." V is bound nowhere, and U does not occur. Both authors raised this and answered alike.

**Working choice.** V is read as U: rule 8 relates boxed X to each type constraint declared on X. Boxed X is then verifier-assignable-to each declared constraint that is its own verification type, as a class or an interface is; finding F-031 has the other case.

**Other readings.**

- As written: the rule holds for every U as soon as X has a declared constraint. A value of type boxed X, for X constrained to a class C, may then be stored to a slot of a class unrelated to C. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`stloc.verifiable`](rules/stloc.md#stloc.verifiable), [`starg.correct`](rules/starg.md#starg.correct), [`starg.verifiable`](rules/starg.md#starg.verifiable), [`box.assignable`](rules/box.md#box.assignable), [`ldflda.has`](rules/ldflda.md#ldflda.has), [`stfld.correct`](rules/stfld.md#stfld.correct), [`stfld.has`](rules/stfld.md#stfld.has), [`stfld.verifiable`](rules/stfld.md#stfld.verifiable), [`stind.correct`](rules/stind.md#stind.correct), [`newobj.correct`](rules/newobj.md#newobj.correct), [`newobj.verifiable`](rules/newobj.md#newobj.verifiable), [`newobj.virtualTarget`](rules/newobj.md#newobj.virtualTarget), [`newobj.directTarget`](rules/newobj.md#newobj.directTarget), [`ret.verifiable`](rules/ret.md#ret.verifiable), [`call.calls.thisCorrect`](rules/call.md#call.calls.thisCorrect), [`call.calls.thisVerifiable`](rules/call.md#call.calls.thisVerifiable), [`call.calls.correct`](rules/call.md#call.calls.correct), [`call.calls.verifiable`](rules/call.md#call.calls.verifiable), [`callvirt.subclass`](rules/callvirt.md#callvirt.subclass), [`callvirt.calls.thisCorrect`](rules/callvirt.md#callvirt.calls.thisCorrect), [`callvirt.calls.thisVerifiable`](rules/callvirt.md#callvirt.calls.thisVerifiable), [`callvirt.calls.correct`](rules/callvirt.md#callvirt.calls.correct), [`callvirt.calls.verifiable`](rules/callvirt.md#callvirt.calls.verifiable), [`method-flow.merge`](judgments/method-flow.md#method-flow.merge)

**Shared definitions.** [`Types.Verifier`](definitions.md#Codicil.Types.Verifier)

## F-041

**Kind.** silent

**About.** §III.1.8.1.2.3, rules 6-8; §I.8.7, Definitions, the note after "The direct base class" rule 4 ("generic parameters have no direct base class"); §II.9.11, paragraph 1 (type constraints and special constraints); §II.9.11, the paragraph after the first note ("to inherit from at most one base class (if none is specified, the CLI defaults to inheriting from System.Object)")

A generic parameter has no direct base class and no directly implemented interfaces, so boxed X is verifier-assignable-to only what rule 8 names, the constraints "declared on" X. Is boxed X verifier-assignable-to System.Object when no constraint says so, or to System.ValueType under a value-type special constraint? §II.9.11 says that where no base class is specified as a constraint "the CLI defaults to inheriting from System.Object"; it does not say that this default is a declared constraint. Both authors raised the question and answered alike; neither cited that sentence.

**Working choice.** No: besides itself, boxed X is verifier-assignable-to those of its declared type constraints that are their own verification types, as a class or an interface is, and to what they are verifier-assignable-to, only. The special constraints name no target, and the default of §II.9.11 is not read as a declared constraint. What a program gives as the constraints of a parameter is input (`Program.constraints`). Finding F-031 says what rule 8 gives for a constraint that is not its own verification type.

**Other readings.**

- Boxed X is always verifier-assignable-to System.Object, as the default of §II.9.11 suggests, and to System.ValueType under a value-type constraint. A value of type boxed X, for X with no constraint, may then be stored to a slot of type System.Object. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`stloc.verifiable`](rules/stloc.md#stloc.verifiable), [`starg.correct`](rules/starg.md#starg.correct), [`starg.verifiable`](rules/starg.md#starg.verifiable), [`box.assignable`](rules/box.md#box.assignable), [`stfld.correct`](rules/stfld.md#stfld.correct), [`stfld.verifiable`](rules/stfld.md#stfld.verifiable), [`stind.correct`](rules/stind.md#stind.correct), [`newobj.correct`](rules/newobj.md#newobj.correct), [`newobj.verifiable`](rules/newobj.md#newobj.verifiable), [`newobj.virtualTarget`](rules/newobj.md#newobj.virtualTarget), [`newobj.directTarget`](rules/newobj.md#newobj.directTarget), [`ret.verifiable`](rules/ret.md#ret.verifiable), [`call.calls.thisCorrect`](rules/call.md#call.calls.thisCorrect), [`call.calls.thisVerifiable`](rules/call.md#call.calls.thisVerifiable), [`call.calls.correct`](rules/call.md#call.calls.correct), [`call.calls.verifiable`](rules/call.md#call.calls.verifiable), [`callvirt.subclass`](rules/callvirt.md#callvirt.subclass), [`callvirt.calls.thisCorrect`](rules/callvirt.md#callvirt.calls.thisCorrect), [`callvirt.calls.thisVerifiable`](rules/callvirt.md#callvirt.calls.thisVerifiable), [`callvirt.calls.correct`](rules/callvirt.md#callvirt.calls.correct), [`callvirt.calls.verifiable`](rules/callvirt.md#callvirt.calls.verifiable), [`method-flow.merge`](judgments/method-flow.md#method-flow.merge)

**Shared definitions.** [`Types.Verifier`](definitions.md#Codicil.Types.Verifier)

## F-042

**Kind.** conflict

**About.** §I.8.7, Definitions, "The intermediate type of a type T", rule 2; §III.1.8.1.2.1, the informative table, column "Verification Type (in stack state)", rows float32 and float64; §III.1.8.1.2.1, paragraph 1, sentence 3 ("verification treats floating-point numbers on the stack as 64-bit quantities regardless of the actual representation"); §I.8.7, Definitions, the note after "The intermediate type of a type T" ("differing only for floating-point types")

The intermediate type of float32 and float64 is F (§I.8.7); the informative table of §III.1.8.1.2.1 gives float64 for both in the stack state, and the normative paragraph before it says that verification treats floating-point numbers on the stack "as 64-bit quantities regardless of the actual representation". The note after the definition says that the two differ "only for floating-point types", so the standard knows of the difference. Both authors raised this and answered alike.

**Working choice.** F, by the numbered definition of §I.8.7: the Verifiability paragraphs of the instructions that load an argument or a local (§III.3.38, §III.3.43) track the intermediate type. The sentence of §III.1.8.1.2.1 is read as saying that verification does not tell float32 from float64 on the stack, which F gives too; the table is informative.

**Other readings.**

- float64 is the stack type of both. Both readings map float32 and float64 to one stack type, so the relations relate the same pairs; only the name of the type pushed differs. For the loads and stores this has been worked out: ldarg of a float32 or a float64 argument pushes float64 and not F, and no verdict changes. No verdict of the rules written so far for arithmetic, comparison and conversion instructions changes under this reading: only the name of the floating-point type that is pushed differs. The same holds for the instructions on objects, fields, arrays and addresses, for the branches and the other transfers of control, and for the calls, on every input that a valid program can supply. That is argued, and not proved in the library. *Effect: it has no established effect on a verdict.*

**Ruling.** None yet.

**Clauses.** None yet. No clause cites this finding. Its other reading changes the name of the type that ldarg pushes for a floating-point argument, and no verdict of a load or a store. Nor does it change a verdict of the rules written so far for arithmetic, comparison and conversion instructions, where again only the name of the floating-point type that is pushed differs; that is argued. F and float64 have the same intermediate type, so each is assignable-to the other by rule 3 of §I.8.7.3, and by transitivity the two are verifier-assignable-to the same types. They are also one type among those that the CLI tracks (§III.1.5). That serves for the branches and the other transfers of control and for the calls. It serves for the instructions on objects, fields, arrays and addresses as well, with one addition. Compatible-with and array-element-compatible-with do tell the two names apart: float64 is related to itself, and F is not related to float64. The two readings then differ on whether a floating-point value on the stack is related to float64 by one of these. Where a condition asks that, the code is invalid under both readings, for another reason, so no valid program supplies the input. What a pointer points to and what a signature or a token names keep their own types under both readings. All this is argued, and not proved in the library.

**Shared definitions.** [`Types.Intermediate`](definitions.md#Codicil.Types.Intermediate)

## F-043

**Kind.** silent

**About.** §I.8.7.1, method-signature compatible-with, rule 3; §II.14.6.1, delegate-assignable-to, rule 2 ("T and D have the same number of parameters")

Rule 3 of method-signature compatible-with relates "each parameter type of P of T, and corresponding type Q of U". It does not say that the two signatures have the same number of parameters, or of generic parameters. Both authors raised this and answered alike on the parameters.

**Working choice.** The two have the same number of parameters (each is paired with one of the other to the end of both lists), and, as author 2 records it, the same number of generic parameters.

**Other readings.**

- Only the parameters that have a counterpart are compared, or the numbers of generic parameters are not compared. The address of a static method void M(int32, int32), pushed by ldftn, may then be stored to a slot of type method void *(int32). *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`stloc.verifiable`](rules/stloc.md#stloc.verifiable), [`starg.correct`](rules/starg.md#starg.correct), [`starg.verifiable`](rules/starg.md#starg.verifiable), [`box.assignable`](rules/box.md#box.assignable), [`initobj.assignable`](rules/initobj.md#initobj.assignable), [`stfld.correct`](rules/stfld.md#stfld.correct), [`stfld.verifiable`](rules/stfld.md#stfld.verifiable), [`ldobj.assignable`](rules/ldobj.md#ldobj.assignable), [`stind.correct`](rules/stind.md#stind.correct), [`newobj.signature`](rules/newobj.md#newobj.signature), [`newobj.correct`](rules/newobj.md#newobj.correct), [`newobj.verifiable`](rules/newobj.md#newobj.verifiable), [`stelem.compatible`](rules/stelem.md#stelem.compatible), [`ret.verifiable`](rules/ret.md#ret.verifiable), [`call.calls.tailResult`](rules/call.md#call.calls.tailResult), [`call.calls.thisCorrect`](rules/call.md#call.calls.thisCorrect), [`call.calls.thisVerifiable`](rules/call.md#call.calls.thisVerifiable), [`call.calls.correct`](rules/call.md#call.calls.correct), [`call.calls.verifiable`](rules/call.md#call.calls.verifiable), [`callvirt.calls.tailResult`](rules/callvirt.md#callvirt.calls.tailResult), [`callvirt.calls.thisCorrect`](rules/callvirt.md#callvirt.calls.thisCorrect), [`callvirt.calls.thisVerifiable`](rules/callvirt.md#callvirt.calls.thisVerifiable), [`callvirt.calls.correct`](rules/callvirt.md#callvirt.calls.correct), [`callvirt.calls.verifiable`](rules/callvirt.md#callvirt.calls.verifiable), [`method-flow.merge`](judgments/method-flow.md#method-flow.merge)

**Shared definitions.** [`Newobj.Each`](definitions.md#Codicil.Newobj.Each), [`Types.Compatible`](definitions.md#Codicil.Types.Compatible)

## F-044

**Kind.** ambiguous

**About.** §I.8.7, "For the purpose of type compatibility", item iv; Augments, Function Pointer Type Identity, “I.8.7 Assignment compatibility”, amending §I.8.7; §I.8.7.1, method-signature compatible-with, rule 2; §II.14.5, the syntax of a method pointer type; §II.15.3, the list of calling conventions, the unmanaged ones among them; §II.23.2.12, the two forms of Type that begin with FNPTR; §II.23.2.1, the calling conventions of a MethodDefSig ("DEFAULT, VARARG, or GENERIC"); §II.23.2.2, paragraph 1 ("the syntax diagram for a MethodRefSig is identical with that for a MethodDefSig"); §II.23.2.3, paragraph 1 ("its calling convention can specify an unmanaged target")

The augments document changes item iv of §I.8.7 so that only whether a calling convention is managed or unmanaged is part of a function pointer type: "For the purposes of type identity, the only important bit is whether the calling convention is managed or unmanaged." Rule 2 of method-signature compatible-with still says that the calling conventions "shall match exactly". What else of a convention is compared? Both authors raised this. Which unmanaged convention is compared matters only if a method pointer type can carry one, and on that two parts of the standard disagree. The assembly syntax admits it: a method pointer type is written with a calling convention (§II.14.5), and §II.15.3 lists unmanaged ones. The signature encoding gives a method pointer type as FNPTR followed by a MethodDefSig or a MethodRefSig (§II.23.2.12), whose calling conventions are "DEFAULT, VARARG, or GENERIC" (§II.23.2.1, §II.23.2.2); the unmanaged conventions appear in §II.23.2.3, for a StandAloneMethodSig. So the reading that compares the whole convention differs from the working choice only for types that the signature encoding, as printed, has no form for. The library takes types as given and reads no signature, so the disagreement is recorded here and not as a finding of its own.

**Working choice.** Author 2's record (`ConventionKey`): whether the convention is managed, the number of generic parameters and where a variable argument list starts are compared; which unmanaged convention is not.

**Other readings.**

- Author 1's: only whether the convention is managed is part of the type, so two signatures that differ in a variable argument list can be compatible. The address of a static vararg method void M(int32), pushed by ldftn, may then be stored to a slot of type method void *(int32), which the working choice rejects. *Effect: it accepts something the working choice rejects.*
- The whole convention is compared, unmanaged variants included, as rule 2 says. If a method pointer type can carry an unmanaged convention (see the summary), a value of type method unmanaged cdecl void *() may then not be stored to a slot of type method unmanaged stdcall void *(), which the working choice accepts. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`stloc.verifiable`](rules/stloc.md#stloc.verifiable), [`starg.correct`](rules/starg.md#starg.correct), [`starg.verifiable`](rules/starg.md#starg.verifiable), [`box.assignable`](rules/box.md#box.assignable), [`initobj.assignable`](rules/initobj.md#initobj.assignable), [`stfld.correct`](rules/stfld.md#stfld.correct), [`stfld.verifiable`](rules/stfld.md#stfld.verifiable), [`ldobj.assignable`](rules/ldobj.md#ldobj.assignable), [`stind.correct`](rules/stind.md#stind.correct), [`newobj.signature`](rules/newobj.md#newobj.signature), [`newobj.correct`](rules/newobj.md#newobj.correct), [`newobj.verifiable`](rules/newobj.md#newobj.verifiable), [`stelem.compatible`](rules/stelem.md#stelem.compatible), [`ret.verifiable`](rules/ret.md#ret.verifiable), [`call.calls.tailResult`](rules/call.md#call.calls.tailResult), [`call.calls.thisCorrect`](rules/call.md#call.calls.thisCorrect), [`call.calls.thisVerifiable`](rules/call.md#call.calls.thisVerifiable), [`call.calls.correct`](rules/call.md#call.calls.correct), [`call.calls.verifiable`](rules/call.md#call.calls.verifiable), [`callvirt.calls.tailResult`](rules/callvirt.md#callvirt.calls.tailResult), [`callvirt.calls.thisCorrect`](rules/callvirt.md#callvirt.calls.thisCorrect), [`callvirt.calls.thisVerifiable`](rules/callvirt.md#callvirt.calls.thisVerifiable), [`callvirt.calls.correct`](rules/callvirt.md#callvirt.calls.correct), [`callvirt.calls.verifiable`](rules/callvirt.md#callvirt.calls.verifiable), [`method-flow.merge`](judgments/method-flow.md#method-flow.merge)

**Shared definitions.** [`Newobj.Each`](definitions.md#Codicil.Newobj.Each), [`Types.Ty`](definitions.md#Codicil.Types.Ty), [`Types.Compatible`](definitions.md#Codicil.Types.Compatible)

## F-045

**Kind.** conflict

**About.** §III.1.8.1.2.3, rule 6; §I.8.7, Definitions, "The direct base class of a type T", rule 3 and the note after rule 4; §I.8.9.10, paragraph 1; §I.8.9.7, items 2 and 3

Rule 6 of verifier-assignable-to reads "T is boxed V and U is the immediate base class of V." "Immediate base class" is not defined. By rule 3 of the direct base class a value type has the base it is declared to extend, but the note after rule 4 says that "the unboxed form of a value type" has none, and §I.8.9.10 says that "In their unboxed form value types do not inherit from any type".

**Working choice.** Author 2's (`directBase`): an unboxed value type has no direct base class, as the note says, and the immediate base class in rule 6 is the base of the boxed type, System.Enum for an enumeration and System.ValueType otherwise (§I.8.9.10).

**Other readings.**

- Author 1's: the direct base class by rule 3, what the value type is declared to extend. For a declaration that §I.8.9.10 allows, the two give the same base class. They differ for a value type declared to extend some other type. No valid program has such a declaration: "Boxed value types shall inherit directly from System.ValueType unless they are enumerations". Take a value type V declared to extend a class B whose own base class is System.Object. This reading accepts the store of a boxed V to a slot of type B, which the working choice rejects, and rejects its store to a slot of type System.ValueType, which the working choice accepts. The effect recorded is what the reading does with such a declaration; on a valid program it changes nothing. *Effect: it rejects something the working choice accepts.*
- The note read alone: an unboxed value type has no base class, so rule 6 never applies to a boxed value type. The value that box int32 pushes may then not be stored to a slot of type System.ValueType, where the working choice accepts the store. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`stloc.verifiable`](rules/stloc.md#stloc.verifiable), [`starg.correct`](rules/starg.md#starg.correct), [`starg.verifiable`](rules/starg.md#starg.verifiable), [`box.assignable`](rules/box.md#box.assignable), [`stfld.correct`](rules/stfld.md#stfld.correct), [`stfld.verifiable`](rules/stfld.md#stfld.verifiable), [`stind.correct`](rules/stind.md#stind.correct), [`newobj.correct`](rules/newobj.md#newobj.correct), [`newobj.verifiable`](rules/newobj.md#newobj.verifiable), [`newobj.virtualTarget`](rules/newobj.md#newobj.virtualTarget), [`newobj.directTarget`](rules/newobj.md#newobj.directTarget), [`ret.verifiable`](rules/ret.md#ret.verifiable), [`call.calls.thisCorrect`](rules/call.md#call.calls.thisCorrect), [`call.calls.thisVerifiable`](rules/call.md#call.calls.thisVerifiable), [`call.calls.correct`](rules/call.md#call.calls.correct), [`call.calls.verifiable`](rules/call.md#call.calls.verifiable), [`callvirt.subclass`](rules/callvirt.md#callvirt.subclass), [`callvirt.calls.thisCorrect`](rules/callvirt.md#callvirt.calls.thisCorrect), [`callvirt.calls.thisVerifiable`](rules/callvirt.md#callvirt.calls.thisVerifiable), [`callvirt.calls.correct`](rules/callvirt.md#callvirt.calls.correct), [`callvirt.calls.verifiable`](rules/callvirt.md#callvirt.calls.verifiable), [`method-flow.merge`](judgments/method-flow.md#method-flow.merge)

**Shared definitions.** [`Types.DirectBase`](definitions.md#Codicil.Types.DirectBase), [`Types.Verifier`](definitions.md#Codicil.Types.Verifier)

## F-046

**Kind.** ambiguous

**About.** §I.8.7.1, method-signature compatible-with, rule 1 and the note to it; §II.22.26, rules 31-32 (EXPLICITTHIS)

The note to rule 1 of method-signature compatible-with says that variables whose signatures have HASTHIS with EXPLICITTHIS "cannot be used in verified code and are unsupported by method-signature compatible-with". Author 2 raised this; author 1 does not represent the case.

**Working choice.** Author 2's: a signature whose `this` is an explicit variable, or not known, is method-signature compatible-with nothing (`Receiver`).

**Other readings.**

- Rule 1 alone: such a signature carries the type of this and is compared like any other. The address of an instance method void M() of a class C, pushed by ldftn, may then be stored to a slot of type method instance explicit void *(class C). *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`stloc.verifiable`](rules/stloc.md#stloc.verifiable), [`starg.correct`](rules/starg.md#starg.correct), [`starg.verifiable`](rules/starg.md#starg.verifiable), [`box.assignable`](rules/box.md#box.assignable), [`initobj.assignable`](rules/initobj.md#initobj.assignable), [`stfld.correct`](rules/stfld.md#stfld.correct), [`stfld.verifiable`](rules/stfld.md#stfld.verifiable), [`ldobj.assignable`](rules/ldobj.md#ldobj.assignable), [`stind.correct`](rules/stind.md#stind.correct), [`newobj.signature`](rules/newobj.md#newobj.signature), [`newobj.correct`](rules/newobj.md#newobj.correct), [`newobj.verifiable`](rules/newobj.md#newobj.verifiable), [`stelem.compatible`](rules/stelem.md#stelem.compatible), [`ret.verifiable`](rules/ret.md#ret.verifiable), [`call.calls.tailResult`](rules/call.md#call.calls.tailResult), [`call.calls.thisCorrect`](rules/call.md#call.calls.thisCorrect), [`call.calls.thisVerifiable`](rules/call.md#call.calls.thisVerifiable), [`call.calls.correct`](rules/call.md#call.calls.correct), [`call.calls.verifiable`](rules/call.md#call.calls.verifiable), [`callvirt.calls.tailResult`](rules/callvirt.md#callvirt.calls.tailResult), [`callvirt.calls.thisCorrect`](rules/callvirt.md#callvirt.calls.thisCorrect), [`callvirt.calls.thisVerifiable`](rules/callvirt.md#callvirt.calls.thisVerifiable), [`callvirt.calls.correct`](rules/callvirt.md#callvirt.calls.correct), [`callvirt.calls.verifiable`](rules/callvirt.md#callvirt.calls.verifiable), [`method-flow.merge`](judgments/method-flow.md#method-flow.merge)

**Shared definitions.** [`Types.Ty`](definitions.md#Codicil.Types.Ty), [`Types.Compatible`](definitions.md#Codicil.Types.Compatible)

## F-047

**Kind.** ambiguous

**About.** §I.8.7.1, method-signature compatible-with, rule 4; §I.8.7, paragraph 1 ("No location or value shall have type System.Void.")

Rule 4 of method-signature compatible-with compares the return types by assignable-to, which is defined on location types; no location has type void. How are two methods that return nothing compared? Author 2 raised this; author 1 takes the same side.

**Working choice.** `void` marks a missing result, and it is related to itself by rule 1 of assignable-to and to nothing else.

**Other readings.**

- Rule 4 needs location types: two signatures that return nothing are not method-signature compatible-with each other. The address of a static method void M(int32) may then not be stored to a slot of type method void *(unsigned int32), where the working choice accepts the store. Two identical signatures are still related, by identity. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`stloc.verifiable`](rules/stloc.md#stloc.verifiable), [`starg.correct`](rules/starg.md#starg.correct), [`starg.verifiable`](rules/starg.md#starg.verifiable), [`box.assignable`](rules/box.md#box.assignable), [`initobj.assignable`](rules/initobj.md#initobj.assignable), [`stfld.correct`](rules/stfld.md#stfld.correct), [`stfld.verifiable`](rules/stfld.md#stfld.verifiable), [`ldobj.assignable`](rules/ldobj.md#ldobj.assignable), [`stind.correct`](rules/stind.md#stind.correct), [`newobj.signature`](rules/newobj.md#newobj.signature), [`newobj.correct`](rules/newobj.md#newobj.correct), [`newobj.verifiable`](rules/newobj.md#newobj.verifiable), [`stelem.compatible`](rules/stelem.md#stelem.compatible), [`ret.verifiable`](rules/ret.md#ret.verifiable), [`call.calls.tailResult`](rules/call.md#call.calls.tailResult), [`call.calls.thisCorrect`](rules/call.md#call.calls.thisCorrect), [`call.calls.thisVerifiable`](rules/call.md#call.calls.thisVerifiable), [`call.calls.correct`](rules/call.md#call.calls.correct), [`call.calls.verifiable`](rules/call.md#call.calls.verifiable), [`callvirt.calls.tailResult`](rules/callvirt.md#callvirt.calls.tailResult), [`callvirt.calls.thisCorrect`](rules/callvirt.md#callvirt.calls.thisCorrect), [`callvirt.calls.thisVerifiable`](rules/callvirt.md#callvirt.calls.thisVerifiable), [`callvirt.calls.correct`](rules/callvirt.md#callvirt.calls.correct), [`callvirt.calls.verifiable`](rules/callvirt.md#callvirt.calls.verifiable), [`method-flow.merge`](judgments/method-flow.md#method-flow.merge)

**Shared definitions.** [`Types.Ty`](definitions.md#Codicil.Types.Ty), [`Types.Compatible`](definitions.md#Codicil.Types.Compatible)

## F-048

**Kind.** silent

**About.** §I.8.7.1, paragraph 1 ("A signature type T"); §I.8.7.3, paragraph 2 ("A location type T"); §I.8.7, Informative text, "transient types"; §III.1.8.1.2.3, rules 2 and 3

Compatible-with is defined on signature types and assignable-to on location types, yet rule 3 of verifier-assignable-to applies assignable-to to verification types, which include the transient types, and its rule 2 lets V range over all types. Are the relations of §I.8.7 defined on transient types? Author 1 raised this; author 2 takes the same side.

**Working choice.** The relations are defined on every type of the model, transient types included; their rules relate a transient type to another only through rules 4 to 9 of verifier-assignable-to.

**Other readings.**

- Compatible-with and assignable-to do not hold of transient types at all. Rule 1 of verifier-assignable-to still gives identity. For the loads and stores the reading changes nothing. The relations of §I.8.7 relate a transient type to itself only, and rule 1 restores that. The other judgments lost compare method signatures with a transient type in them, and no argument or local variable has such a type. The reading also changes nothing for the arithmetic, comparison and conversion instructions, for the instructions on objects, fields, arrays and addresses, for the branches and the other transfers of control, and for the calls. The `pending` text gives the reason. That is argued, and not proved in the library. *Effect: it has no established effect on a verdict.*

**Ruling.** None yet.

**Clauses.** None yet. No clause cites this finding. Its other reading removes from the relations of §I.8.7 only that a transient type is related to itself, which rule 1 of verifier-assignable-to restores, and judgments on method signatures with a transient type in them, which no argument or local variable can have. So no store depends on the reading. For the arithmetic, comparison and conversion instructions, for the instructions on objects, fields, arrays and addresses, for the branches and the other transfers of control, and for the calls, there are three cases. First, a comparison by verifier-assignable-to: rule 1 restores what is lost, as for a store. Second, a comparison by a relation of §I.8.7 itself. The type compared with is there one that a location, a signature or a token has, which is never transient. A transient type is related to no such type under either reading. A result type may be void, which no location has. But void is not one of the transient types, which §I.8.7 lists as boxed types, controlled-mutability managed pointer types and the null type. How void is compared is finding F-047. Third, the signature of a method pointer on the stack. It can carry a boxed type as the type of this (§I.8.6.1.5). The signature it is compared with is one that a program writes, and has no transient type in it. So the two are not related, under either reading. This is argued, and not proved in the library.

**Shared definitions.** [`Types.Assignable`](definitions.md#Codicil.Types.Assignable)

## F-049

**Kind.** ambiguous

**About.** §I.8.7, Informative text, "storage types" and "transient types"; §I.8.7.1, rule 9; §III.1.8.1.2.1, the informative table, row "Method pointer"; §II.14.5, paragraph 2, sentence 1 ("a method whose signature is method-signature-compatible-with (§I.8.7.1) the type of the method pointer")

The informative text says that method signatures are not storage types. How does a method pointer take part in compatible-with on location types and assignable-to? §II.14.5 says that a variable of method pointer type holds the address of a method whose signature is method-signature-compatible-with the type of the pointer, which speaks for the working choice. Author 2 raised this; author 1 takes the same side.

**Working choice.** A method signature types a method pointer, and rule 9 of compatible-with applies to it through rule 1 of §I.8.7.2.

**Other readings.**

- Method pointers are compared by identity alone as locations, so two compatible but different signatures are not assignable-to each other. The address of a static method void M(int32) may then not be stored to a slot of type method void *(unsigned int32), where the working choice accepts the store. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`stloc.verifiable`](rules/stloc.md#stloc.verifiable), [`starg.correct`](rules/starg.md#starg.correct), [`starg.verifiable`](rules/starg.md#starg.verifiable), [`box.assignable`](rules/box.md#box.assignable), [`initobj.assignable`](rules/initobj.md#initobj.assignable), [`stfld.correct`](rules/stfld.md#stfld.correct), [`stfld.verifiable`](rules/stfld.md#stfld.verifiable), [`ldobj.assignable`](rules/ldobj.md#ldobj.assignable), [`stind.correct`](rules/stind.md#stind.correct), [`newobj.signature`](rules/newobj.md#newobj.signature), [`newobj.correct`](rules/newobj.md#newobj.correct), [`newobj.verifiable`](rules/newobj.md#newobj.verifiable), [`stelem.compatible`](rules/stelem.md#stelem.compatible), [`ret.verifiable`](rules/ret.md#ret.verifiable), [`call.calls.tailResult`](rules/call.md#call.calls.tailResult), [`call.calls.thisCorrect`](rules/call.md#call.calls.thisCorrect), [`call.calls.thisVerifiable`](rules/call.md#call.calls.thisVerifiable), [`call.calls.correct`](rules/call.md#call.calls.correct), [`call.calls.verifiable`](rules/call.md#call.calls.verifiable), [`callvirt.calls.tailResult`](rules/callvirt.md#callvirt.calls.tailResult), [`callvirt.calls.thisCorrect`](rules/callvirt.md#callvirt.calls.thisCorrect), [`callvirt.calls.thisVerifiable`](rules/callvirt.md#callvirt.calls.thisVerifiable), [`callvirt.calls.correct`](rules/callvirt.md#callvirt.calls.correct), [`callvirt.calls.verifiable`](rules/callvirt.md#callvirt.calls.verifiable), [`method-flow.merge`](judgments/method-flow.md#method-flow.merge)

**Shared definitions.** [`Types.Location`](definitions.md#Codicil.Types.Location)

## F-050

**Kind.** silent

**About.** §I.8.7, Definitions, "The underlying type of a type T", rule 1; §I.8.2.2, Table I.1; §II.14.3, paragraph 1

The built-in value types of Table I.1 are types of the class library. The texts do not say outright that none of them is an enumeration type. Author 1 raised this; author 2 takes the same side.

**Working choice.** No built-in type is an enumeration; only a declared type is.

**Other readings.**

- A built-in type is an enumeration where its declaration in the library says so. No admitted text declares one so. On the admitted texts it therefore changes no load or store, and nothing for the arithmetic, comparison and conversion instructions, for the instructions on objects, fields, arrays and addresses, for the branches and the other transfers of control, or for the calls. That is argued, and not proved in the library. *Effect: it has no established effect on a verdict.*

**Ruling.** None yet.

**Clauses.** None yet. No clause cites this finding. Its other reading has an effect only if a declaration of the class library makes a built-in type an enumeration. No admitted text has such a declaration, so no input on which a load or a store would differ is known. The argument does not depend on the instruction. By §II.14.3 a type is an enum "if and only if it has an immediate base type of System.Enum", and no admitted text gives a built-in type that base. The declaration would be one of the class library, and not of the program that is verified. So the two readings agree on every declaration that the texts give, for the arithmetic, comparison and conversion instructions, for the instructions on objects, fields, arrays and addresses, for the branches and the other transfers of control, and for the calls. That is argued, and not proved in the library.

**Shared definitions.** [`Types.Ty`](definitions.md#Codicil.Types.Ty)

## F-051

**Kind.** conflict

**About.** §I.8.7.1, method-signature compatible-with, rules 3 and 4; §II.14.5, paragraph 1, sentence 1 ("Variables of type method pointer shall store the address of the entry point to a method whose signature is method-signature-compatible-with (§I.8.7.1) the type of the method pointer."); §III.3.20, Description ("The arguments are passed as though by implicit starg (§III.3.61) instructions"), Correctness ("all other items must be identical in the two signatures"), and Verifiability, item (c) and the last note ("verification requires correctness"); §III.1.6, paragraph 1 ("the implicit assignment of argument values on the stack to the parameters of the called method"); §I.12.1.2, the rules on calling a method and on returning from one, and the last sentence; §I.12.1.3, the paragraph on storage locations ("represented using an internal floating-point type"); §I.8.7.3, rules 3 and 4, and the note after rule 5; §III.3.57, Verifiability, the note ("as the operation is stack-to-stack no representation changes occur")

§II.14.5 says that a variable of method pointer type holds the address of a method "whose signature is method-signature-compatible-with (§I.8.7.1) the type of the method pointer", so in the rules of §I.8.7.1 T is the method's signature and U the pointer type. Rule 3 then asks that each parameter type of the method be assignable-to the corresponding parameter type of the pointer type, and rule 4 that the return type of the pointer type be assignable-to the return type of the method. As printed, a method that takes a string and returns an object is method-signature compatible-with a pointer type that takes an object and returns a string. Both directions are the reverse of what a call through the pointer needs. The Verifiability paragraph of calli checks the arguments against "ftn’s tracked method signature", which is the pointer type, and tracks the result at that signature's return type. A calli checked against the pointer type alone would therefore pass the method an object where its signature asks for a string, and the caller would expect a string where the method returns an object. The Correctness paragraph of calli asks for something else again: the method's signature is to be method-signature compatible-with the signature given at the call site, and, apart from the HASTHIS and EXPLICITTHIS flags, "all other items must be identical in the two signatures". A note to the Verifiability paragraph adds that "verification requires correctness". Taken at its word, the Correctness paragraph makes a call through such a pointer incorrect unless the two signatures are identical, whatever §I.8.7.1 relates. The conflict is left open. A second question is in the same rules. They use assignable-to, which relates types of different nominal widths: int32 and native int by its rule 4, and by its rule 3 float32 and float64, and the integers of 8, 16 and 32 bits with one another. Whether that matters depends on whether something converts the value to the type the method itself declares. The standard describes conversions at a call. A call assigns the arguments "to the parameters of the called method" as an implicit starg (§III.1.6); it "truncates just as any other store would when the argument is larger than the parameter", and a returned value is truncated to the return type of the method and extended again when it is loaded (§I.12.1.2); floating-point arguments and return values are held in an internal representation (§I.12.1.3). But §I.12.1.2 also says that the CLI does not specify "whether truncation of short integer arguments occurs at the call site or in the target method", and a call site that reaches a method through a pointer has the pointer type's signature, not the method's. Of ret the standard notes that "no representation changes occur". So where a conversion to the method's own types is made, a difference of width does only what §I.8.7.3 says of any assignment by these rules, which "may change the representation and meaning of the assigned value". Where none is made, the method is given, or returns, a value converted for another type than its own signature declares, and that is so whichever way rules 3 and 4 point. Compatible-with relates value types by identity alone and does not raise the second question.

**Working choice.** As printed (the rule `signature` of `Holds`): each parameter type of T is assignable-to the corresponding one of U, and the return type of U is assignable-to that of T. The maintainer asked for this finding; the rule stays as printed until it is ruled on.

**Other readings.**

- The directions are the reverse of those printed: each parameter type of the pointer type is assignable-to the method's, and the method's return type is assignable-to the pointer type's. That is what a call through the pointer needs where the types are reference types. It relates other pairs of signatures than the working choice does: it accepts some that the working choice rejects and rejects some that it accepts. It keeps the question of width, since rules 3 and 4 of assignable-to hold in both directions. For example, the store of the address of a static method void M(string) to a slot of type method void *(object) is accepted under the working choice and rejected here. The store of the address of void M(object) to a slot of type method void *(string) is rejected under the working choice and accepted here. *Effect: it rejects something the working choice accepts.*
- The reversed directions, with compatible-with in place of assignable-to. Value types are then related by identity alone, so no value changes width. It too accepts some pairs that the working choice rejects and rejects others. The two stores of the first reading's example come out here as they do there. The store of the address of a static method void M(int32) to a slot of type method void *(unsigned int32), which the working choice accepts, is rejected. *Effect: it rejects something the working choice accepts.*
- The two signatures are identical apart from the HASTHIS and EXPLICITTHIS flags, as the Correctness paragraph of calli says. The store of the address of a static method void M(int32) to a slot of type method void *(unsigned int32), which the working choice accepts, is then rejected. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`stloc.verifiable`](rules/stloc.md#stloc.verifiable), [`starg.correct`](rules/starg.md#starg.correct), [`starg.verifiable`](rules/starg.md#starg.verifiable), [`box.assignable`](rules/box.md#box.assignable), [`initobj.assignable`](rules/initobj.md#initobj.assignable), [`stfld.correct`](rules/stfld.md#stfld.correct), [`stfld.verifiable`](rules/stfld.md#stfld.verifiable), [`ldobj.assignable`](rules/ldobj.md#ldobj.assignable), [`stind.correct`](rules/stind.md#stind.correct), [`newobj.signature`](rules/newobj.md#newobj.signature), [`newobj.correct`](rules/newobj.md#newobj.correct), [`newobj.verifiable`](rules/newobj.md#newobj.verifiable), [`stelem.compatible`](rules/stelem.md#stelem.compatible), [`ret.verifiable`](rules/ret.md#ret.verifiable), [`call.calls.tailResult`](rules/call.md#call.calls.tailResult), [`call.calls.thisCorrect`](rules/call.md#call.calls.thisCorrect), [`call.calls.thisVerifiable`](rules/call.md#call.calls.thisVerifiable), [`call.calls.correct`](rules/call.md#call.calls.correct), [`call.calls.verifiable`](rules/call.md#call.calls.verifiable), [`callvirt.calls.tailResult`](rules/callvirt.md#callvirt.calls.tailResult), [`callvirt.calls.thisCorrect`](rules/callvirt.md#callvirt.calls.thisCorrect), [`callvirt.calls.thisVerifiable`](rules/callvirt.md#callvirt.calls.thisVerifiable), [`callvirt.calls.correct`](rules/callvirt.md#callvirt.calls.correct), [`callvirt.calls.verifiable`](rules/callvirt.md#callvirt.calls.verifiable), [`method-flow.merge`](judgments/method-flow.md#method-flow.merge)

**Shared definitions.** [`Types.Compatible`](definitions.md#Codicil.Types.Compatible)

## F-052

**Kind.** conflict

**About.** §II.14.6.1, the list "Delegates can only be verifiably bound to target methods where", item 1, and rules 3 and 4 of delegate-assignable-to; §I.8.7.3, rules 3 and 4, and the note after rule 5

§II.14.6.1 defines delegate-assignable-to between "A target method or delegate of type T" and "a delegate of type D", and says that a delegate can be verifiably bound to a target method only where "the signatures of the target method is delegate-assignable-to the signature of the delegate". Rule 3 asks that each parameter type of the target, "ignoring any this parameter if T is a method", be assignable-to the delegate's, and rule 4 that the delegate's return type be assignable-to the target's. These are the directions of rules 3 and 4 of method-signature compatible-with (finding F-051), with the same consequence: as printed, a target that takes a string and returns an object may be bound to a delegate that takes an object and returns a string, and a call of the delegate passes the target an object and expects a string back. The question of width in F-051 arises here in the same way, since these rules use assignable-to as well: it matters where no conversion to the target's own types is made.

**Working choice.** The relation is written as printed, like method-signature compatible-with, until the maintainer rules.

**Other readings.**

- The directions are the reverse of those printed: each parameter type of the delegate is assignable-to the target's, and the target's return type is assignable-to the delegate's. *Effect: it rejects something the working choice accepts.*
- The reversed directions, with compatible-with in place of assignable-to, so that no value changes width. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`newobj.signature`](rules/newobj.md#newobj.signature)

**Shared definitions.** [`Newobj.Each`](definitions.md#Codicil.Newobj.Each)

## F-053

**Kind.** conflict

**About.** Augments, Covariant Return Types, “I.8.7.1 Assignment compatibility for signature types”, amending §I.8.7.1; Augments, Covariant Return Types, “Covariant Return Types”; Augments, Covariant Return Types, “II.10.3.4 Impact of overrides on derived classes”; Augments, Covariant Return Types, “II.22.27”

The augments document adds a relation, covariant-return-compatible-with, between method signature types T and U. Its rule 3 asks, "For the return type P of T, and return type Q of U", that Q be compatible-with P and a reference type, or that Q be identical to P. The document uses the relation with T the overriding method and U the method it overrides: under II.22.27 it is the signature of the method body that is to be covariant-return-compatible-with that of the method declaration, and the table under II.10.3.4 says that "B::VirtualFunction would be implemented by D::VirtualFunction which is not" covariant-return-compatible-with it. The document's own example has Base::VirtualMethod returning object and Derived::VirtualMethod, which overrides it, returning string. Rule 3 as printed then asks that object be compatible-with string, which it is not. So the rule as printed rejects the document's example, and it accepts an override that returns object where the method it overrides returns string. The introduction says that the feature "allows an overriding method to have a return type that is different than the one on the method it overrides, but compatible with it".

**Working choice.** None: the library does not define covariant-return-compatible-with. It governs the overriding of methods, and none of the three type relations uses it. If it is defined, rule 3 is to be written as printed until the maintainer rules.

**Other readings.**

- Rule 3 with the two return types exchanged: P is compatible-with Q and is a reference type, or P is identical to Q. This accepts the document's examples. *Effect: it has no established effect on a verdict.*

**Ruling.** None yet.

**Clauses.** None yet. The library does not define covariant-return-compatible-with.

## F-305

**Kind.** silent

**About.** §III.1.7.1, paragraph 1, sentence 3 (“The first instruction is at the first byte (lowest address) of the instruction block.”); §I.12.4, restriction 6 (“Control is not permitted to simply “fall through” the end of a method. All paths shall terminate with one of these instructions: ret, throw, jmp, or (tail. followed by call, calli, or callvirt).”); §II.25.4.2, the table (a size of the method body, in 6 bits, which may be 0)

May the instruction block of a method be empty? No text says so. The format can encode a body of size 0, and §III.1.7.1 speaks of “the first instruction” of every block. Both authors raised this and answered alike.

**Working choice.** No: a method without an instruction is invalid. Control enters a method at its first instruction, and no text says what a method without one means. This applies convention [C-2](../conventions.md).

**Other readings.**

- An empty instruction block is allowed: there is no instruction to verify. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`method-flow.firstInstruction`](judgments/method-flow.md#method-flow.firstInstruction)

## F-306

**Kind.** silent

**About.** §I.12.4, the sentence before the list (“there are several restrictions that shall be observed”), restrictions 4, 5 and 6; §I.12.3.2.1, paragraph 2, sentence 2 (“The type state of the stack (the stack depth and types of each element on the stack) at any given point in a program shall be identical for all possible control flow paths.”); §III.1.7, paragraph 1 (“This subclause specifies the general restrictions that apply in addition to this listed for individual instructions.”); §III.1.8.1.3, paragraph 2, sentences 1 and 2 (“If they differ, the merge shall fail.”); §III.1.8.1, last paragraph (“Validity conditions are specified on a per-CIL instruction basis (see §III.3), and on the overall file format in Partition II.”)

Restrictions 4, 5 and 6 of §I.12.4, and the sentence of §I.12.3.2.1 on the type state of the stack, say “shall” and do not say whether breaking them makes a method invalid or only unverifiable. §III.1.8.1 places validity conditions in §III.3 and in the file format of Partition II, and names neither §I.12.4 nor §III.1.7. Both authors raised this and answered alike. The same question on the targets of a branch is finding F-200, and on the restrictions on fall through finding F-071.

**Working choice.** Invalid. These are restrictions on any CIL, not conditions of the verifiable subset, and the sections of §III.1.7 that name a consequence (§III.1.7.1, §III.1.7.3, §III.1.7.4) say “invalid”.

**Other readings.**

- Unverifiable, all of them or those on the stack alone: §III.1.8.1 lists the places where validity conditions are stated, and these are not among them; and of two stacks of different depths §III.1.8.1.3 says only that the merge fails. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`method-flow.insideMethod`](judgments/method-flow.md#method-flow.insideMethod), [`method-flow.pathEnds`](judgments/method-flow.md#method-flow.pathEnds), [`method-flow.emptyAfterTransfer`](judgments/method-flow.md#method-flow.emptyAfterTransfer), [`method-flow.sameDepth`](judgments/method-flow.md#method-flow.sameDepth), [`method-flow.sameKinds`](judgments/method-flow.md#method-flow.sameKinds)

**Shared definitions.** [`Method.Flow.EndsPath`](definitions.md#Codicil.Method.Flow.EndsPath), [`Method.Flow.EmptyAfterTransfer`](definitions.md#Codicil.Method.Flow.EmptyAfterTransfer), [`Method.Flow.SlotKindOf`](definitions.md#Codicil.Method.Flow.SlotKindOf)

## F-307

**Kind.** ambiguous

**About.** §II.19.3, paragraph 1 (“This specifies the type of exception object the clause is designed to handle”); §II.25.4.6, the tables of clauses, row ClassToken (“Meta data token for a type-based exception handler”); §III.1.8.1, last paragraph (validity conditions “on the overall file format in Partition II”); §I.12.4.2.1, the paragraph beginning “There are no exceptions for things like ‘MetaDataTokenNotFound.’” (“CIL verification (see Partition III) will detect this inconsistency before the instruction is executed, leading to a verification violation.”)

The class token of a catch handler names no type. Is the method invalid, or only unverifiable? The sentence of §I.12.4.2.1 is about instructions, but it calls a token that is not found a verification violation. Author 2 raised this; author 1 took the same side without a finding.

**Working choice.** Invalid: the token is part of the exception table, whose form Partition II gives, and conditions on the file format are conditions of validity.

**Other readings.**

- Only unverifiable, as §I.12.4.2.1 says of such an inconsistency. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`method-flow.catchTokenNamed`](judgments/method-flow.md#method-flow.catchTokenNamed)

**Shared definitions.** [`Method.Flow.CatchTokensNamed`](definitions.md#Codicil.Method.Flow.CatchTokensNamed)

## F-308

**Kind.** ambiguous

**About.** §I.12.4.2, paragraph 1 (“All exception objects are instances of some class (i.e., they can be boxed value types, but not pointers, unboxed value types, etc.).”); §I.12.4.2, paragraph 2, bullet 3 (“A catch handler that handles any exception of a specified class or any of its sub-classes.”); §II.19.3, paragraph 1 and the production “catch TypeReference HandlerBlock”; §I.8.9, the note after the list of explicit type definers, informative (“Array types, explicitly defined object types, and boxed types are object types. Pointer types, function pointer types, and value types are not object types.”)

What type may the class token of a catch handler name? The text speaks of “a specified class”, and says that an exception object may be a boxed value type. The two authors answered differently.

**Working choice.** Author 2's: an object type, or a value type that can be boxed, which names its boxed form; any other type makes the method invalid. An interface, a generic parameter, a pointer type, a typed reference and void are other types.

**Other readings.**

- Author 1's draft: any type at all; the kind of type is not a condition. A handler whose token names an interface is then accepted, and so is one whose token names a pointer type, which catches nothing. *Effect: it accepts something the working choice rejects.*
- An interface may be named too: the handler catches the objects whose class implements it. *Effect: it accepts something the working choice rejects.*
- A generic parameter may be named too: the handler catches the objects of the type that the parameter stands for. It would then receive the boxed form of the parameter, as it receives the boxed form of a value type (finding F-314). Author 2's clause rejects this without saying so. *Effect: it accepts something the working choice rejects.*
- Only a named class may be named: neither a value type nor an array type. *Effect: it rejects something the working choice accepts.*
- Only a type that a TypeDef or TypeRef token names, as the word TypeReference of the assembly grammar suggests: no instantiated generic class. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`method-flow.catchTypeSuits`](judgments/method-flow.md#method-flow.catchTypeSuits)

**Shared definitions.** [`Method.Flow.CatchTypesSuit`](definitions.md#Codicil.Method.Flow.CatchTypesSuit)

## F-309

**Kind.** ambiguous

**About.** §III.1.8.1.1, paragraph 2, sentences 3 and 4 (“Furthermore, verifiable methods shall have the localsinit bit set, see Partition II (Flags for Method Headers). If this bit is not set, then a CLI might throw a Verification exception at any point where a local variable is accessed, and where the assembly containing that method has not been granted SecurityPermission.SkipVerification.”), and the rationale after it, informative; §II.25.4.4, sentence 1 (“valid only for the Fat format”) and the row CorILMethod_InitLocals of the table; §II.25.4.2, the list (“No local variables are allowed”)

Which methods does the requirement of localsinit bind? A tiny header carries no flags, so a method with a tiny header cannot set the bit; such a method has no local variables. The sentence after the requirement places the consequence where a local variable is accessed, not on the method. Both authors raised this and answered alike. Whether a load in a method without the bit can be verifiable is finding F-006, and whether the bit is enough for a local variable of value type is finding F-114. Both authors of the judgment method-marks stated the condition again, with the same working choice.

**Working choice.** Every method: a method whose header does not set the bit is unverifiable, whether or not it has local variables. As both authors say, no method with a tiny header is then verifiable, since a tiny header has no flags.

**Other readings.**

- Only a method that has local variables, or that allocates from the local memory pool, is bound. *Effect: it accepts something the working choice rejects.*
- A method with a tiny header is exempt, since the bit has no place in it. *Effect: it accepts something the working choice rejects.*
- The method as a whole is not bound: only an instruction that accesses a local variable, in a method without the bit, is unverifiable. *Effect: it accepts something the working choice rejects.*
- A proof that every local variable is assigned before it is read may stand in for the bit, as the rationale says a CLI may allow. *Effect: it accepts something the working choice rejects.*
- For a local variable of value type the bit is not enough: the entry code of the method shall also call an initializer for it, as §I.12.4.1 says that verified code does. Finding F-114 has the same doubt for a load of the variable or of its address. Author 2 of the judgment method-marks records this reading, and does not take it. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`method-flow.localsInit`](judgments/method-flow.md#method-flow.localsInit)

**Shared definitions.** [`Method.Marks.Tracked`](definitions.md#Codicil.Method.Marks.Tracked)

## F-310

**Kind.** ambiguous

**About.** §III.1.7.1, the note, informative (“Only instructions can appear in the instruction stream, even if unreachable.”; “Unreachable code can appear as the result of machine-generated code and is allowed, but it shall always be in the form of properly formed instruction sequences.”); §I.12.4.2.8.1, the third note, informative (“The determination of validity with respect to fall through can be done lexically; no control-flow or data-flow analysis is required.”), and the paragraph after it (“filters and handlers cannot appear at the beginning of a method, or immediately following any instruction that can cause control flow to fall through”); §III.1.7.6, the sentence of the section (“The target of all branch instruction shall be a valid branch target”); §I.12.4.2.8.2.5, the first note, informative (“The endfilter is required even if no control-flow path reaches it.”); §III.1.8.1.1, the paragraph beginning “The verification algorithm shall simulate all possible control flow paths” (“ensure that a valid stack state exists for every reachable CIL instruction”); §I.12.4, restriction 6 (“Control is not permitted to simply “fall through” the end of a method. All paths shall terminate with one of these instructions: ret, throw, jmp, or (tail. followed by call, calli, or callvirt).”)

Does an instruction that no path reaches have to obey the conditions that can be read off the instructions and the exception table alone: on the targets of its operand, on the tail. prefix, on the end of the method, and on fall through into a handler or out of a block? Verification asks for a valid stack state “for every reachable CIL instruction”, and restriction 6 of §I.12.4 speaks of paths. But the conditions on fall through “can be done lexically”, §III.1.7.6 speaks of “all branch instruction”, and unreachable code “shall always be in the form of properly formed instruction sequences”. The two authors answered differently. That the instructions fill the block, and the conditions on the exception table, bind every method in both drafts.

**Working choice.** Author 2's: yes. The six conditions that read no frame are checked at every instruction of the method, reached or not (the tree `lexical`). A condition that reads a frame is checked only where control arrives.

**Other readings.**

- Author 1's: no. All six bind only an instruction that some path reaches. A method that ends in a ret and an unreached nop is then accepted. *Effect: it accepts something the working choice rejects.*
- The three conditions on fall through (into a filter or handler, out of a block, and off the end of the method) bind every instruction, since the text calls them lexical; the other three bind only an instruction that some path reaches. *Effect: it accepts something the working choice rejects.*
- Unreached code is simulated too, from an empty stack, and obeys every condition. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`method-flow.targetsBegin`](judgments/method-flow.md#method-flow.targetsBegin), [`method-flow.tailThenRet`](judgments/method-flow.md#method-flow.tailThenRet), [`method-flow.noTailTarget`](judgments/method-flow.md#method-flow.noTailTarget), [`method-flow.insideMethod`](judgments/method-flow.md#method-flow.insideMethod), [`method-flow.noFallIntoHandler`](judgments/method-flow.md#method-flow.noFallIntoHandler), [`method-flow.noFallOutOfBlock`](judgments/method-flow.md#method-flow.noFallOutOfBlock), [`method-flow.lexicalDone`](judgments/method-flow.md#method-flow.lexicalDone)

## F-311

**Kind.** conflict

**About.** §III.2.4, Description (“Correct CIL shall not branch to the call instruction, but it is permitted to branch to the ret.”); §III.2, paragraph 1 (“It is not valid CIL to branch to the instruction following the prefix, but the prefix itself is a valid branch target.”); §III.1.7.1, the paragraph beginning “Instruction prefixes extend the length” (“begins at the first byte of the first instruction prefix”)

§III.2 makes a prefix a valid branch target; §III.2.4 says that correct CIL shall not branch to a call after tail. May control be transferred to the tail. prefix of a call, and does “branch” cover leave? Both authors raised this and answered alike.

**Working choice.** No, and yes: §III.2.4 is the particular rule. No instruction whose operand names targets (a branch, a conditional branch, a switch or a leave) may name an instruction that carries the tail. prefix. The ret after the call may be a target.

**Other readings.**

- §III.2 governs: the prefix is a valid target, and §III.2.4 forbids only a branch to the opcode of the call after the prefix, where no instruction begins. *Effect: it accepts something the working choice rejects.*
- “Branch” does not cover leave: a leave may name a tail. call. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`method-flow.noTailTarget`](judgments/method-flow.md#method-flow.noTailTarget)

## F-312

**Kind.** conflict

**About.** §I.12.4, restriction 6 (“Control is not permitted to simply “fall through” the end of a method. All paths shall terminate with one of these instructions: ret, throw, jmp, or (tail. followed by call, calli, or callvirt).”); §I.12.4.2.8.1, the second note, informative (“only unconditional branches, ret, jmp, leave(.s), endfinally, endfault, endfilter, throw, and rethrow do not”); §III.3.34, Description (“After executing the endfilter instruction, control logically flows back to the CLI exception handling mechanism.”); §III.3.35, Description (“The endfinally or endfault instruction transfers control back to the CLI exception mechanism.”); §I.12.4.2.7, paragraph 3, sentence 3 (“The lexically last instruction in the filter must be endfilter.”)

Restriction 6 of §I.12.4 says that all paths shall terminate with ret, throw, jmp or a tail. call. A path through a filter ends at an endfilter, which every filter has, and a path through a finally or fault handler may end at an endfinally. Neither is in the list. Is the list complete, and must every path end? Both authors raised this and answered alike. Whether a path may end at a rethrow, which the list leaves out too, is finding F-222.

**Working choice.** The list is not complete: a path may also end at an endfilter or an endfinally, whose sections give control back to the exception mechanism, and at a rethrow, by the working choice of F-222. No other instruction ends a path. A path need not end: a loop without an exit is allowed.

**Other readings.**

- The list is complete: a method in which a path reaches an endfilter or an endfinally is invalid. *Effect: it rejects something the working choice accepts.*
- “All paths shall terminate” is a condition: a method with a loop that no path leaves is invalid. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`method-flow.pathEnds`](judgments/method-flow.md#method-flow.pathEnds)

**Shared definitions.** [`Method.Flow.EndsPath`](definitions.md#Codicil.Method.Flow.EndsPath)

## F-313

**Kind.** silent

**About.** §III.1.8.1.1, the paragraph beginning “Verification simulates” (“for conditional branches or instructions within a try block there might be more than one such address”); §II.19, paragraph 1, sentence 3 (“If an exception occurs during execution anywhere within the try block, an exception object is created that describes the problem.”); §I.12.4.2.5, paragraph 2 (“the CLI searches the array for the first protected block”) and its three bullets; §I.12.4.2.1, the paragraph on System.ExecutionEngineException (“It can be thrown by any instruction and indicates an unexpected inconsistency in the CLI.”); §III.3.34, Description (“If an exception is thrown inside the filter block, it is intercepted and a value of exception_continue_search is returned.”); §III.1.8.1.1, the paragraph beginning “The verification algorithm shall simulate all possible control flow paths” (“ensure that a valid stack state exists for every reachable CIL instruction”)

From which instructions does control arrive at which filters and handlers through the exception mechanism, and from which frame? §III.1.8.1.1 says only that an instruction within a try block may have more than one next address. Both authors raised this and answered alike but for an instruction within a filter that lies in the protected block of another entry.

**Working choice.** Every instruction that control reaches within a protected block, and not within a filter, causes an arrival from the frame before it: at the filter of every filtered entry, and at the handler of every other entry, whose protected block encloses it. It does so whether or not its section lists an exception, and whether or not an earlier entry would catch first. An instruction within a filter causes none, which is author 1's answer: an exception there is intercepted.

**Other readings.**

- Only an instruction that can throw causes such arrivals: one whose section lists an exception, or throw and rethrow. *Effect: it accepts something the working choice rejects.*
- A handler that an earlier entry with the same protected block always takes before it, as a catch of System.Object does, is not reached. *Effect: it accepts something the working choice rejects.*
- The frame after the instruction arrives as well, since an exception may be thrown once the instruction has had an effect. The stack at the handler is the same, so the reading can change a verdict only through the open component of the frame: one more component has to be combined with the one kept. *Effect: it rejects something the working choice accepts.*
- Author 2's: an instruction within a filter causes arrivals too, at the entries whose protected block encloses the filter. With the stack alone no method separates this reading from the working choice. That is argued, and not proved: a filter is reached only from its own protected block, whose instructions lie in the outer protected block as well, so the outer handler already has an arrival with the same stack. The reading can change a verdict only through the open component of the frame, which has to be combined once more. *Effect: it rejects something the working choice accepts.*
- Every filter and handler of the table is entered, even one whose protected block no path reaches. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`method-flow.entry`](judgments/method-flow.md#method-flow.entry), [`method-flow.throughExceptions`](judgments/method-flow.md#method-flow.throughExceptions)

**Shared definitions.** [`Method.Flow.ExceptionArrival`](definitions.md#Codicil.Method.Flow.ExceptionArrival), [`Method.Marks.IntoHandler`](definitions.md#Codicil.Method.Marks.IntoHandler)

## F-314

**Kind.** ambiguous

**About.** §I.12.4.2, paragraph 1 (“All exception objects are instances of some class (i.e., they can be boxed value types, but not pointers, unboxed value types, etc.).”); §I.12.4.2.5, “Some things to notice”, bullets 2 and 3 (“any intermediate results on the evaluation stack at the time the exception was thrown are lost”; “An exception object describing the exception is automatically created by the CLI and pushed onto the evaluation stack as the first item upon entry of a filter or catch clause.”); §II.19.3, paragraph 1 (“This specifies the type of exception object the clause is designed to handle”)

With what type on the stack is a catch handler entered? The text says that an exception object is pushed, and not which type verification gives it. Where the class token names a value type, the object is that value boxed. Both authors raised the question; they answered differently for a value type.

**Working choice.** One slot. Where the token names a value type that can be boxed, it holds the boxed form of that type, which is author 2's answer: an exception object cannot be an unboxed value type (§I.12.4.2). Otherwise it holds the type that the token names.

**Other readings.**

- Author 1's draft: the type that the token names, unboxed where it is a value type. The reading rejects some handlers that the working choice accepts, and accepts some that it rejects. A handler for int32 that throws the object it is given is accepted under the working choice and invalid here, where the operand of throw is an int32. A handler that stores what it is given in a local variable of type int32 is rejected under the working choice and accepted here. *Effect: it rejects something the working choice accepts.*
- System.Object, whatever the token names, the type of the object not being known before it is caught. A handler that uses the object as the class it names is then rejected. The reading also accepts a handler that the working choice rejects: one in which the object meets, on another path, a value of an interface type that the class does not implement. With System.Object the two merge, and with the class they do not. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`method-flow.throughExceptions`](judgments/method-flow.md#method-flow.throughExceptions)

**Shared definitions.** [`Method.Flow.CaughtAs`](definitions.md#Codicil.Method.Flow.CaughtAs)

## F-315

**Kind.** ambiguous

**About.** §I.12.4.2.5, “Some things to notice”, bullets 2 and 3 (“any intermediate results on the evaluation stack at the time the exception was thrown are lost”; “An exception object describing the exception is automatically created by the CLI and pushed onto the evaluation stack as the first item upon entry of a filter or catch clause.”); §I.12.4.2, paragraph 1 (“All exception objects are instances of some class (i.e., they can be boxed value types, but not pointers, unboxed value types, etc.).”); §II.19.4, the example, informative (“pop exception object” in the filter, “pop the exception object” in the handler)

With what stack are a filter and a filtered handler entered? The text says that an exception object is pushed on entry of “a filter or catch clause”. It does not say which type the object has, and does not name the filtered handler. Both authors raised this and answered alike.

**Working choice.** Each with one slot that holds System.Object, the class of which every exception object is an instance. The filtered handler has it too, as in the example of §II.19.4, whose handler pops the object.

**Other readings.**

- A filtered handler is entered with an empty stack: the text names only a filter and a catch clause, and the example is informative. The reading rejects a handler that begins with a pop, which the working choice accepts. It accepts one that begins with ldnull and throw in a method whose maximum stack is 1, which the working choice rejects. *Effect: it rejects something the working choice accepts.*
- The object has a more exact type, such as System.Exception, at a filter, at a filtered handler, or at both. The reading accepts a handler that uses the object as that class, which the working choice rejects. It rejects a handler in which the object meets, on another path, a value of an interface type that the class does not implement: with System.Object the two merge, and with the class they do not. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`method-flow.throughExceptions`](judgments/method-flow.md#method-flow.throughExceptions), [`method-flow.fromEndfilter`](judgments/method-flow.md#method-flow.fromEndfilter), [`method-marks.marksInHandler`](judgments/method-marks.md#method-marks.marksInHandler)

**Shared definitions.** [`Method.Flow.CaughtAs`](definitions.md#Codicil.Method.Flow.CaughtAs), [`Method.Flow.FilteredArrival`](definitions.md#Codicil.Method.Flow.FilteredArrival), [`Method.Marks.IntoHandler`](definitions.md#Codicil.Method.Marks.IntoHandler)

## F-316

**Kind.** silent

**About.** §I.12.4.2.5, “Some things to notice”, bullets 2 and 3 (“any intermediate results on the evaluation stack at the time the exception was thrown are lost”; “An exception object describing the exception is automatically created by the CLI and pushed onto the evaluation stack as the first item upon entry of a filter or catch clause.”); §III.3.46, Description (“The leave instruction empties the evaluation stack and ensures that the appropriate surrounding finally blocks are executed.”); §III.3.35, Description, last sentence (“endfinally empties the evaluation stack as a side-effect.”)

With what stack is a finally or a fault handler entered? The sentence on the exception object names a filter and a catch clause only. Author 2 raised this; author 1 took the same side and gave no other reading.

**Working choice.** With an empty stack: what was on the stack is lost, and no text says that anything is pushed.

**Other readings.**

- A fault handler, which runs only for an exception, is entered with the exception object. The reading accepts a fault handler that begins with a pop, which the working choice rejects. It rejects a method in which control reaches a fault handler and whose maximum stack is 0, which the working choice may accept. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`method-flow.throughExceptions`](judgments/method-flow.md#method-flow.throughExceptions), [`method-flow.fromLeave`](judgments/method-flow.md#method-flow.fromLeave), [`method-marks.marksInHandler`](judgments/method-marks.md#method-marks.marksInHandler)

**Shared definitions.** [`Method.Flow.CaughtAs`](definitions.md#Codicil.Method.Flow.CaughtAs), [`Method.Flow.FinallyArrival`](definitions.md#Codicil.Method.Flow.FinallyArrival), [`Method.Marks.IntoHandler`](definitions.md#Codicil.Method.Marks.IntoHandler)

## F-317

**Kind.** silent

**About.** §III.3.34, Description (“exception_execute_handler (1) to start the second phase of exception handling where finally blocks are run until the handler associated with this filter clause is located. Then the handler is executed.”); §I.12.4.2.7, paragraph 2, bullet 3 (“A filtered handler is the code that runs if the filter evaluates to true.”); §III.1.8.1.1, the paragraph beginning “The verification algorithm shall simulate” (“does not take advantage of any data values during its simulation”)

From where does control arrive at a filtered handler? Its filter is entered when an exception occurs in the protected block, and the handler runs after the filter has ended with endfilter. Both authors raised this and answered alike.

**Working choice.** From the endfilter of its filter, whatever value the endfilter takes, with the component of the frame before the endfilter. Where no path reaches the endfilter, the handler is not reached.

**Other readings.**

- Also from each instruction of the protected block, as a catch handler is: the handler is then checked even where the filter always throws. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`method-flow.throughExceptions`](judgments/method-flow.md#method-flow.throughExceptions), [`method-flow.fromEndfilter`](judgments/method-flow.md#method-flow.fromEndfilter)

**Shared definitions.** [`Method.Flow.ExceptionArrival`](definitions.md#Codicil.Method.Flow.ExceptionArrival), [`Method.Flow.FilteredArrival`](definitions.md#Codicil.Method.Flow.FilteredArrival), [`Method.Marks.IntoHandler`](definitions.md#Codicil.Method.Marks.IntoHandler)

## F-318

**Kind.** silent

**About.** §I.12.4.2.6, bullet 2 (“Leave a protected block and execute the appropriate finally clauses within a method, without throwing an exception.”); §III.3.46, Description (“The leave instruction empties the evaluation stack and ensures that the appropriate surrounding finally blocks are executed.”); §III.3.35, Description (“This then searches for the next finally clause in the chain, if the protected block was exited with a leave instruction. If the protected block was exited with an exception, the CLI will search for the next finally or fault, or enter the exception handler chosen during the first pass of exception handling.”)

Which arrivals do a leave and an endfinally cause beyond what their rules give? The rule of a leave gives its target. The finally handlers that it runs, and the place where an endfinally passes control, are left to the exception mechanism. Both authors raised this. Author 1's draft has an arrival from a leave at each finally handler that it runs; author 2's has none.

**Working choice.** A leave causes an arrival at the handler of every finally entry whose protected block encloses the leave and not its target, with an empty stack, from the frame that the leave gives its target. That is author 1's answer. It also arrives at its target directly. An endfinally causes no arrival of its own: the places where it passes control are reached by the arrivals that the leave and the instructions of the protected blocks cause. Where it lies in a protected block itself, it causes the arrivals of finding F-313, as every instruction there does.

**Other readings.**

- Author 2's: a leave causes no arrival at a finally handler, which is reached only as it is for an exception, from the instructions of its protected block. With the stack alone no method separates this reading from the working choice. That is argued, and not proved: the leave lies in the protected block, so the handler has an arrival with an empty stack in any case. The reading can change a verdict only through the open component of the frame: there is one arrival less to combine. *Effect: it accepts something the working choice rejects.*
- An endfinally also causes arrivals, from its own frame, at each place where the mechanism may pass control. As for the first reading, this can change a verdict only through the open component of the frame. With what the judgment method-marks keeps, it does change a verdict: in a constructor, `.try { ldarg.0; call B::.ctor; leave L } finally { endfinally } L: ret` is accepted under the working choice, and under this reading the endfinally brings to L a frame in which a constructor is still owed, so that the ret is refused. *Effect: it rejects something the working choice accepts.*
- The target of a leave is reached only if each finally handler between can complete: code after a finally handler that always throws is not reached, and is not checked. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`method-flow.fromLeave`](judgments/method-flow.md#method-flow.fromLeave), [`method-flow.arrivals`](judgments/method-flow.md#method-flow.arrivals)

**Shared definitions.** [`Method.Flow.FinallyArrival`](definitions.md#Codicil.Method.Flow.FinallyArrival), [`Method.Flow.ArrivesFrom`](definitions.md#Codicil.Method.Flow.ArrivesFrom), [`Method.Marks.IntoHandler`](definitions.md#Codicil.Method.Marks.IntoHandler)

## F-319

**Kind.** ambiguous

**About.** §I.12.4.2.5, “Some things to notice”, bullet 4 (“Execution cannot be resumed at the location of the exception, except with a filter handler.”); §III.3.34, Description, the list of the two values and the sentence after it

The bullet of §I.12.4.2.5 says that with a filter handler execution can be resumed where the exception occurred. Does an endfilter cause an arrival there? Author 2 raised this; author 1 found the sentence to have no consequence for the trees.

**Working choice.** No. Neither value that §III.3.34 gives an endfilter resumes execution: one continues the search, the other runs the handler.

**Other readings.**

- An endfilter also causes an arrival at each instruction of the protected block, with an empty stack: an instruction that needs an operand then has none. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`method-flow.fromEndfilter`](judgments/method-flow.md#method-flow.fromEndfilter)

**Shared definitions.** [`Method.Flow.FilteredArrival`](definitions.md#Codicil.Method.Flow.FilteredArrival)

## F-320

**Kind.** ambiguous

**About.** §I.12.4.2.5, paragraph 2, the three bullets (“Protects a region including the current instruction pointer and”; “Is a catch handler block and”; “Whose filter wishes to handle the exception”); §I.12.4.2, paragraph 2 (the four kinds of handlers)

The search looks for an entry that is a catch handler block and whose filter wishes to handle the exception. Must one entry be both a catch handler and filtered? Author 2 raised this; author 1 took the same side without a finding.

**Working choice.** No: a catch handler is chosen by the type that its token names, and a filtered handler by its filter. Each is entered on its own condition.

**Other readings.**

- Both bullets hold of one entry. No entry of the table is both a catch entry and a filtered entry, so the search then chooses no entry, and neither kind of handler is checked. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`method-flow.throughExceptions`](judgments/method-flow.md#method-flow.throughExceptions)

**Shared definitions.** [`Method.Flow.ExceptionArrival`](definitions.md#Codicil.Method.Flow.ExceptionArrival)

## F-321

**Kind.** ambiguous

**About.** §III.1.7.4, paragraph 1 (“A method that specifies a maximum number of items less than the amount required by a static analysis of the method (using a traditional control flow graph without analysis of the data) is invalid (hence also unverifiable)”), and the note, informative (“the number of items that shall be tracked by an analysis tool”)

Which static analysis gives “the amount required”? The text names “a traditional control flow graph” and no more: not whether instructions that no path reaches count, nor whether the edges into handlers, and the exception object at their entry, are part of it. Author 1 raised this; author 2 took the same side without a finding.

**Working choice.** The depth of the stack on every arrival that the judgment makes: from the entry of the method, from each instruction to those that follow it, and through the exception mechanism, with the exception object at the entry of a catch handler, a filter or a filtered handler. An instruction that no arrival reaches does not count.

**Other readings.**

- The graph also has the instructions that no path from the entry reaches, with the depths that its edges give them. *Effect: it rejects something the working choice accepts.*
- A traditional control flow graph has no edges into handlers and filters, so the depths at their entry, and within them, do not count. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`method-flow.maxStack`](judgments/method-flow.md#method-flow.maxStack)

## F-322

**Kind.** conflict

**About.** §I.12.4, restriction 5 (“the stack shall normally be empty at the instruction following an unconditional control transfer instruction (br, br.s, ret, jmp, throw, endfilter, endfault, or endfinally). The stack shall be non-empty at such an instruction only if at some earlier location within the method there has been a forward branch to that instruction.”); §I.12.4.2.5, “Some things to notice”, bullets 2 and 3 (“any intermediate results on the evaluation stack at the time the exception was thrown are lost”; “An exception object describing the exception is automatically created by the CLI and pushed onto the evaluation stack as the first item upon entry of a filter or catch clause.”); §I.12.4.2.7, paragraph 3, sentences 2 and 3 (the handler begins where the filter ends, and the last instruction of the filter is endfilter); §III.1.7.5, the note, informative, in the section that the augments document deletes (“because X marks the start of an exception handler, etc.”)

Does restriction 5 of §I.12.4 bind the first instruction of a filter or a handler? Its words make no exception. But a filtered handler always follows an endfilter, one of the instructions the restriction names, and is entered with the exception object on the stack (finding F-315). Author 2 raised this. Author 1's draft does not state the restriction.

**Working choice.** No: the first instruction of a filter or a handler is exempt, since the exception mechanism gives its stack. The support in the text is a note of §III.1.7.5, which gives the start of an exception handler as a case in which the stack is known. The augments document deletes that section.

**Other readings.**

- The restriction holds there too: every filtered handler that takes the exception object is invalid, and so is a catch handler that follows a throw or an endfinally. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`method-flow.emptyAfterTransfer`](judgments/method-flow.md#method-flow.emptyAfterTransfer)

**Shared definitions.** [`Method.Flow.EmptyAfterTransfer`](definitions.md#Codicil.Method.Flow.EmptyAfterTransfer)

## F-323

**Kind.** ambiguous

**About.** §I.12.4, restriction 5 (“the stack shall normally be empty at the instruction following an unconditional control transfer instruction (br, br.s, ret, jmp, throw, endfilter, endfault, or endfinally). The stack shall be non-empty at such an instruction only if at some earlier location within the method there has been a forward branch to that instruction.”); §I.12.4.2.8.1, the second note, informative (“only unconditional branches, ret, jmp, leave(.s), endfinally, endfault, endfilter, throw, and rethrow do not”); §III.3.46, Description, paragraph 1, sentence 1 (“The leave instruction unconditionally transfers control to target.”)

Restriction 5 of §I.12.4 lists the unconditional control transfer instructions, and names neither leave nor rethrow. Is the list complete? And what counts as the earlier “forward branch” that allows a stack that is not empty: must a path reach it, and may it be a leave? Author 2 raised this. Author 1's draft does not state the restriction.

**Working choice.** The list is complete: only the instructions it names count. Any instruction at a lower address whose operand names the instruction counts as the earlier branch, whether or not a path reaches it, a conditional branch, a switch and a leave included.

**Other readings.**

- leave and rethrow are unconditional transfers too, and the instruction after one is bound. *Effect: it rejects something the working choice accepts.*
- A leave is no branch, so an earlier leave does not count. It empties the stack, and so says nothing of a stack that is not empty. *Effect: it rejects something the working choice accepts.*
- The earlier branch counts only if a path reaches it. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`method-flow.emptyAfterTransfer`](judgments/method-flow.md#method-flow.emptyAfterTransfer)

**Shared definitions.** [`Method.Flow.EmptyAfterTransfer`](definitions.md#Codicil.Method.Flow.EmptyAfterTransfer)

## F-324

**Kind.** conflict

**About.** §I.12.3.2.1, paragraph 2, sentence 2 (“The type state of the stack (the stack depth and types of each element on the stack) at any given point in a program shall be identical for all possible control flow paths.”); §I.12.3.2.1, paragraph 3 (“the CLI only requires that values be one of”) and its list, in which int64, int32 and native int stand apart; §I.12.4, restriction 4 (“Regardless of the control flow that allows execution to arrive there, each slot on the stack shall have the same data type at any given point within the method body.”); §III.1.8.1.3, paragraphs 1 and 2 (“if S := T then U=S”; “If the merge fails, the verification algorithm shall fail.”); §I.8.7.3, rule 4 (“T has intermediate type native int and U has intermediate type int32, or vice-versa.”); §III.1.8, the paragraph beginning “Correct CIL contains a verifiable subset” (“Verification tracks the types of values in much finer detail than is required for the basic functioning of the CLI”)

Where two paths meet, §I.12.3.2.1 asks that the type state of the stack be identical, and restriction 4 of §I.12.4 that each slot have the same data type. §III.1.8.1.3 merges two stack states whose slot types differ, and says only that if the merge fails the verification algorithm fails. What is asked where paths meet, and what does a failure make the method? The two authors answered differently. They agree that a difference of depth makes the method invalid (finding F-306).

**Working choice.** Author 2's. The passages of Partition I speak of the kinds of value that the CLI tracks: int32, int64, native int, F, a managed pointer, an object reference, or a value of one value type; a typed reference and an unboxed value of one generic parameter are kinds of their own too (finding F-129). Slot by slot the two stacks have the same kinds, or the method is invalid. The slots also merge as §III.1.8.1.3 says, or the method is unverifiable, since it is the verification algorithm that fails. So an int32 that meets a native int is invalid, although the merge would join the two; an int32 that meets an int64 is invalid; and two unrelated interfaces, which have one kind, are unverifiable. The kind is that of the intermediate type, so that no two slots differ only in the storage form of one kind.

**Other readings.**

- Author 1's: depth alone is a condition of validity, and the slots are asked only to merge. The passages of Partition I say for the kinds of value what §III.1.8.1.3 makes exact for verification. An int32 may then meet a native int, and what is kept is whichever arrived first. Slots of two kinds that do not merge, such as an int32 and an int64, are then unverifiable and not invalid. *Effect: it accepts something the working choice rejects.*
- §I.12.3.2.1 to the letter: the two slots have the same type, and a merge that changes a type is not allowed. Two classes with a common base class may then not meet. *Effect: it rejects something the working choice accepts.*
- A failure of the merge makes the method invalid too, by restriction 4. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`method-flow.sameKinds`](judgments/method-flow.md#method-flow.sameKinds), [`method-flow.merge`](judgments/method-flow.md#method-flow.merge)

**Shared definitions.** [`Method.Flow.SlotKindOf`](definitions.md#Codicil.Method.Flow.SlotKindOf)

## F-325

**Kind.** ambiguous

**About.** §I.12.3.2.1, paragraph 3, the list of what the evaluation stack holds; §III.1.1, the list of basic CLI types (“without distinction as to the type pointed to”); §II.14.5, the note, informative (“The preferred usage, however, is unsigned native int, which works on both 32- and 64-bit architectures.”); §III.1.8.1.2.1, the informative table, row “Method pointer”

Which kind has a method pointer, where the kinds of two slots that meet are compared? The list of what the evaluation stack holds names no method pointer. Finding F-121 asks the same of the operand of an instruction, and answers that a method pointer is none of the six types that the operand tables are for. That answer says what an instruction may do with the value, and not whether two such values may meet. Author 2 raised this. The question does not arise in author 1's draft.

**Working choice.** Author 2's: the kind of a native int, whatever its signature. Two method pointers whose signatures do not merge, and a method pointer and a native int, then make the method unverifiable and not invalid. An unboxed value of a generic parameter has a kind of its own, one for each parameter, by the working choice of finding F-129.

**Other readings.**

- Each method signature is a kind of its own. Two method pointers whose signatures differ but merge are then invalid, and so are the pairs that the working choice makes unverifiable. *Effect: it rejects something the working choice accepts.*
- A method pointer has a kind of its own, one for all signatures: a method pointer that meets a native int is invalid and not unverifiable. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`method-flow.sameKinds`](judgments/method-flow.md#method-flow.sameKinds)

**Shared definitions.** [`Method.Flow.SlotKindOf`](definitions.md#Codicil.Method.Flow.SlotKindOf)

## F-326

**Kind.** silent

**About.** §III.1.8.1.1, the list of the ways the algorithm terminates, items 2 and 3 (“Unsuccessfully when it is not possible to compute a valid stack state for a particular CIL instruction.”; “Unsuccessfully when additional tests specified in this clause fail.”)

Where control arrives again at an instruction, the open component of the frame kept there is combined with the one that arrives (`Carry.combine`). What the component holds is not settled here, and so neither is what the text says of it. What does a failure to combine make the method? Both authors raised this and answered alike. With what the judgment method-marks keeps, the combination never fails, so the question does not arise for it.

**Working choice.** Unverifiable: the verification algorithm terminates unsuccessfully, as it does when no valid stack state can be computed.

**Other readings.**

- Invalid, for a component whose condition the text states as one of correct CIL. *Effect: it changes only the verdict of a rejection (invalid or unverifiable).*

**Ruling.** None yet.

**Clauses.** [`method-flow.combine`](judgments/method-flow.md#method-flow.combine)

## F-327

**Kind.** silent

**About.** §III.1.8.1.3, paragraph 1 (“stored to replace the existing stack state for the CIL instruction”); §III.1.8.1.1, the paragraph beginning “The verification algorithm shall simulate all possible control flow paths” (“ensure that a valid stack state exists for every reachable CIL instruction”); §III.1.8.1.1, the list of the ways the algorithm terminates, item 1 (“Successfully, when all control paths have been simulated.”)

Control arrives again at an instruction that has been checked, and the merge replaces the stored state with a different one. Is the instruction checked again with the new state, and are its arrivals made again? The text says that the merge is stored, and not what follows from it. Both authors raised this and answered alike.

**Working choice.** Yes: the instruction is checked again with the frame that is now kept, and the arrivals it then causes are made, until no kept frame changes. Otherwise a use that is allowed for the first type to arrive, and not for the type then kept, would pass. Neither author claims that following a method always ends.

**Other readings.**

- No: an instruction is checked once, with the first state that reaches it, and a later merge changes only what is stored. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** None yet. No clause cites this finding. It is about how the four trees are put together to follow a method. `Codicil/Method/Whole.lean` puts them together, by definitions and not by clauses.

## F-328

**Kind.** a law that does not hold

**About.** §III.1.8.1.1, the paragraph beginning “The verification algorithm shall simulate all possible control flow paths” (“ensure that a valid stack state exists for every reachable CIL instruction”); §III.1.8.1.3, paragraph 2, rules 1 to 4; §III.1.8.1, paragraph 2 (“The algorithm specified here creates a minimum level for all compliant implementations of the CLI”)

In which order are the paths followed, and does the order matter? The text names none. It would not matter if the merge gave one result for every order in which three states arrive. That law fails, by rules 3 and 4 of the merge. The order can decide whether the merge succeeds (`Codicil.Method.Orders.order_decides_success`), and, where two orders both succeed, which state is stored (`Codicil.Method.Orders.order_decides_result`), and so whether a later use of it is accepted. For class types, under the conditions of `Codicil.Method.classes_orders_agree`, exchanging the last two of three arrivals decides less: if the merges succeed in one order they succeed in the other, and each slot of either result is verifier-assignable-to the same slot of the other. The other orders of three arrivals are not treated. That the kinds of two slots that meet must be the same (finding F-324) does not remove the question: the types of those counterexamples are all object references, which have one kind. Both authors raised this and answered alike.

**Working choice.** A method is accepted only if following it succeeds in every order in which its arrivals can be taken. The text names no order, and says that the algorithm “creates a minimum level for all compliant implementations of the CLI”; a method that is accepted in every order is within that minimum whichever order is followed.

**Other readings.**

- A method is accepted if following it succeeds in some order. *Effect: it accepts something the working choice rejects.*
- A method is accepted if a state can be given to each instruction that control reaches such that every arrival leaves the states as they are, whatever the algorithm does: “ensure that a valid stack state exists for every reachable CIL instruction”. This accepts more where arrivals settle, in the sense of `Codicil.Method.Settles`: an arrival that has been taken in changes nothing if it comes again, and still changes nothing after another arrival has been taken in. Following a method that succeeds then leaves such states (`Codicil.Method.runs_stable`). The arrivals of this judgment settle under the conditions of `Codicil.Method.Whole.steps_settle`; for the open component of a frame that is a condition on what it holds, and what the judgment method-marks keeps meets it (`Codicil.Method.Marks.carry_settles`). Where arrivals do not settle, a method can be followed in every order and have no such states. *Effect: it accepts something the working choice rejects.*
- The order is a fixed one, such as the lowest address first. The text gives none. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** None yet. No clause cites this finding. It is about how the four trees are put together to follow a method. `Codicil/Method/Whole.lean` puts them together, by definitions and not by clauses.

## F-329

**Kind.** ambiguous

**About.** §III.1.8.1.4, paragraph 2, sentence 1 (“An object constructor shall not return unless a constructor for the base class or a different construct for the object’s class has been called on the newly constructed object.”; “construct” is so printed); §III.1.8.1.4, paragraph 2, sentence 2 (“The verification algorithm shall treat the this pointer as uninitialized unless the base class constructor has been called.”); §I.8.9.7, item 5 (“Unlike object types, instances of value types do not require a constructor to be called when an instance is created.”), and item 3 (“A value type does not inherit”); §I.8.9.6.6, CLS Rule 21, last sentence (“This does not apply to value types, which need not have constructors.”); §II.13.2, paragraph 1 (“value types can have both instance constructors”)

§III.1.8.1.4 speaks of “an object constructor” and of the constructor of the base class. Is an instance constructor of a value type an object constructor, so that it has to call another before it returns, and its this is uninitialized until then? The section does not say. The rules of the instructions take as given whether an uninitialized this is on the stack, and have no statement on it. Both authors raised this and answered alike.

**Working choice.** No. A value type is not an object type and does not inherit, so there is no constructor of a base class for it to call. In an instance constructor of a value type no constructor is owed, and no value counts as an uninitialized this.

**Other readings.**

- It owes one too. An instance constructor of a value type that sets its fields and returns, and calls no other constructor of the type, is then unverifiable. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`method-marks.owedAtStart`](judgments/method-marks.md#method-marks.owedAtStart)

**Shared definitions.** [`Method.Marks.AtEntry`](definitions.md#Codicil.Method.Marks.AtEntry)

## F-330

**Kind.** ambiguous

**About.** §III.3.19, Verifiability, the paragraph beginning “When using the call opcode to call a non-final virtual method” (“verification checks that the instance reference to the method being called is the result of ldarg.s 0, ldarg 0 or ldarg.0 and the caller’s body does not contain starg.s 0, starg 0 or ldarga.s 0, ldarga 0.”); §III.3.19, Verifiability, the rationale after that paragraph, informative (“in the case where the subclass methods calls one of its superclasses using the same this object reference”)

In a static method argument 0 is a parameter, and not this. Is the result of ldarg 0 there “the result of ldarg.s 0, ldarg 0 or ldarg.0” that §III.3.19 asks for? The sentence names the instruction only. The rationale speaks of the same this object reference. The two authors answered differently. That the caller need not belong to a subclass is the working choice of finding F-269.

**Working choice.** Author 2's: yes, by the letter of the sentence. What ldarg 0 pushes is its result in every method, static or not.

**Other readings.**

- Author 1's: only in a method that has a this, as the rationale describes the use. A static method with an object as its first parameter that is ldarg.0, a call of the virtual method System.Object::ToString by the call instruction, pop and ret is accepted under the working choice and unverifiable here. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`method-marks.loadsArgument0`](judgments/method-marks.md#method-marks.loadsArgument0)

**Shared definitions.** [`Method.Marks.AfterInstruction`](definitions.md#Codicil.Method.Marks.AfterInstruction), [`Method.Marks.ReceiverIsArgument0`](definitions.md#Codicil.Method.Marks.ReceiverIsArgument0)

## F-331

**Kind.** ambiguous

**About.** §III.3.19, Verifiability, the paragraph beginning “When using the call opcode to call a non-final virtual method” (“verification checks that the instance reference to the method being called is the result of ldarg.s 0, ldarg 0 or ldarg.0 and the caller’s body does not contain starg.s 0, starg 0 or ldarga.s 0, ldarga 0.”); §III.3.33, Description (“The dup instruction duplicates the top element of the stack.”); §III.3.63, Description, sentence 1 (“pops the top value off the evaluation stack and moves it into local variable number indx”); §III.3.43, Description, sentence 1 (“pushes the contents of the local variable number indx onto the evaluation stack”); §III.4.6, Description (“obj (as result) is returned unchanged while verification tracks its type as typeTok”)

Is a copy of the result of ldarg 0 still the result of ldarg 0? A copy is made by dup, or by a store to a local variable or an argument and a load from it; and isinst gives back the object that it is given. Both authors raised this and answered alike. Finding F-269 has the condition itself, and in its last other reading a this pointer known to be the caller's own in some other way.

**Working choice.** Both values that dup leaves are, where the value that it duplicates is. A value that ldloc, or ldarg of another argument, loads is not, whatever was stored there; nor is what isinst gives. Each of these is the result of another instruction. An uninitialized this is followed in the same way: both values that dup leaves would be one. The rule of dup refuses an uninitialized this (finding F-117), so that has an effect only under the other readings of F-117.

**Other readings.**

- Only the value that ldarg 0 itself pushed is its result, and a copy that dup makes is not. *Effect: it rejects something the working choice accepts.*
- The value is followed through a store and a load back as well, and through an isinst that succeeds: it is the same object. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`method-marks.copies`](judgments/method-marks.md#method-marks.copies), [`method-marks.afterInstruction`](judgments/method-marks.md#method-marks.afterInstruction)

**Shared definitions.** [`Method.Marks.AfterInstruction`](definitions.md#Codicil.Method.Marks.AfterInstruction), [`Method.Marks.ReceiverIsArgument0`](definitions.md#Codicil.Method.Marks.ReceiverIsArgument0)

## F-332

**Kind.** ambiguous

**About.** §III.1.8.1.4, paragraph 2, sentence 1 (“An object constructor shall not return unless a constructor for the base class or a different construct for the object’s class has been called on the newly constructed object.”; “construct” is so printed); §III.1.8.1.4, paragraph 2, sentence 2 (“The verification algorithm shall treat the this pointer as uninitialized unless the base class constructor has been called.”); §III.3.19, Verifiability, the paragraph beginning “The call instruction can also be used” (“to call an object’s base class constructor, or to initialize a value type location by calling an appropriate constructor, both of which are treated as special cases by verification”)

Which call ends the state in which this is uninitialized? Sentence 1 of §III.1.8.1.4 lets a constructor return once a constructor of the base class, or “a different construct for the object’s class”, has been called. Sentence 2 treats this as uninitialized “unless the base class constructor has been called”, and names no other. Do the two have one set of calls or two, and does a call of the method itself count? Both authors raised this and answered alike. That only call can do it, and callvirt cannot, is the working choice of finding F-279.

**Working choice.** One set for both: a call of a constructor of the base class, or of a constructor of the own class other than the method itself. A different constructor of the class has to call one in its turn before it returns, so that this is initialized when it has returned. A call of the method itself does not count, since the sentence says “different”. The rule of call lets such a call through (F-279: a constructor of the same class); here it earns nothing, and this is as uninitialized after it as before.

**Other readings.**

- Two sets, by the letter of sentence 2. A call of a different constructor of the class lets the method return, and this stays uninitialized for use until a constructor of the base class is called. *Effect: it rejects something the working choice accepts.*
- Only a call of a constructor of the base class counts, for return as well. *Effect: it rejects something the working choice accepts.*
- A call of the method itself counts too. A constructor whose only call is one of itself may then return. The rule of ret takes as given whether a constructor of the base class or of the class has been called, which can be read so. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`method-marks.constructs`](judgments/method-marks.md#method-marks.constructs)

**Shared definitions.** [`Method.Marks.Constructs`](definitions.md#Codicil.Method.Marks.Constructs), [`Method.Marks.ArgumentIsUninitThis`](definitions.md#Codicil.Method.Marks.ArgumentIsUninitThis)

## F-333

**Kind.** silent

**About.** §III.1.8.1.4, paragraph 2, sentence 1 (“An object constructor shall not return unless a constructor for the base class or a different construct for the object’s class has been called on the newly constructed object.”; “construct” is so printed); §III.1.8.1.3, paragraphs 1 and 2, which merge types and nothing else

The constructor has to be called “on the newly constructed object”. A slot of the stack may hold this on one path to the call and another object on another. Does a call on it count? The text does not say. Both authors answered alike; neither has a finding on it alone.

**Working choice.** No. A call counts only where its this pointer is the result of ldarg 0 on every path to it. While a constructor is owed, argument 0 holds the newly constructed object, since the rules of starg and ldarga refuse to change it (findings F-108 and F-104). Any other call is not refused for that: it earns nothing (finding F-290).

**Other readings.**

- It counts where the pointer is this on some path. Take a constructor with two paths to one call of the base constructor: on the first it has called that constructor on this already, and the slot holds an argument; on the second it has called none, and the slot holds this. Each path alone may return after the call. Under the working choice the call earns nothing where the paths have met, and the ret after it is refused; under this reading the method is accepted. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`method-marks.constructs`](judgments/method-marks.md#method-marks.constructs)

**Shared definitions.** [`Method.Marks.Constructs`](definitions.md#Codicil.Method.Marks.Constructs)

## F-334

**Kind.** silent

**About.** §III.1.8.1.4, paragraph 2, sentence 1 (“An object constructor shall not return unless a constructor for the base class or a different construct for the object’s class has been called on the newly constructed object.”; “construct” is so printed); §III.1.8.1.4, paragraph 2, sentence 2 (“The verification algorithm shall treat the this pointer as uninitialized unless the base class constructor has been called.”); §III.1.8.1.4, the note, informative (“If the constructor generates an exception the this pointer in the corresponding catch block is still uninitialized.”); §III.1.8.1.3, paragraph 1 (“it shall merge the simulated stack state with any existing stack state at the next CIL instruction in the flow”); §I.8.9.6.6, CLS Rule 22 (“an object shall not be initialized twice”)

A path on which a constructor has been called on this meets one on which none has. this is then uninitialized on some path (finding F-335). Can a call that comes after the meeting end that state? On the path that had constructed this, the constructor then runs a second time. The two authors answered differently. The case is not rare in a protected block that calls the constructor: every instruction of the block arrives at its handler (finding F-313), those before the call with this uninitialized and those after it, such as the leave, with this initialized.

**Working choice.** Author 1's: yes. After the call a constructor has been called on every path, which is what sentence 1 of §III.1.8.1.4 asks. That one runs twice is allowed by the working choice of finding F-290; the rule against it in §I.8.9.6.6 is a CLS rule.

**Other readings.**

- Author 2's draft: no. After such a meeting argument 0 is not certainly the uninitialized object, so no later call counts. A constructor that calls the base constructor on one path only, and again where the paths have met, is then unverifiable at its ret; and so is one that calls it in a protected block and again in the catch handler. Author 2's notes foresee such a rejection. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`method-marks.constructs`](judgments/method-marks.md#method-marks.constructs)

**Shared definitions.** [`Method.Marks.Constructs`](definitions.md#Codicil.Method.Marks.Constructs)

## F-335

**Kind.** silent

**About.** §III.1.8.1.3, paragraph 1 (“it shall merge the simulated stack state with any existing stack state at the next CIL instruction in the flow”); §III.1.8.1.3, paragraph 2 (“If they match, then the overall merge shall be computed by merging the states slot-by-slot as follows.”) and rules 1 to 4, which are about types; §III.1.8.1.4, paragraph 2, sentence 2 (“The verification algorithm shall treat the this pointer as uninitialized unless the base class constructor has been called.”); §III.1.8.1.4, paragraph 2, sentence 3 (“No operations can be performed on an uninitialized this except for storing into and loading from the object’s fields.”); §III.3.19, Verifiability, the paragraph beginning “When using the call opcode to call a non-final virtual method” (“verification checks that the instance reference to the method being called is the result of ldarg.s 0, ldarg 0 or ldarg.0 and the caller’s body does not contain starg.s 0, starg 0 or ldarga.s 0, ldarga 0.”)

§III.1.8.1.3 merges the types of two stack states, and says nothing of anything else that is kept. What is kept where two paths meet that differ in whether a constructor is owed, or in whether a slot holds an uninitialized this or the result of ldarg 0? Both authors raised this and answered alike.

**Working choice.** What can go wrong is kept if it holds on either path: that a constructor is owed, and that a slot holds an uninitialized this. What is guaranteed is kept only if it holds on both: that a slot is the result of ldarg 0. The meeting never fails. So the clause `combine` of the judgment on control flow never fails for this component, and finding F-326, on what such a failure makes the method, has no effect.

**Other readings.**

- The meeting fails where the two paths differ, as the merge of two stacks fails where their types do not merge. *Effect: it rejects something the working choice accepts.*
- A slot that is the result of ldarg 0 on some path counts as such for §III.3.19. *Effect: it accepts something the working choice rejects.*
- What holds on each path is kept apart, and each is checked. One call may then construct this on the only path that still owes a constructor, where on the other path the same slot holds another object. *Effect: it accepts something the working choice rejects.*
- One of the two is kept, and the other is dropped. A use that is wrong on the path that was dropped then passes. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`method-marks.owedAfterMeeting`](judgments/method-marks.md#method-marks.owedAfterMeeting), [`method-marks.marksAfterMeeting`](judgments/method-marks.md#method-marks.marksAfterMeeting), [`method-marks.keep`](judgments/method-marks.md#method-marks.keep)

**Shared definitions.** [`Method.Marks.Combined`](definitions.md#Codicil.Method.Marks.Combined), [`Method.Marks.ReceiverIsArgument0`](definitions.md#Codicil.Method.Marks.ReceiverIsArgument0)

## F-336

**Kind.** silent

**About.** §III.1.8.1.3, paragraph 1 (“it shall merge the simulated stack state with any existing stack state at the next CIL instruction in the flow”); §III.1.8.1.3, paragraph 2 (“If they match, then the overall merge shall be computed by merging the states slot-by-slot as follows.”) and rules 1 to 4, which are about types; §III.1.8.1.4, paragraph 2, sentence 2 (“The verification algorithm shall treat the this pointer as uninitialized unless the base class constructor has been called.”); §III.1.8.1.4, paragraph 2, sentence 3 (“No operations can be performed on an uninitialized this except for storing into and loading from the object’s fields.”)

On one path a constructor has been called on this, and this has then been loaded; on the other none has been called, and the same slot holds another value. Where the two meet, a constructor is owed on some path, and the slot is this on some path, but not on the same one. Is the slot an uninitialized this? The two authors' drafts answered differently, and neither records the question.

**Working choice.** Author 2's draft: no. A value is restricted only for what it is on one and the same path. That a slot holds an uninitialized this is kept for the slot, from the load on, and is cleared on a path when a constructor is called there.

**Other readings.**

- Author 1's draft: yes. One flag is kept for the path, and a slot that is this on some path is restricted wherever a constructor is owed on some path. A constructor that on one path calls the base constructor and loads this, on the other loads null, stores the slot in a local variable where the paths meet, and then throws, is accepted under the working choice and unverifiable here. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** [`method-marks.marksAfterMeeting`](judgments/method-marks.md#method-marks.marksAfterMeeting)

**Shared definitions.** [`Method.Marks.Tracked`](definitions.md#Codicil.Method.Marks.Tracked), [`Method.Marks.Combined`](definitions.md#Codicil.Method.Marks.Combined), [`Method.Marks.ArgumentIsUninitThis`](definitions.md#Codicil.Method.Marks.ArgumentIsUninitThis)

## F-337

**Kind.** silent

**About.** §III.1.8.1.4, the note, informative (“If the constructor generates an exception the this pointer in the corresponding catch block is still uninitialized.”); §III.1.8.1.4, paragraph 2, sentence 2 (“The verification algorithm shall treat the this pointer as uninitialized unless the base class constructor has been called.”); §III.1.8.1.1, the paragraph beginning “Verification simulates” (“for conditional branches or instructions within a try block there might be more than one such address”)

Is this uninitialized where a filter or a handler is entered? The note of §III.1.8.1.4, which is informative, speaks of a catch block, after an exception from a constructor. It says nothing of a filter, a filtered handler, a finally handler or a fault handler. Both authors raised this and answered alike.

**Working choice.** For each of the five, a constructor is owed on entry exactly if it is owed in the frame from which control enters. Which frame that is, the judgment on control flow says (findings F-313, F-317 and F-318): for an exception raised by the call of the constructor it is the frame before the call, so that the catch block is as the note says.

**Other readings.**

- In an object constructor every filter and handler is entered with this uninitialized, whatever the frame from which control enters. A constructor whose handler leaves to a ret is then unverifiable even where a constructor was called before the protected block, unless the handler calls one again. The reading accepts nothing that the working choice rejects: where a constructor is owed, no condition of a rule is easier to meet. *Effect: it rejects something the working choice accepts.*
- Only a catch block can be entered with this uninitialized, since the note names no other: in a filter, a filtered handler, a finally handler and a fault handler this counts as constructed. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`method-marks.owedInHandler`](judgments/method-marks.md#method-marks.owedInHandler)

**Shared definitions.** [`Method.Marks.IntoHandler`](definitions.md#Codicil.Method.Marks.IntoHandler)

## F-338

**Kind.** ambiguous

**About.** §III.1.8.1.4, the note, informative (“If the constructor generates an exception the this pointer in the corresponding catch block is still uninitialized.”); §III.1.8.1.4, paragraph 2, sentence 1 (“An object constructor shall not return unless a constructor for the base class or a different construct for the object’s class has been called on the newly constructed object.”; “construct” is so printed); §I.12.4.2.5, “Some things to notice”, bullets 2 and 3

“If the constructor generates an exception”: is that the constructor that is called, or the one that is being verified? And does a call that ends with an exception count as a call? Author 2 raised this; author 1 took the same side within the finding on the entry of a handler.

**Working choice.** The constructor that is called. Its call counts once it has returned: an exception that the call raises leaves this uninitialized, and one that is raised after the call has returned leaves this constructed.

**Other readings.**

- The constructor being verified: after any exception within it, this is uninitialized in the catch block, even where a constructor had been called on it before. *Effect: it rejects something the working choice accepts.*
- A call counts even where it ends with an exception, except in a catch block, which is all that the note names. A method may then leave a filtered handler, and return, after a call of the constructor that failed. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** [`method-marks.owedInHandler`](judgments/method-marks.md#method-marks.owedInHandler)

**Shared definitions.** [`Method.Marks.IntoHandler`](definitions.md#Codicil.Method.Marks.IntoHandler)

## F-339

**Kind.** ambiguous

**About.** §III.3.19, Verifiability, the paragraph beginning “When using the call opcode to call a non-final virtual method” (“verification checks that the instance reference to the method being called is the result of ldarg.s 0, ldarg 0 or ldarg.0 and the caller’s body does not contain starg.s 0, starg 0 or ldarga.s 0, ldarga 0.”)

A call of a virtual method that is not final, by the call instruction, asks that “the caller’s body does not contain starg.s 0, starg 0 or ldarga.s 0, ldarga 0”. Does an instruction that no path reaches count? Both authors raised this and answered alike.

**Working choice.** Yes. The sentence speaks of what the body contains, and not of what is reached: every instruction of the method counts.

**Other readings.**

- Only an instruction that some path from the entry reaches counts. *Effect: it accepts something the working choice rejects.*

**Ruling.** None yet.

**Clauses.** None yet. No clause cites this finding. What the body contains is a function of the method (`writesArgument0` in `Codicil/Method/Marks.lean`), which the rule of call takes as given.

**Shared definitions.** [`Method.Marks.WritesArgument0`](definitions.md#Codicil.Method.Marks.WritesArgument0)

## F-340

**Kind.** ambiguous

**About.** §I.12.4.1.5.2, last paragraph (“For code to be verifiable (see §I.8.8) byref parameters shall only be passed to other methods or referenced via the appropriate stind or ldind instructions.”); §I.12.4.1.5.3, the paragraph beginning “Like a regular byref parameter” (“verification imposes the same restrictions on the use of typed reference parameters as it does on byref parameters”); §III.2.4, Correctness, sentence 2 (“In addition, no managed pointers can be passed to the method being called if they point into the stack frame that is about to be removed.”) and Verifiability (“since it does not track pointers into the current frame”); Augments, Ref Fields, “III.1.7.7 Opt-in restrictions › III.1.7.7.1 (Version 11 and above) Escaping `this` from value type instance methods”; §III.3.15, Verifiability (“the type-consistency of the stack, locals and arguments for every possible path to the destination instruction”)

Does verification keep, for a managed pointer, where it came from? Three matters would read it. A parameter that is a managed pointer or a typed reference may only be put to certain uses (findings F-111 and F-146). After tail. no pointer into the frame may be passed (finding F-274). And in a module that opts in, the this of an instance method of a value type may not escape (finding F-213, which left the question to this judgment). A fourth question has the same scope: whether “type-consistency” of the local variables and arguments, where paths meet, asks that the pointers stored in them came from the same place. Author 1 keeps nothing of it. Author 2 keeps three origins for every value, argument, local variable and other place of storage.

**Working choice.** Author 1's: nothing is kept of it. Author 2's conditions depend on a summary, given for each instruction and not checked, of how pointers flow through storage and through the methods that are called; author 2 says that an incomplete summary can miss an escape. On the call after tail. and on the escape of this, the working choices of F-274 and F-213 state no condition on where a pointer came from, and the rule on escape binds only a module that opts in. On parameters the two authors differ less. F-111 and F-146 allow the stores to arguments and local variables and the instructions on fields and objects, and so does author 2's condition. It restricts only the other uses, such as a comparison of the pointer or a branch on it: no rule restricts those for where the pointer came from, and no finding of the rules records the question. Author 2's component holds a function on an unbounded set of places, so two components cannot be compared as following a method needs. A finite table of the arguments and local variables of the method would mend that, so it is not a ground for this choice.

**Other readings.**

- Author 2's draft: for each value it is kept whether it may point into the frame, whether it may be, or be derived from, the this of a value type, and whether it may come from a parameter that is a managed pointer or a typed reference. The three are followed through copies, storage and the offsets of fields, and joined where paths meet. A pointer from such a parameter may then be copied, stored in an argument or a local variable, dropped, passed to a method, and used by the instructions that load, store or initialize what it points to or that access a field; any other use of it, such as ceq or brfalse, is unverifiable. In a module that opts in, and where no exemption of F-213 holds, a method is invalid if it returns the this of a value type or passes it to any method: every call of one instance method of a value type by another on its own this is then invalid. And a call after tail. that passes a pointer into the frame is invalid, where it is unverifiable in any case. *Effect: it rejects something the working choice accepts.*
- The same, but passing this to a method that does not keep the pointer is no escape. Author 2 records this reading. *Effect: it rejects something the working choice accepts.*
- The pointers stored in a local variable or an argument on two paths that meet shall have come from the same place, or the method is unverifiable. Author 2 records this reading, and does not take it. *Effect: it rejects something the working choice accepts.*

**Ruling.** None yet.

**Clauses.** None yet. No clause cites this finding: under the working choice the judgment keeps nothing of where a managed pointer came from, and so no clause states anything of it.

**Shared definitions.** [`Method.Marks.Tracked`](definitions.md#Codicil.Method.Marks.Tracked)

