# Differences between the drafts of the batch `calls-prefixes`

> **TL;DR:** Two authors independently wrote the rules for `call`, for `callvirt` and for the list of
> prefixes that may stand before an instruction, from the text of ECMA-335. The drafts differ in 35
> places. Three are questions on which the maintainer decided on 2026-12-22 to make no ruling until
> their cases have been observed: the type of `this` for a method of
> a value type (N), a call of an array's `Address` method (Q), and the verdict of an argument or a
> `this` of the wrong type (R). The others are settled below, by the text, by decisions already made or
> by the project's conventions. Three earlier findings (recorded
> questions on the text), F-001, F-018 and F-024, have a new working choice, which is the reading that the
> library follows meanwhile. The
> batch records thirty-one new findings, F-260 to F-290. Clauses cite all of them.

This page records how the lead compared and reconciled the two drafts of the batch `calls-prefixes`
(step 4 of the project), by the procedure in [`docs/process.md`](../process.md), section 3. The batch covers
two families of instructions, `call` and `callvirt`, and has one rule on the list of prefixes. The prefixes
are `constrained.`,
`no.`, `readonly.`, `tail.`, `unaligned.` and `volatile.`. The maintainer decides which readings to
adopt. The questions for the maintainer are in Part 1. What was checked mechanically is described after Part 9.

## How to read this page

- **The drafts.** Each of two authors, **author 1** and **author 2**, worked in a sandbox. Neither
  saw the other's draft. Before the drafts, the lead had written rules for `call`, `callvirt` and
  `constrained. callvirt`, and lines for the prefixes `volatile.` and `constrained.`, as a demonstration of
  the format. They are called **the third drafts** here, and *worked rules* elsewhere. They have no more
  weight than either author's draft, and the reconciled rules replace them.
- **How the drafts were written.** Both authors stayed within their sandboxes. The project's advisor
  audited the records of both, and found no departure from that. Author 1 reports a module that its
  instructions do not name, for the program of the
  examples. It also reports decisions in the examples that rest on classical logic as a fallback, and says that no
  example reaches the fallback. It reports two
  things as not done: the special cases of a call of a constructor, and what the state would have to carry.
  Author 2 reports
  that nothing asked for was left unfinished.
- **Kinds of difference.** A difference of *reading* is one where the two rules give different answers on
  some input: one accepts and the other rejects, or they give different types for the value pushed. A
  difference of *verdict* is one where both reject the same input, one as invalid and the other as
  unverifiable. A difference of *scope* is one where one draft states something that the other leaves
  out. A difference of *form* changes no answer. How a difference that fits two kinds is counted is said with the
  table at the end of Part 6. The 35 differences are 12 of reading, 5 of verdict, 8 of
  scope and 10 of form. The same table says where each is.
- **Findings.** Each question the text leaves open is a finding, with a number, the reading the library
  follows meanwhile (its *working choice*) and the other readings recorded for it. A *clause* is one
  condition of a rule, or one statement about it, such as `callvirt.pointer`. It cites the findings that
  it depends on. All are on [the page of findings](../generated/by-finding.md).
- **Types.** `S` is a value type, `C` a class and `I` an interface. `S&` is a managed pointer to `S`, and
  boxed `S` is the type of a boxed value of `S`. A stack is written top first.
- **Examples.** Where the page names a Lean module for an example, the example is there, and Lean's
  kernel evaluates it. An example shows what the rule computes. It does not show that the rule reads the
  standard correctly.

## The rule on the list of prefixes

An instruction and its prefixes are one instruction (§III.1.7.1). What the standard asks of the list
is stated once, in `Codicil/Groups/Prefixes.lean`, and holds for every instruction of the first slice. **Where
the lines stand,** below, says which definition puts its lines in front of their rules.

**The lines.** The rule has nineteen clauses. Eighteen of them are the lines that can stand in front of
another rule. The last gives the record.

- For each of the six prefixes, two: it stands on an instruction that it may precede, and it appears no
  more than once.
- Two different prefixes stand together only if the standard says that they can be combined. It says so
  of `unaligned.` and `volatile.`, "in either order".
- The operand of `constrained.` names a type. The flags of `no.` name at least one of the three
  checks and nothing else. The alignment is 1, 2 or 4.
- `no.` is never verifiable.
- A note says that `no.`, `unaligned.` and `volatile.` change nothing in what the instruction asks of the
  stack or leaves on it. It names what they do change when the instruction is run: a fault check that may be
  skipped, the alignment assumed, and the ordering of memory accesses.
- The last clause gives the record.

Every condition is a test of its own, so the rule reports each one that fails.

**In front of any rule.** The function `lines` puts these lines in front of the rule of any instruction.
The shape and order of the lines are the same whichever prefixes are present: a line whose prefix is absent
holds trivially. The third drafts had one shape for each set of prefixes, which would not have grown to six.

**The record.** For `call` and `callvirt` the rule gives a record: whether `tail.`, `readonly.` and
`constrained.` are there, and which type the operand of `constrained.` names. The two rules take the record
as an input. An operand that names no type is invalid. A condition that asks only whether `constrained.` is
there is still tested then, and one that reads the type is not. So `constrained. callvirt` is no family of its
own. Its conditions are clauses of `callvirt`.

**What is proved.** Two theorems hold for every list of prefixes and every rule.

- `lines_nil`: with no prefix, the lines ask nothing, and the rule behind them runs as it would alone.
- `arranged_iff`: the conditions on repetition and combination hold exactly when the list is empty, or
  has one prefix, or is `unaligned.` and `volatile.` in either order. That is the form in which
  both authors state the condition.

**Where the lines stand.** `Codicil/Instr.lean` has the rule for an instruction with its prefixes. It
puts the lines in front of the rule of every family of the first slice, and gives the record to `call`
and `callvirt`. When this batch was reconciled it did so for two operations only, `ldloc` and `leave`.

## What the two drafts agree on

- **Which prefix stands on which instruction of the slice.** `constrained.`, `readonly.` and
  `tail.` stand on `call` and `callvirt`. `unaligned.` stands on `ldind`, `stind`, `stfld` and `ldobj`, and
  `volatile.` on those and `ldsfld`. A failure is invalid.
- **`no.`, check by check.** `rangecheck` stands on `stelem`, `nullcheck` on `stfld`, `callvirt`
  and `stelem`, and `typecheck` on none of the slice (F-262, F-263).
- **A repeated prefix is invalid,** and so is any pair of different prefixes but `unaligned.` with
  `volatile.`, which may stand in either order (F-003, F-026).
- **"Should" in the section on `volatile.`** is read as "shall" (F-002).
- **The method.** A token that names no method is invalid (F-009). A method that is not accessible makes
  the call unverifiable (F-287). An instance method outside any type is invalid (F-289).
- **`call` of an abstract method is invalid** (F-017), except for a static one after
  `constrained.` (F-282).
- **`callvirt` of a static method is invalid** (F-280). Of an instance method that is not virtual it is
  accepted (F-019), and so it is of a constructor, for an object that is initialized (F-281).
- **A `native int` or an unmanaged pointer for a parameter of managed pointer type** is correct and
  unverifiable.
- **A controlled-mutability managed pointer** may be the `this` where an ordinary one may (F-270). As any
  other argument for an ordinary managed pointer it is invalid.
- **After `tail.`:** a `ret` follows; the call stands in no protected block, filter or handler of any
  kind; the call leaves nothing beneath its arguments; and the return type is assignable-to the
  caller's. Each failure is invalid. Passing a managed pointer, `this` included, is unverifiable
  (F-273). Control falls through to the `ret` (F-277).
- **After `constrained.`, before `call`,** the method is a virtual static method of an interface, and the
  type named implements it (F-282).
- **After `constrained.`, before `callvirt`,** a pointer that is not a managed pointer is invalid (F-025). A
  managed pointer to a type with another verification type is unverifiable (F-024).
- **The value pushed** is the intermediate type of the return type, and nothing for `void`.

## Part 1. Questions for the maintainer

The letters continue those of the earlier batches. **O** and **P** are not used. O is the standard's name
for an object reference, and is kept for that. P was a candidate question, on a direct `call` of an
instance method of an interface. The text settles it, and the advisor agrees. It is finding F-271, in
Part 4.

### Question N. The type of `this` for a method of a value type (finding F-268, with F-269)

**The question.** A method reference names an instance method of a value type `S`, and its signature does not state
the type of `this`. What type does the signature then give to `this`? For a method that is not virtual, the passages on that
type agree on `S&`. For a virtual one they contradict each other. A signature that states the type (an explicit
`this`) takes precedence, by §I.8.6.1.5 and §II.15.2, item 3. That is finding F-288, and no part of this
question. Whether `callvirt` may be used there at all is a separate question,
finding F-018.

**The text for boxed `S`,** where the method is virtual.

- §I.8.6.1.5, on the signature: the type of `this` is "inferred as &T, if T is a value type and the
  method definition is non-virtual", and "inferred as “boxed” T, if T is a value type and the method
  definition is virtual (this includes method definitions from an interface implemented by T)".
- §I.8.9.7, item 1, second paragraph: "Instance methods on value types receive a this pointer that is a
  managed pointer to the unboxed type whereas virtual methods (including those on interfaces implemented
  by the value type) receive an instance of the boxed type."
- §III.3.19 speaks of a call of "a non-final virtual method on an instance other than a boxed value
  type". That supposes that `call` can have a boxed one.

**The text for `S&`,** virtual or not.

- The note in §I.8.6.1.5 itself: "the this pointer in the method signature for the type’s own method
  definition is a managed pointer &T, while it is “boxed” T in the method signature associated with the
  interface’s method definition."
- §I.8.9.7, item 1, first paragraph: "When a non-static method (i.e., an instance or virtual method) is
  called on the value type, its this pointer is a managed reference to the instance".
- §I.12.1.6.2.4, which is informative: "the this pointer on a non-static method of a value type is a byref parameter of the
  value type". For an unboxed instance, `call` passes "the address of the instance", and "The metadata
  token used with the call instruction shall specify the value type itself as the class of the method."
  For a boxed instance and a method introduced on the value type: "unbox the instance and call the method
  directly using the value type as the class of the method."
- §I.12.4.1.4, item 1: "For methods on value types, the this pointer is provided as a byref parameter; that is,
  the value is a pointer (managed, &, or unmanaged, * or native int ) to the instance." This supports a signature
  that gives a byref. It does not ask that every correct value on the stack be `S&` (question R has the `native int`
  and the unmanaged pointer).
- §II.13.3: "instance and virtual methods of value types shall be coded to expect a managed pointer (see
  Partition I) to an unboxed instance of the value type." Its Table II.2 gives "managed pointer to value
  type" for `call` and for `callvirt`. Its example calls a virtual method on the address of a local: `ldloca
  x`, then `call instance string valuetype [mscorlib]System.Int32::ToString()`.
- §III.2.1, for a value type that implements the method: "ptr is passed unmodified as the ‘this’ pointer
  to a call of method implemented by thisType".
- §III.3.19, a note: "for calls to methods on value types, the this pointer is a managed pointer, not an
  instance reference". The note in §III.4.2 says that it "may be a managed pointer".

**The text against `callvirt` (F-018).** Two passages are about the use of the instruction, and not about the
type of `this`. §II.13.3, the section of Table II.2, says: "The callvirt instruction shall not be used with
unboxed value types (see Partition I), but it can be used on boxed value types." §III.2.1 says: "Normally the
callvirt instruction is not valid on value types."

**The text for both.** §II.13.3 also says: "both instance and virtual methods of a boxed or unboxed value
type can be called using the call instruction." And: "The CLI shall convert a boxed value type into a
managed pointer to the unboxed value type when a boxed value type is passed as the this pointer to a
virtual method whose implementation is provided by the unboxed value type."

**What each draft says.**

| Method of `S` | Author 1 | Author 2, `call` | Author 2, `callvirt` |
|---|---|---|---|
| not virtual | `S&` | `S&` | boxed `S` |
| virtual | boxed `S` | `S&` | boxed `S` |

Each draft makes the other form invalid. The third drafts took the type of `this` as an input. Their finding
F-018 described §I.8.6.1.5 as author 1 reads it.

**An input on which they differ.** `call` of a virtual method of `S` that is final, with `S&` on the
stack: invalid for author 1, accepted for author 2. With boxed `S`: the other way round. For the
standard's own example, author 1's rule says invalid.

**The options, and what each changes.** Each says what type the signature gives to `this` where it does not state
one.

1. **By the class that the reference names.** If it is a value type `S`, the type is `S&`, virtual or not.
   A boxed value is passed where the reference names a base class or an interface. `S&` is accepted, and so
   is the standard's example. Boxed `S` is invalid.
2. **The item of §I.8.6.1.5 as printed.** For a virtual method boxed `S` is accepted, and `S&` is
   invalid. So the standard's example is invalid.
3. **Both.** For a virtual method each passage names one permitted way. `S&` and boxed `S` are accepted.

**The text each rests on.** Option 1 rests on the second list above. Option 2 rests on the first. Option 3
rests on the two sentences of §II.13.3 last quoted.

**What follows for `ldarg 0` (F-269).** §III.3.19 has one more condition: "When using the call opcode to
call a non-final virtual method on an instance other than a boxed value type, verification checks that the
instance reference to the method being called is the result of ldarg.s 0, ldarg 0 or ldarg.0", in a body
that does not store to argument 0 or take its address. Does that bind `S&`? Taken literally it does:
`S&` is "an instance other than a boxed value type". Both drafts read it so. Then the standard's example is
unverifiable, unless the method is final, since its pointer comes from `ldloca`. The library reads the
condition as one on "the instance reference". The note in the same section says that for a value type
`this` is "not an instance reference". And §II.10.1.4 says "All value types shall be sealed", so there is
no override that the condition could protect. **On this point the library goes against both drafts.**

**Recommendation.** Option 1 (where the signature does not state the type of `this`, it gives `S&`, virtual or not),
with F-269 as the library has it. Options 1 and 2 each
accept what the
other rejects, so no convention chooses between them. Most of the passages that speak of a call are for
option 1, and §I.8.6.1.5 contradicts itself. Option 1 also agrees with the working choice of F-102, which
asks the same of argument 0 inside the method (question B of [the batch
`loads-stores`](loads-stores.md)). The advisor read the passages independently and agrees, on F-269 too.
Request [OR-038](../../observations/requests/OR-038.md) has cases that separate the options.

For `callvirt` the recommendation follows Table II.2, which gives "managed pointer to value type" in the row for
`callvirt`, for a value type "Boxed or Unboxed". The sentence that `callvirt` shall not be used with unboxed value
types stands in the same section. So the section does not say plainly what the sentence forbids: a method that
belongs to a value type, or a `this` that points to one. Question N asks only for the type that the signature gives to
`this` where it does not state one. Whether `callvirt` is permitted there is F-018. Under its working choice
the rule has no condition on that, and an answer
to N does not settle it.

**In the library meanwhile.** Option 1, for `call` and for `callvirt`. By the maintainer's decision of
2026-12-22 it stands until the cases have been observed. **For a virtual method under `callvirt` this goes against both
drafts,** which ask for boxed `S` there. Table II.2 has "managed pointer to value type" in its row for
`callvirt` as well. F-018 asks whether `callvirt` may be used on an unboxed value type at all, and records
author 2's answer as another reading. The clauses `thisCorrect` and `thisVerifiable` of both rules cite
F-268, and `call.argument0` cites F-269. Examples in `Codicil/Families/Call.lean` and `Callvirt.lean` check
the standard's example, its boxed form, and a method that is not virtual.

**Decision (2026-12-22).** No ruling. The working choice, option 1, stands until the cases of request
OR-038 have been observed. The request is approved as written.

### Question Q. A call of an array's `Address` method (finding F-023)

**The question.** Is a call of the `Address` method of an array verifiable, although it returns a managed
pointer?

**The text.**

- §III.1.8.1.2.1: "A method can be defined as returning a managed pointer, but calls upon such methods
  are not verifiable. When returning byrefs, verification is done at the return site, not at the call
  site."
- §I.8.2.1.1: "Using a managed pointer type for the return type of methods (§I.8.6.1.5) is not verifiable
  (§I.8.8)."
- §II.14.2: the method "has a return type that is a managed pointer to the array’s element type."
- §III.2.3, on `readonly.`: "This prefix can only appear only immediately preceding the ldelema
  instruction and calls to the special Address method on arrays." Its second effect: "The verifier treats
  the result of the address-of operation as a controlled-mutability managed pointer".

What the verifier does with the result of a call matters only if the call can be verifiable. So the
last sentence speaks for an exception. But it also has its full sense without an exception, for `ldelema`.

**What each draft says.** Author 1: unverifiable, with `readonly.` or without. Author 2: accepted, with
the prefix or without. The third drafts had no case for the method. Their finding F-023 followed the first
sentence of §III.1.8.1.2.1.

**An input on which they differ.** `call` of `T[,]::Address(int32, int32)`, with two `int32` indexes above
the array: unverifiable for author 1. Author 2 accepts it and pushes `T&`, or a controlled-mutability
pointer after `readonly.`.

**The options, and what each changes.**

1. No exception. The call is unverifiable, with the prefix and without.
2. The method is excepted. The call is accepted with the prefix and without.
3. The method is excepted after `readonly.` only.

F-023 has a further reading, which is not about arrays: the second sentence of §III.1.8.1.2.1 governs, and
no call is rejected for what it returns. Request [OR-010](../../observations/requests/OR-010.md) has a
case for it.

**The text each rests on.** Option 1 rests on the first sentence of §III.1.8.1.2.1, which names no
exception. Options 2 and 3 rest on §III.2.3. That section speaks of the call with the prefix. Option 2 must
extend it to the call without.

**Recommendation.** Option 1 (no exception). The general sentence is plain, and the text for the exception
does not say
that the call is verifiable. The advisor read the passages independently, finds a genuine conflict, and
agrees with the working choice. Request [OR-039](../../observations/requests/OR-039.md) has both cases.

**In the library meanwhile.** Option 1. By the maintainer's decision of 2026-12-22 it stands until the cases have been
observed. The clause `byrefReturn` of both rules cites F-023. The rules still say what the call pushes: after
`readonly.`, a controlled-mutability pointer. Under the working choice of F-032 its element stays as the
signature gives it, and author 2's draft does the same. The other readings of F-032 apply to the element the
calculation that gives the verification type of an ordinary managed pointer, and author 1's draft does that: for
`bool` the element is then `int8`. Examples in
`Codicil/Families/Call.lean` check both cases and the type
pushed.

**Decision (2026-12-22).** No ruling. The working choice, option 1, stands until the cases of request
OR-039, with those of request OR-010, have been observed. Request OR-039 is approved as written.

### Question R. The verdict of an argument or a `this` of the wrong type (finding F-001, with F-109)

**The question.** Is a call with an argument, or a `this`, of the wrong type invalid or only
unverifiable?

[The page of the batch `loads-stores`](loads-stores.md) tells of a disagreement between two working
choices: F-109, on `starg`, and F-001, on calls. It left F-001 as it was until the batch that writes
`call`, and F-109 says that the two should be ruled on together. **This question puts the pair to the
maintainer in full.**

**The text.**

- §III.3.19, Correctness: "Correct CIL ensures that the stack contains a this pointer if required and the
  correct number and type of arguments for the method being called. Unlike Verified CIL, Correct CIL also
  allows a native int to be passed as a byref (&)".
- §III.4.2, Correctness: "Correct CIL ensures that the destination method exists and the values on the
  stack correspond to the types of the parameters of the method being called. In addition to the arguments
  types allowed by Verified CIL, Correct CIL also allows a native int to be passed as a byref (&)".
- §III.3.61, Correctness, on `starg`: "In addition to the stores allowed by Verified CIL, Correct CIL also
  allows a native int to be stored as a byref (&)".
- §III.3.19 and §III.4.2 both say: "The arguments are passed as though by implicit starg (§III.3.61)
  instructions, see Implicit argument coercion §III.1.6."
- §III.1.6: "In Verified CLI the validity of implicit argument coercion, as with the starg (§III.3.61)
  instruction, is determined by the verifier-assignable-to relation (§III.1.8.1.2.3)."
- Table III.9, in the informative part of §III.1.6, compares the kinds of the two types. It marks most
  boxes that do not match as invalid, and shades the box for a `native int` passed to a byref.
- The augments document (the .NET runtime project's addendum to ECMA-335): "Implicit argument coercion as
  defined in section III.1.6 does not match with
  existing practice in CLR runtimes." It gives one example and no replacement wording.
- §I.12.4.1.4, item 1: "For methods on objects (including boxed value types), the this pointer is of type
  O (object reference)."
- §I.12.3.2.1: "When a method is called, an unmanaged pointer (type native unsigned int or *) is permitted to
  match a parameter that requires a managed pointer (type & ). The reverse, however, is not permitted".
- §III.1.1.5.1: "Unverified code can pass an unmanaged pointer to a method that expects a managed pointer."

**What each draft says.** Author 1: an argument is correct if it is verifier-assignable-to the
parameter's type, or if it is a `native int` or an unmanaged pointer and the parameter is a managed pointer.
The second is unverifiable. Any other is invalid. Author 2: a mismatch is invalid where the kinds of the
two types do not fit, and unverifiable where they do. The kinds are compared on the intermediate types of the
argument and the parameter. They are drawn from the columns of Table III.9: `int32`;
`native int`, with the unmanaged pointers and the method pointers; managed pointer; and object reference. Any other
type is a kind of its own. Two types of one kind fit. So do an `int32` and a `native int`, either way, and a
`native int` for a managed pointer, but not the reverse. The third
drafts: every mismatch is unverifiable. Each says the same of `this` as of an argument.

**Inputs on which they differ.**

| Argument | Parameter | Author 1 | Author 2 | Third drafts |
|---|---|---|---|---|
| an `int64` | `int32` | invalid | invalid | unverifiable |
| an object of an unrelated class | a class | invalid | unverifiable | unverifiable |
| a managed pointer to another type | a managed pointer | invalid | unverifiable | unverifiable |
| a `native int` | a managed pointer | unverifiable | unverifiable | unverifiable |

**The options, and what each changes.** Options 1 and 2 reject the same calls, and differ only in the
verdict. Option 3 also rejects a few calls that the others accept.

1. Invalid, but for a `native int` or an unmanaged pointer where the parameter is a managed pointer. That is correct,
   and unverifiable. The Correctness paragraphs name the `native int`. That the sentence closes the set of
   correct arguments is the reading that both authors of the batch `loads-stores` gave the sentence of
   `starg`, and the working choice of F-109. The exception of `starg` is narrower in the library: its rule
   asks for the type `native int` on the stack, where the rule for the calls asks for the kind, which an
   unmanaged pointer kept as a type of its own has too.
2. Unverifiable always. This was the working choice of F-001 until this batch.
3. Invalid where the kinds of the two types do not fit, as author 2's draft has them, and a mismatch that fits is
   unverifiable. Author 2's rule
   compares the kinds for every argument, also for one that is verifier-assignable-to its parameter. Suppose
   that the constraint of a generic parameter `T` is another generic parameter `U`. This option rejects a boxed
   `T` for a parameter of type `U` (F-040). The same holds of a constraint such as `int8`, if there may be one
   (F-031). Part 4 has the first case.

F-109 has one more reading, which F-001 does not record for the calls. By it other stores that keep the
representation of the value are correct too, and only unverifiable. An example is an object reference stored to an
argument of an unrelated class. Carried over to the calls, it would make the object of an unrelated class in the
table above unverifiable, as option 3 does, but on another ground: it does not compare kinds. So a joint decision
has to say whether that reading is taken, for the stores and for the calls.

F-001 records a fourth reading, that Table III.9 governs as printed. It rejects more: the table
marks every box for a typed reference as invalid, so that one could not be passed at all. F-112 asks the
same for `starg`.

**The text each rests on.** Option 1 rests on the words "also allows" and "In addition to", read as
completing the list of what is correct, and on the sentence on implicit `starg`. Option 2 rests on the
fact that neither paragraph says by what relation "the correct number and type" is judged. Option 3 rests on
the six types that the CLI tracks (§III.1.5) and on a table that is informative.

The passages on an unmanaged pointer name a second pair that is correct and not verifiable: an unmanaged pointer
for a managed pointer. Options 1 and 3 take the pair as they take a `native int` for a managed pointer. By
option 2 it is unverifiable like
every mismatch. The words
"The reverse, however, is not permitted" say nothing of verification. They speak against option 2, by which no
mismatch is invalid, and for options 1 and 3, by which some are. But they are about one pair, and do not say which
other mismatches are invalid.

**Recommendation.** Option 1 (invalid, but for a `native int` or an unmanaged pointer where the parameter is a managed
pointer), and that F-001 and F-109 be ruled on
together. Three parallel sentences are
then read one way. The advisor read the passages independently and agrees. A null is allowed where a
reference type is asked for. §III.1.8.1.2.1 says of such a place that "a value of null type is also
permitted". Request [OR-040](../../observations/requests/OR-040.md) has cases. Options 1 and 2
differ only in the kind of rejection, so only an implementation that tells invalid code from unverifiable code can
separate them. Option 3 differs from both also in what it accepts, in the case of the generic parameters above. The
request has no case for that.

**In the library meanwhile.** Option 1. By the maintainer's decision of 2026-12-22 it stands until the cases have been
observed. The clauses `correct` and `thisCorrect` of both rules cite F-001. Examples in
`Codicil/Families/Call.lean` and `Callvirt.lean` check an unrelated class and a `native int`. Those in
`Call.lean` also check an `int64` and an object for an `int32`.

**Decision (2026-12-22).** No ruling, on F-001 and on F-109 jointly. The working choice, option 1, stands
until the cases of request OR-040 have been observed. The request is approved as written.

## Part 2. Working choices that changed in this batch

Three findings of the worked rules have another working choice now. **The maintainer has ruled on none of
the three.** The worked rules had one author, and the drafts of two authors replace them. The advisor
agreed that the choices may change with the rules, if this page says so.

| Finding | The working choice before | The working choice now | What changes |
|---|---|---|---|
| **F-001**, a wrong argument or `this` | The call is unverifiable, always. | It is invalid, but for a `native int` or an unmanaged pointer where a managed pointer is asked for (question R). | Unverifiable becomes invalid. No call is accepted or rejected otherwise. |
| **F-018**, `callvirt` and value types | No condition about value types. `this` has the type that §I.8.6.1.5 gives: `S&` for a method that is not virtual, boxed `S` for one that is. | There is still no condition about value types. The type that the signature gives to `this`, where it does not state one, is now the question of F-268: `S&`, whether or not the method is virtual. | For a virtual method of `S`, `callvirt` with `S&` is accepted, and with boxed `S` rejected. Before, it was the other way round. |
| **F-024**, the pointer after `constrained.` | It points to the very type that the prefix names. | The two pointer types are pointer-element-compatible-with each other (§I.8.7.2): the types have the same verification type. | An `int32&` with `constrained. unsigned int32` is accepted. Before, it was unverifiable. |

For F-024 both authors answered alike, against the third draft. Two requests were written while the
earlier choices stood: [OR-007](../../observations/requests/OR-007.md) for F-018 and
[OR-009](../../observations/requests/OR-009.md) for F-024. They keep their text and the commit that they
name, and each now ends with a dated note.

## Part 3. Where the library goes against both drafts, or takes a part of each

- **A virtual method of a value type, under `callvirt` (F-268).** Both drafts ask for boxed `S`. The library
  asks for `S&` (question N).
- **The condition on `ldarg 0` and a managed pointer (F-269).** Both drafts apply it to `S&`. The library
  does not (question N).
- **An explicit `this` after `constrained.` (F-013, F-288).** The library compares the type that the prefix
  names, boxed if it can be, with the class that the method belongs to. Where the signature gives an
  explicit type for `this`, it compares with that type. Take `constrained. C callvirt` of a method of `C`
  whose explicit `this` is `C&`. Compared with the class, the call would be accepted. Both
  drafts reject it: author 1 as unverifiable, author 2 as invalid. The library compares with author 2's
  type and gives author 1's verdict, unverifiable. The condition is one of verification (§III.2.1). An
  example in `Codicil/Families/Callvirt.lean` checks it.
- **A global method under `callvirt` (F-289).** The sentence "If the target method is global (defined
  outside of any type), then the method shall be static" stands in §III.3.19 only. The library applies the
  condition to both instructions, by §II.15.2: instance methods "shall only be defined in classes or value
  types". Neither draft states the condition in its rule for `callvirt`.
- **A typed reference after `constrained.` (F-283).** Author 1 accepts it. Author 2 makes it invalid, and so
  did the library when the rules were first reconciled, under convention C-2 (a use that the
  sources do not define is invalid), by a plan that the advisor had agreed with. One of the two readers
  named below then pointed out that the sources are not silent here. A
  typed reference is a value type. §III.2.1 says that for a value type that implements the method "ptr is passed
  unmodified as the ‘this’ pointer to a call of method implemented by thisType". For a byref-like type that does
  not, the augments document adds an exception, and says that the case "can only occur when method was defined
  on System.Object or is a Default Interface Method". So C-2, which is for a use that the sources do not define, does
  not apply. What cannot be met is the condition of verification, that "a boxed thisType must be a subclass of
  the class which method belongs to": a typed reference has no boxed form (ruling R-002). **The lead therefore
  changed the working choice: the use is unverifiable.** This goes against author 2's verdict and against that
  plan. The former choice is recorded as another reading. C-2 still covers an unmanaged pointer type and a
  method pointer type. Under the working choice of F-036 neither is a reference type or a value type, so §III.2.1
  gives neither a case. They are invalid.

## Part 4. Differences that the text, a convention or an existing decision settles

### An uninitialized `this` (finding F-279)

This is not a new question. Question A of [the batch `loads-stores`](loads-stores.md) asks what may be done
with the value before the base class constructor is called. The maintainer decided on 2026-12-21 that the
working choice stands until its cases have been observed. The rules here follow it, and so take author 2's
answers.

| Input | Author 1 | Author 2, and the library |
|---|---|---|
| an uninitialized `this` as an argument | accepted | unverifiable |
| as the `this` of `call`, for a constructor of the same class or of the base class | accepted | accepted |
| as the `this` of `call`, for any other method | accepted | unverifiable |
| as the `this` of `callvirt`, for any method | accepted | unverifiable |

### The other differences of reading and of verdict

The last column names the module whose examples check the library's answer.

| Input | Author 1 | Author 2 | The library, and why | Example |
|---|---|---|---|---|
| `no.` with the flags 0, before an instruction that it may precede | unverifiable | invalid | Invalid (F-260). §III.2.2 lists the circumstances in which the prefix "can be used", each with a check. With 0 there is none. This rests on the text and on no convention. | `Prefixes.lean` |
| the same before any other instruction, such as `add` | unverifiable | invalid | Invalid (F-260): "Correct IL permits the prefix only on the instructions specified above." | `Prefixes.lean` |
| a boxed generic parameter for a parameter whose type is its constraint, itself a generic parameter | accepted | invalid | Accepted, by rule 8 of verifier-assignable-to. | `Call.lean` |
| a method that returns a typed reference or another byref-like type | accepted | unverifiable | Unverifiable (F-272). The augments document: "Byref-like types have the same restrictions as byrefs." | `Call.lean` |
| a typed reference passed after `tail.` | accepted | unverifiable | Unverifiable (F-272). §I.12.4.1.5.3: "verification imposes the same restrictions on the use of typed reference parameters as it does on byref parameters". | `Call.lean` |
| `call` of an instance method of an interface that has a body | accepted | invalid | Invalid (F-271). Table II.2 has "invalid" for it. | `Call.lean` |
| `callvirt` with `S&`, for a method of `S` that is not virtual | accepted | invalid | Accepted (F-018, F-268). | `Callvirt.lean` |
| `callvirt` of a method whose explicit `this` is `C&`, with `C&` on the stack | accepted | invalid | Accepted (F-018). The signature gives the type. | `Callvirt.lean` |
| `constrained. S callvirt` of a method of `S` that is not virtual | unverifiable | accepted | Accepted (F-013). §III.2.1 passes the pointer unmodified to a method that the type implements. | `Callvirt.lean` |
| `constrained. Nullable<T> callvirt` of a method of an interface that `T` implements | unverifiable | accepted | Accepted (F-013). §III.1.8.1.1: "if the value type is Nullable<T> (Partition I.8.2.4), a value of type “boxed” T is introduced". | `Callvirt.lean` |
| `constrained. typedref callvirt` of a method of the typed reference type | accepted | invalid | Unverifiable (F-283). A typed reference has no boxed form (ruling R-002). Part 3 says how this came about. | `Callvirt.lean` |

**`call` and interfaces (F-271).** Author 1's reading has text of its own. The augments document says:
"Interfaces are now allowed to have instance methods (both virtual and non-virtual)." It also says that its
list of changes "doesn't attempt to be an exhaustive list". But it amends neither Table II.2 nor §III.3.19.
The method can still be called with `callvirt`. The advisor read the table in the PDF and agrees. Request
[OR-041](../../observations/requests/OR-041.md) has the case.

**Two prefixes together (F-026).** Both drafts and the library give the same answers. Author 2 rests the
rejection on convention C-2, as the library does. Author 1 doubts that the convention applies: each prefix
is said to stand "immediately" before its instruction, and the word alone forbids every pair but the one
that the text allows. F-026 records the doubt.

## Part 5. What the rules do not test, and why

- **The marks and the facts about the caller are inputs.** These are: which values are an uninitialized
  `this`; whether `this` came from `ldarg 0`; whether the body stores to argument 0 or takes its address; and
  whether a `ret` follows. The judgment `method-marks`, written since, says what the first three are, and
  what the call of a constructor does to the mark. Where a whole method is followed, the rules are given
  all four ([`Codicil/Method/Joined.lean`](../../Codicil/Method/Joined.lean)).
  The rules themselves do not say what the call of a constructor does to the mark.
- **A pointer into the frame, after `tail.` (F-274).** §III.2.4 says that "no managed pointers can be passed
  to the method being called if they point into the stack frame that is about to be removed". Author 2 takes
  the fact as an input, and makes such a call invalid. The library follows author 1. The state does not say
  where a pointer points, so the call is unverifiable, as with any managed pointer, and is not told apart
  as invalid.
- **What `tail.` might ask besides (F-276).** §III.3.19 calls a call after `tail.` "a special case", and
  §III.4.2 sends the reader to §III.1.8 for "additional considerations". That section has none. The rules
  ask nothing beyond §III.2.4, and a note says so.
- **Family access (F-287).** Whether visibility and accessibility allow the call is one input. The type that
  declares the member has family access, and so has a type that inherits from it or, by the augments document,
  implements it as an interface. A nested type also has access through the type that encloses it (§I.8.5.3.4).
  For family
  access §I.8.5.3.2 asks more of verifiable code: "the reference shall be made through an item whose exact type
  supports the exact type of the referent". The input does not include that, and no clause states it. It needs the
  type that the calling method belongs to, and is left to the judgment on a whole method. It is an open point
  of both rules.
- **The call site and the definition.** Author 2 takes as an input whether the two signatures match. In the
  library that is part of what it means for the token to name a method, and the clause `method` says so.
- **The constraints of a generic method (F-286).** Author 2 makes a call invalid where the type arguments do
  not meet them. The library takes them as met, as a condition on its input.
- **The method found after `constrained.`, before `call` (F-282).** Author 2 rejects the call where that
  method is abstract. The library asks nothing of it, as author 1 does. It asks that the type named implement
  the interface, which is an input.
- **The values given to `EndInvoke` (F-285).** Which values they are is known only when the program runs.
  Only the types are compared.

## Part 6. Differences of scope and form

| | What each author did | What the library has |
|---|---|---|
| 1 | A direct `call` of a delegate's `BeginInvoke`. Author 2 makes it invalid. Author 1 leaves delegates out. | Author 2's (F-284). §II.14.6.3.1 asks for "a virtual call". |
| 2 | The method after `readonly.`. Author 1 tests in the rule on prefixes that it is the `Address` method of an array. Author 2 tests it in the rules for the calls. | Author 2's: it is a fact about the method. |
| 3 | The type that `constrained.` names. Author 1 looks it up in the rules for the calls, and author 2 in the rule on prefixes. | Author 2's. §III.2.1 states the condition on the prefix. |
| 4 | Too few values on the stack. Author 1 has one line for all the values, and a failure hides the conditions on them. Author 2 reports the types of those that are present. | One line, as in the earlier batches. |
| 5 | A missing method. Author 1 has one condition, and author 2 two, for a bad token and for a missing declaration. | One. Both are invalid. |
| 6 | An explicit `this`. Author 1 has it as the first parameter, author 2 as a fact of its own. | Author 2's. |
| 7 | The condition on `ldarg 0`. One clause in author 1's draft, two in author 2's. | One. |
| 8 | The conditions of `tail.`. Author 1 writes them once for both rules. Author 2 writes them in each. | Once. There are five. |
| 9 | What `tail.` looks at for managed pointers. Author 1 looks at the values. Author 2 looks at the values and the parameters. | The values, and an input for parameters of other byref-like types. |
| 10 | How a rule decides a relation. Author 1 asks for a way to decide it for every pair of types. Author 2 asks for one for the pairs of types of the method found. | Author 2's, as in the earlier batches. No example uses a classical step. |
| 11 | Clauses that record what is accepted. The two drafts have different ones. | Notes on delegates, `tail.`, methods that are not virtual, constructors, and the three prefixes that change nothing in what is asked of the stack or left on it. |

**Where the 35 differences are.** A difference that the page treats in two places is counted once.

| Where | Which | Reading | Verdict | Scope | Form |
|---|---|---|---|---|---|
| Question N | `call` of a virtual method; `callvirt` of a method that is not virtual (also a row of Part 4) | 2 | | | |
| Question Q | the call of `Address`; the element of the pointer pushed after `readonly.` | 2 | | | |
| Question R | an argument; a `this` | | 2 | | |
| Part 3 | an explicit `this` after `constrained.` | | 1 | | |
| Part 4, the table on an uninitialized `this` | the rows on an argument, on `call` for any other method, and on `callvirt` | | | 3 | |
| Part 4, the second table | the two rows on `no.` with the flags 0 | | 2 | | |
| the same | the other rows, without the one counted under N | 8 | | | |
| Part 4, the last paragraph | the ground for rejecting two prefixes together | | | | 1 |
| Part 5 | a pointer into the frame; the call site and the definition; the constraints of a generic method; the method found after `constrained.` | | | 4 | |
| Part 6 | row 1 | | | 1 | |
| the same | rows 2 to 7 and 9 to 11 | | | | 9 |
| **All** | **35** | **12** | **5** | **8** | **10** |

How they are counted:

- **Scope before reading and verdict.** Where one draft has a condition on a fact that the other draft's rule does not
  take as an input, the difference is of scope. It is counted so although the first may then reject what the other
  accepts, or give another verdict. The marks for an uninitialized `this` are an example. Where the other rule does
  take the facts in, and gives another answer on some input for want of the condition, the difference is of reading.
  An example is `call` of an instance method of an interface: author 1's rule reads the class of the method, and has
  no condition on it.
- **The type pushed.** The types that the two rules give for the value pushed are compared also where a rule rejects
  the call. So the element of the pointer pushed after `readonly.` is a difference of its own under question Q,
  although author 1's rule rejects every such call.
- **Form.** Rows 2 and 3 of Part 6 are counted, because the two drafts put a condition in different rules: the rule on
  the list of prefixes, or the rules for the calls. So the rules take different inputs, and a failure is reported by
  another rule. Row 8 is not counted: in both drafts the rules for the calls have these conditions, and only
  the text is written once or twice. Row 9 is counted as form although both rules are given the parameters and
  only author 2's looks at them: no answer changes. Where a parameter is a managed pointer and the value passed for
  it is not one, the value is not verifier-assignable-to the parameter, so another condition of both rules already
  rejects the call, and not more mildly.
- The points of Parts 3 and 5 on which the two drafts do not differ are not counted.

## Part 7. The findings

### Findings kept, and what changed in each

| Finding | Question | What changed |
|---|---|---|
| F-001 | Is a wrong argument, or `this`, invalid? | The working choice (Part 2), the readings and the passages. |
| F-002 | Does "should" bind, for `volatile.`? | Nothing. |
| F-003 | May a prefix be repeated? | Nothing. The clauses for the four new prefixes cite it too. |
| F-009 | Is a token that names no method invalid? | Nothing. |
| F-012 | Is the diagram of `volatile.` a condition? | It is cited now, by `prefixes.transparent`. The text that said why it was not is gone. |
| F-013 | What is "a subclass", after `constrained.`? | The summary and the choice now cover reference types, `Nullable<T>`, a method of the value type itself and an explicit `this`. Three readings were added. |
| F-017 | Is `call` of an abstract method invalid? | The summary points to F-282 for the case after `constrained.`. |
| F-018 | May `callvirt` be used on a value type? | The choice points to F-268 (Part 2). Author 2's reading was added. |
| F-019 | May `callvirt` call a method that is not virtual? | Nothing. |
| F-023 | Is a call that returns a managed pointer verifiable? | The `Address` method was added, with two readings (question Q). |
| F-024 | How exactly must the pointer match, after `constrained.`? | The choice and the other reading changed places (Part 2). |
| F-025 | Is something other than a managed pointer invalid there? | Nothing. |
| F-026 | May two prefixes stand together? | Author 1's doubt was added. The reading that accepts more now names an instruction that it accepts: `tail. constrained. call`. |

### New findings

| Finding | Question | Raised by | Cited by |
|---|---|---|---|
| F-260 | May the flags of `no.` be 0? | both | `prefixes.flags` |
| F-261 | What does an undefined flag of `no.` mean? | both | `prefixes.flags` |
| F-262 | Does each check of `no.` have its own list of instructions? | both | `prefixes.permitted.no` |
| F-263 | Is `stelem.ref` on the list for `typecheck`? | both | `prefixes.permitted.no` |
| F-264 | May `readonly.` stand on `callvirt`? | both | `prefixes.permitted.readonly` |
| F-265 | Which instructions does the duty to use `unaligned.` bind? | author 2 | `prefixes.transparent` |
| F-266 | Does `unaligned.` restrict the kind of address? | author 2 | `prefixes.transparent` |
| F-267 | Must the operand of `constrained.` name a type before `call` too? | author 2 | `prefixes.thisType` |
| F-268 | What is the type of `this` for a method of a value type? | both | `thisCorrect`, `thisVerifiable` |
| F-269 | What does the condition on `ldarg 0` bind? | author 2, in part | `call.argument0` |
| F-270 | May a controlled-mutability pointer be the `this`? | both | `thisCorrect`, `thisVerifiable` |
| F-271 | May `call` name an instance method of an interface? | author 2 | `call.interfaceCall` |
| F-272 | Do the conditions on managed pointers bind byref-like types? | both | `byrefReturn`, `tailPointers` |
| F-273 | Is `this` among the values passed after `tail.`? | both | `tailPointers` |
| F-274 | How is a pointer into the frame treated after `tail.`? | author 2; author 1 notes it as left out | `tailPointers` |
| F-275 | May a call after `tail.` stand in a fault handler? | author 1 | `tailOutside` |
| F-276 | Does `tail.` ask anything beyond its own section? | author 1 | `tailElse` |
| F-277 | Does a call after `tail.` fall through? | both | `result` |
| F-278 | May a method that returns `void` make a tail call? | author 2 | `tailResult` |
| F-279 | What may a call do with an uninitialized `this`? | author 2 | `initialized`, `call.chain`, `callvirt.notUninit` |
| F-280 | May `callvirt` name a static method? | author 1 | `callvirt.takesThis` |
| F-281 | May `callvirt` name a constructor? | author 1 | `callvirt.constructors` |
| F-282 | What does `constrained. call` ask of the method? | both, in part | `call.notAbstract`, `call.staticTarget`, `call.implementor` |
| F-283 | Which types may `constrained. callvirt` name? | author 2 | `callvirt.domain`, `callvirt.boxed` |
| F-284 | May `call` name `BeginInvoke`? | author 2 | `call.beginInvoke` |
| F-285 | Are the values given to `EndInvoke` a condition? | author 2 | `delegates` |
| F-286 | Are the constraints of a generic method a condition on the call? | author 2 | `method` |
| F-287 | What does "accessible" cover? | author 2 | `accessible` |
| F-288 | May a method have an explicit `this`? | author 2 | `method` |
| F-289 | Is a call of a global instance method invalid? | both | `global` |
| F-290 | May `call` name a constructor of an initialized object? | author 2 | `call.chain` |

A clause with no family in front stands in `call` and in `callvirt`, as `call.calls.method` and
`callvirt.calls.method`, for example. Where one author raised a question, the other's draft may still have
an answer. The finding says so. F-261, F-280 and F-283 name convention C-2. The clauses of the batch also
cite twenty findings of the shared definitions, of `ldind` and of the numeric instructions.

### Findings of other modules

- **F-109**, on `starg`. Its summary said that F-001 had the other working choice. It now says that the two
  have the same one. Its own working choice is unchanged.
- **F-033**, on what has a boxed form, on which the maintainer has ruled (R-002). Two clauses of `callvirt`
  now cite it, `boxed` and `subclass`. A typed reference after `constrained.` is the case. Under the ruled reading
  it has no boxed form. It fails `boxed`, and `subclass` has nothing to compare and holds. Under the third other
  reading of F-033 a typed reference has a boxed form. Then `boxed` holds, and `subclass` compares: it holds
  for a method of `System.Object`, and
  fails for one of an unrelated class. The first two other readings are about a class. They change nothing here, since the rule
  never forms the boxed form of a class.
- **The words "a boxed thisType", said of a reference type,** are a question of F-013 and not of F-033. F-013
  records the reading by which `constrained. callvirt` of a reference type is never verifiable.
- **F-036**, on which types are reference types, is cited by `domain` and `subclass`. Under its other reading
  pointer types are reference types too, and an unmanaged pointer type passes `domain`.
- **F-129**, on a generic parameter as an operand, is cited by `call.argument0`. One of its other readings says that
  a boxed generic parameter is no object reference. The condition on `ldarg 0` then does not bind one.
- **F-032**, on controlled-mutability pointers. The clause `result` of both rules now cites it. **This was found
  on 2026-12-22, after the batch was published,** by the check of the uncited findings at the end of the
  slice. The rule itself did not change: only the citation is new, and the effect of the two other readings,
  which was not established. This page used to say that after `readonly.` a reading may change only the name of
  the element that is pushed. It changes more. Take an array of an enumeration E over `int32`. The pointer
  pushed is to E under the working choice, and to `int32` under both other readings. `ldflda` and `stfld` reach
  the instance field of E through the first and not through the second. They reach a field that
  `System.Int32` declares through the second and not through the first. So each reading rejects some code
  that the working choice accepts and accepts some that it rejects, and is recorded as rejecting more. The
  second case supposes a field of `System.Int32` that the code may reach. The sources name none, and
  §III.1.8.1.2.2 says that the classes representing primitive types "do not expose mutators". The field of
  the examples is an instance field of the type `int32` itself, which no valid declaration has: "A struct
  shall have an acyclic finite flattening graph" (§II.13). So the examples show what the rules do with such a
  field, and not that a valid program has one. The effect recorded rests on the first case. No other
  clause cites F-032. The call is unverifiable in any case by the working choice of F-023 (question Q). Under
  that choice the readings differ only in what the field instruction after the call reports, accepted or
  invalid, in code that the call already makes unverifiable. Code that one reading accepts and another
  rejects exists only if question Q is decided for option 2 or 3. An accepted call now reports
  F-032 among the findings it rests on, whatever it pushes, since that list is made clause by clause.

## Part 8. The worked rules that are gone

**`constrained. callvirt`** had a family of its own, `constrained`. It is deleted, and its page with it. Five
clauses of `callvirt` take its place:

- `domain`: the type is one that the prefix has a meaning for.
- `boxed`: it is not a typed reference.
- `subclass`: its boxed form suits the class of the method.
- `pointer`: there is a managed pointer in the place of `this`.
- `pointsTo`: that pointer points to the type.

The examples of the worked rules in `Codicil/Instr.lean` were kept in substance or replaced, over the library's
own types. They are now in `Codicil/Instr/Examples/Prefixes.lean`. They show again that `constrained. callvirt`
accepts a stack that `callvirt` alone rejects, and that a repeated prefix and a wrong pair are invalid. **That the old and the new rules agree elsewhere is not proved.**
They do not agree everywhere: Part 2 says where the working choices differ, and Part 4 has cases that the
worked rule did not treat.

**The registry** (`Codicil/Registry.lean`) checks the whole library.

- Two of its theorems had to change their statements, because both named the definition of the old prefix
  lines. `every_prefix_clause_has_a_line` now speaks of the rule on the list of prefixes.
  `prefix_lines_well_kinded` says that any rule is well kinded with the lines in front exactly when it is
  without them. It no longer asks which prefixes are there.
- `Clause.namesNoClause` marked four identifiers of `call` that named no clause. It is now false of every
  clause. So `every_clause_listed`, whose statement is the same, now holds without an exception.

## Part 9. Slips in the drafts

These are not readings. The reconciled text corrects them.

- Author 1 makes `no.` with the flags 0 only unverifiable on every instruction, `add` included. The passage
  that it cites permits the prefix "only on the instructions specified above".
- Author 1 gives the other readings of three findings on `no.` as accepting or rejecting more. Its rule
  rejects every `no.` in any case, so each changes only a verdict.
- Author 1 forms the boxed type of a typed reference. Ruling R-002 says that there is none.
- Author 1's notes say that under one reading of F-032 a controlled-mutability pointer would be accepted for a
  parameter of managed pointer type. No rule of the library's relations gives that, under any reading.
- Author 1's notes quote §III.2 inexactly. The text is "It is not valid CIL to branch to the instruction
  following the prefix".
- Author 1's notes give §III.1.8.1.2.1 as the section of Table III.9. It is in §III.1.6.
- Author 1 quotes "but not in interfaces" from §II.15.2, and has no condition for it, no finding and no
  note.
- Author 2's test of the kinds of types rejects a boxed generic parameter that rule 8 of
  verifier-assignable-to allows. Its draft has no finding on it.
- Author 2 cites Table II.2 for the condition that the `this` of `callvirt` is an object reference. For a value
  type the table says "managed pointer to value type". Its finding explains how it reads the table, and the
  clause does not point there.

Both authors noticed a slip of the standard. §III.3.19 sends the reader to §III.2.3 for `tail.`. That is the
section on `readonly.`, and `tail.` is §III.2.4.

## What was checked mechanically

For the helper definitions of the batch that have two forms, Lean proves that the two agree. To see
whether the examples would notice a wrong rule, conditions of the rules, and helpers that a rule reads, were
changed one at a time. The library was built after each change.

| Changed in | Examples there now | Changes | Noticed by an example |
|---|---|---|---|
| the rule on the list of prefixes, `Codicil/Groups/Prefixes.lean` | 71 | 56 | 56 |
| what the calls share, `Codicil/Groups/Calls.lean` | none; those of the two families | 47 | 47 |
| `call` | 123 | 24 | 24 |
| `callvirt` | 92 | 17 | 17 |
| `Codicil/Instr.lean`, with its examples in `Codicil/Instr/Examples/` | 293 | 4 | 4 |
| **All** | **579** | **148** | **148** |

For 48 of the changes a theorem ties the helper to its second form, and would have failed first. Its proof
was set aside for the test, so that only the examples decided. Every change was undone.

The changes counted in the table are those of the first run. The examples are counted as they are now. When the
four changes to `Codicil/Instr.lean` were run it covered two operations, and it has been rewritten since. After the
two reads described below, some conditions and helpers changed. For those and the ones beside them, 41 changes were
run, some of them repeated from the first run. An example noticed each.

**What a reader can check, and what this page only reports.** The examples and the theorems are in the
repository. Building the library checks them, and the examples can be counted there. The one-at-a-time
changes and the audit of the authors' records are reported here, and the repository does not hold their
records.

**What this does not cover.** The changes do not touch the definitions that these rules take from other
modules: the types and their relations, the exception table, and the helpers of the instructions on
objects. Nor do they touch the texts, the citations and the verdicts of the clauses. Many examples
name a verdict, or what an outcome rests on, but not one for every clause. And none of this shows that a rule
reads the standard correctly.

## Two independent reads

After the reconciliation two readers, who took no part in writing the rules, read them against the standard. One
read the rule on the list of prefixes, `Codicil/Instr.lean` and the registry. The other read `call`, `callvirt` and
what they share. Five faults had been planted in each reader's copy, to see whether a wrong rule would be
noticed. Each reader found all five. The planted faults were never in the library.

The readers raised ten more points of their own. Each was checked against the text, and all ten were taken. The
main ones:

- **A verdict changed.** A typed reference after `constrained.` was invalid and is now unverifiable (F-283, Part
  3).
- **Some failures were not reported.** Where the operand of `constrained.` names no type, the rules for the calls
  went on as if there were no prefix. A `call` of a method that the prefix does not allow was then not reported as
  such. The record now keeps the prefix apart from the type. No verdict changed, since such an operand is
  invalid in any case.
- **An effect was recorded wrongly.** Author 2's reading of F-001 rejects some calls that the working choice accepts
  (question R).
- **A reading had no example that shows its effect.** One other reading of F-266, on the kind of address after
  `unaligned.`, rejects `stfld` on an object. The finding now says so.
- **Choices that a clause did not cite.** `callvirt.domain` now cites F-036, and `call.argument0` F-129.
- **An input was not described in full.** F-287 now says what "accessible" leaves out (Part 5).
- **Texts that said too much.** The rules test five conditions of `tail.`, and not six: the one on pointers into the
  frame is not stated (F-274). Two comments promised examples that were missing, and they were added.

Another reader then read the changes made after these two reads, again with five faults planted in the copy,
and found all five. It proposed four corrections of text and of records, and all four were taken. F-283 now
gives the limit
of the exception, and keeps its two questions apart. F-287 now says who has family access. F-266 no longer says of
every instruction what holds only of those that `unaligned.` may precede. And the record of the definitions behind
`call.argument0` now names F-129. No condition and no verdict changed.

## What is argued and not proved

- **The effects of the other readings.** Each finding says whether another reading accepts more, rejects more
  or changes only the verdict. The library does not define those readings, so these statements are
  argued. Some readings both accept and reject more than the working choice. By the rule in
  [`docs/rule-format.md`](../rule-format.md), section 6, they are given as rejecting more. Examples are option
  2 of question N, and author 2's reading of F-018.
- **That F-032 changes no verdict of a call,** and that only the field instructions tell the two pointers of Part 7
  apart. A `this` that is such a pointer is compared as an ordinary one, and as any other argument it is invalid.
  The types pushed are checked by examples in `Call.lean`, under the working choice and one other reading. What
  each pointer reaches is checked in `Ldflda.lean` and `Stfld.lean`. The library does not define the second
  other reading.
- **That the other readings of F-039, F-042, F-048 and F-050 change nothing here.** No clause cites these
  findings, and the text of each gives the argument. A call compares a value with a parameter type or with the
  type of `this`, by verifier-assignable-to. Neither is a controlled-mutability pointer (F-039), and rule 1 of
  that relation restores what F-048 takes away, also for a boxed type compared with itself after
  `constrained.`. After `tail.` two return types are compared by assignable-to. Either may be `void`, which is
  not one of the types that F-048 is about. F-042 changes only the name of the floating-point type pushed. F-050
  has an effect only if a declaration makes a built-in type an enumeration, and no admitted text has one.
- **What each reading of F-033 does** in `callvirt.boxed` and `callvirt.subclass`. The verdicts under the
  ruled reading are checked by examples.
- **That the drafts give the answers this page reports.** They were worked out by reading the drafts, except
  where a draft has an example for the case.
