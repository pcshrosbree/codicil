# Differences between the drafts of the batch `objects`

> **TL;DR:** Two authors independently wrote the rules for thirteen families of instructions
> on objects, fields, arrays and addresses, from the text of ECMA-335. The drafts differ in 55
> places. Four are questions on which the maintainer decided on 2026-12-22 to make no ruling until
> their cases have been observed: how wide
> an access through an address may be (G), a store to an init-only field (H), `newobj` of a
> constructor of an abstract class (J), and a delegate made by `ldftn` for a virtual method (K).
> The others are settled below, by the text, by decisions already made or by the project's
> conventions. The exceptions are findings F-160 and F-164, which are to be settled together with
> earlier findings. The library follows a working choice for each question meanwhile. The batch
> records thirty-seven new findings, F-140 to F-176, the last two found after the reconciliation.
> Clauses cite all but one of them.

This page records how the lead compared and reconciled the two drafts of the batch `objects` (step 4
of the project), by the procedure in [`docs/process.md`](../process.md), section 3. The families are
`box`, `initobj`, `isinst`, `ldflda`, `ldsfld`, `stfld`, `ldobj`, `ldind`, `stind`, `newarr`,
`newobj`, `stelem` and `ldtoken`. The batch covers two forms of `stind`, `stind.i4` and `stind.i8`,
and one form of `stelem.<type>`, `stelem.ref`. The maintainer decides which readings to adopt.

## How to read this page

- **The drafts.** Each of two authors, **author 1** and **author 2**, worked in a sandbox.
  Neither saw the other's draft. Before the drafts, the lead had written a rule for one of the
  thirteen families, `ldind`, as a demonstration of the format. It is called **the third draft**
  here. It has no more weight than either author's draft, and the reconciled rule replaces it.
- **How the drafts were written.** Both authors stayed within their sandboxes. The project's advisor
  audited the records of both, and found no departure from that. Author 1 reports no departure from its
  instructions. It reports two limits: its rules do not state the condition on an uninitialized
  `this` for the field instructions, and some cases have no example because it could not prove a
  fact they need. Author 2 reports that it used scripts of its own to generate repetitive Lean
  declarations, then edited the result and removed the scripts. It reports no other departure.
- **Kinds of difference.** A difference of *reading* is one where the two rules give
  different answers on some input: one accepts and the other rejects, or both accept and
  push different types. A difference of *verdict* is one where both reject the same input, one
  as invalid and the other as unverifiable. A difference of *scope* is one where one draft states
  something that the other leaves out. A difference of *form* changes no answer. The 55
  differences are 35 of reading, 11 of verdict, 3 of scope and 6 of form.
- **Findings.** Each question the text leaves open is a finding, with a number, the reading the
  library follows meanwhile (its *working choice*) and the other readings recorded for it. A
  *clause* is one condition of a rule, or one statement about it, such as `stind.correct`. It cites
  the findings that it depends on. All are on [the page of findings](../generated/by-finding.md).
- **The kind of a type.** An instruction that takes an address, an object reference, a count or an
  index asks for one of the six types that the CLI tracks: `int32`, `int64`, `native int`, F
  (floating point), O (an object reference) and & (a managed pointer). The *kind* of a type is the
  one of the six that it counts as. [The batch `numeric`](numeric.md), Part 3, defines it.
- **Examples.** Where the page names a Lean module for an example, the example is there, and
  Lean's kernel evaluates it. An example shows what the rule computes. It does not show that the
  rule reads the standard correctly.

## What the two drafts agree on

**The tables.** Both authors transcribed Table III.9 from the PDF, and they agree in every box.
Author 1 transcribed the complete variant tables of `ldind.<type>`, `stind.<type>` and
`stelem.<type>`, which say what type each form names. Author 2 transcribed only the forms of `ldind`
and `stind` that the batch covers. The two agree where both have a row. The lead compared all four
tables with the PDF, box by box and row by row, and found that they agree. The tables are in
`Codicil/Tables/Objects.lean`. No rule reads Table III.9, which is informative.

**The rules.** These are the main points on which the two drafts give the same answer:

- `box` and `isinst` push the boxed form of a value type or a generic parameter, and the type itself
  for a reference type (F-148). For `Nullable<T>` they push the boxed form of `T`.
- `isinst` of a type that no object can have, such as a pointer type, is invalid (F-147).
- `initobj` and `stind` through a controlled-mutability managed pointer are invalid. `ldobj`,
  `ldind`, `ldflda` and `stfld` allow one. `ldflda` then pushes an ordinary managed pointer (F-156).
- `ldflda` allows a fielddef token as well as a fieldref (F-151).
- `ldflda` of an init-only field is unverifiable, wherever the instruction stands.
- `ldflda` of a field whose type is a managed pointer is invalid (F-157). `stfld` to one is allowed
  (F-158).
- A null is accepted as the object of a field instruction, where the class is a reference type.
- A `native int`, as an address and with the other conditions met, is correct and unverifiable.
- An object reference as an address, and a count or index of the wrong kind, are invalid (F-022,
  F-149).
- `newarr` of a managed pointer type, a typed reference, `void` or a byref-like value type is
  invalid.
- `newobj` may create a vector, as the augments document says. It pushes the declaring type itself
  (F-171).
- `stelem.ref` into an array whose element type is no reference type is invalid (F-172). A boxed value
  stored into an array of `object` is unverifiable (F-174).

## Part 1. Questions for the maintainer

The letters continue those of [the batch `numeric`](numeric.md), which asks questions D and E. F
and I are not used. They were kept for two points that did not become questions for the maintainer:
F-164, which is in Part 2, and F-146, which is in Part 4.

### Question G. A load, a store or an initialization wider than the location (finding F-144, and F-027 for `ldind`)

**The question.** May an instruction name a type that is wider than the type its managed pointer
points to? An example is `stind.i4` through an `int8&`.

**The text.** The conditions are stated with two relations on types.

- §III.3.42, on `ldind`: "addr shall be a managed pointer, T&, and T shall be assignable-to
  (§I.8.7.3) the <type> in the instruction."
- §III.3.62, on `stind`, Correctness: "Correct CIL ensures that addr is a pointer to T and the type
  of val is verifier-assignable-to T." The Verifiability paragraph asks the same.
- §III.4.5, on `initobj`: "typeTok shall be assignable-to destType. If typeTok is a non-reference
  type, the definition of subtyping implies that destType and typeTok shall be equal."
- §III.4.13, on `ldobj`: "srcType shall be a assignable-to the type typeTok."
- §I.8.7.3, rule 3 of assignable-to: "T has intermediate type V, U has intermediate type W, and V is
  identical to W." `int8` and `int32` have the same intermediate type. So have `float32` and
  `float64`. Each is then assignable-to the other.

More points bear on it:

- **The section on `stind` does not relate the type of a numeric suffix to T.** Take the `int32` of
  `stind.i4`. The Correctness and Verifiability paragraphs of §III.3.62 compare the value with T, and
  do not mention that type. (Correctness has one more sentence, on `stind.ref`.) The variant table
  names the type, and the Exceptions paragraph speaks of "the argument type implied by the
  instruction suffix", for alignment. The Description says: "Type-safe operation requires that the
  stind instruction be used in a manner consistent with the type of the pointer." The library asks
  that the suffix type be assignable-to T, and an unmet condition is unverifiable (F-162).
- **`stobj` speaks for another reading of F-162.** The same Description calls the numeric forms
  "shortcuts for a stobj instruction that specifies the corresponding built-in value class". For
  `stobj`, §III.4.29 asks that the value be "verifier-assignable-to typeTok". That sentence is one
  of verification. The reading makes the like a condition of validity: the value must suit the
  suffix type as well as T, or the instruction is invalid. For that it rests on §I.12.1.1.2 too,
  which says that references "shall only be used on operations that indicate that they operate on
  reference types". Some instructions that the working choice makes unverifiable are then invalid.
- **The equality in §III.4.5 does not follow.** The text calls it an implication of subtyping. By
  rule 3 of assignable-to, as printed, two different types can be assignable-to each other.
- **`ldobj` has the same printed rule.** The two drafts did not differ on it. §III.3.42 says that the
  numeric `ldind` instructions "are shortcuts for a ldobj instruction that specifies the corresponding
  built-in value class", so the two are to be read alike.
- **What such an access does is not clear.** §III.3.62 says: "Storing into locations smaller than 4
  bytes truncates the value as it moves from the stack to memory." §I.12.1.2 has the like. If the
  location is the one that was declared, a `stind.i4` through an `int8&` writes one byte. If the
  instruction says what the location is, it writes four. §I.12.1.2 says that for `ldind` "the
  instruction itself identifies the type of the location". The rules say
  whether an instruction is allowed. They do not say how many bytes it reads or writes.

**What each draft says.** For `ldind`, author 1 asks for assignable-to, and author 2 asks also for
equal verification types. Both make a failure invalid. The third draft asks for assignable-to, and
makes a failure unverifiable. For `stind`, author 1 asks that the suffix type be assignable-to T, and
author 2 that the two have equal verification types, or the instruction is invalid. For `initobj`,
author 1 asks for assignable-to only. Author 2 asks besides that a type which is not a reference
type be the very type pointed to, or the instruction is unverifiable. For `ldobj` both ask for
assignable-to.

**An input on which they differ.** `ldind.i4` through an `int8&`: accepted for author 1 and for the
third draft, invalid for author 2. `stind.i4` of an `int32` value through an `int8&`: accepted for
author 1, invalid for author 2. `initobj bool` at the address of a local variable of type `bool`:
accepted for author 1 and unverifiable for author 2. `ldloca` tracks that address as `int8&`, and
`bool` is not the type `int8`.

**The options, and what each changes.**

1. The relations as printed. `ldind.i4`, `stind.i4`, `initobj int32` and `ldobj int32` through an
   `int8&` are accepted. So are `initobj float64` and `ldobj float64` through a `float32&`.
2. Equal verification types. All of those are rejected. `initobj bool` at the address of a `bool`
   local is accepted, since the verification type of `bool` is `int8`.
3. For `initobj` of a type that is not a reference type: the type named is the very type
   pointed to. This rejects what option 2 rejects of such an `initobj`, and also `initobj bool` at the
   address of a `bool` local. For a reference type, assignable-to stays. The option says nothing of
   the other three instructions, which can take option 1 or 2.

**The text each rests on.** Option 1 rests on the words of the four sections and on rule 3. Option 2
rests on "a manner consistent with the type of the pointer", which §III.3.42 and §III.3.62 both say,
and on §I.8.7.2. By that section, two managed pointers are compatible where "T has verification type
V and U has verification type W and V is identical to W." Option 3 rests on the words "shall be
equal" in §III.4.5, which that section says of a type that is not a reference type.

**Recommendation.** Option 1, as the working choice. It is what is printed. It accepts an instruction
that names a type of four bytes at a location of one, so the printed relation may not be what is
meant. That is why the question is asked and the cases are to be observed. Observation
request [OR-024](../../observations/requests/OR-024.md) asks for that, and has cases that separate the
three options.

**In the library meanwhile.** Option 1. By the maintainer's decision of 2026-12-22 it stands until the cases have been
observed. The clauses `initobj.assignable`, `ldobj.assignable`, `stind.correct` and `stind.suffix`
cite F-144. `ldind.assignable` cites F-027. Examples in `Codicil/Families/Ldind.lean`, `Stind.lean`,
`Initobj.lean` and `Ldobj.lean` check the accesses that option 1 names.

**Decision (2026-12-22).** No ruling. The working choice, option 1, stands until the cases of request
OR-024 have been observed. The request is approved as written.

### Question H. A store to an init-only field (finding F-161)

**The question.** Is `stfld` to a field marked `initonly` valid, or verifiable, outside the
constructor or type initializer that sets the field?

**The text.**

- §II.16.1.2: "These fields shall only be mutated inside a constructor. If the field is a static
  field, then it shall be mutated only inside the type initializer of the type in which it was
  declared. If it is an instance field, then it shall be mutated only in one of the instance
  constructors of the type in which it was defined. It shall not be mutated in any other method or in
  any other constructor, including constructors of derived classes."
- The note after it: "In unverifiable code, the VES need not check whether initonly fields are
  mutated outside the constructors. The VES need not report any errors if a method changes the value
  of a constant. However, such code is not valid."
- §I.8.6.1.2, on the init-only constraint, which is placed on "fields (static or instance)": "after
  initialization, no value can be stored in the location."
- §II.10.5.1: "Unlike other methods, instance constructors can write into fields of the type that are
  marked with the initonly attribute". §II.10.5.3: "Like instance constructors, type initializers can
  write into static fields of their type that are marked with the initonly attribute".
- §III.4.28, a note on a static init-only field: "It cannot, however, compromise memory integrity or
  type safety so it is not tested by verification." No Correctness or Verifiability sentence of the
  section names such a field.
- The augments document, "Init-only static fields", replaces that note with: "Changing the value of a
  static, init-only field outside the body of the class initializer can compromise memory integrity
  and type safety." It adds: "Init-only instance fields are not affected."

**What each draft says.** Author 1 accepts the store anywhere, by the notes. It does not cite
§II.16.1.2. Author 2 makes the store invalid outside the initializer of the declaring type, by
§II.16.1.2.

**An input on which they differ.** `stfld` of an init-only instance field, in an ordinary method of its
own class: accepted for author 1, invalid for author 2.

**The options, and what each changes.**

1. Invalid outside the right initializer. For a static field that is the type initializer of the
   declaring type. For an instance field it is an instance constructor of the declaring type. So a
   static field stored to in an instance constructor is invalid, and so is an instance field stored
   to in the type initializer.
2. Unverifiable, and not invalid. This rejects the same code as option 1.
3. Only a store to a static field is rejected, outside the type initializer of the declaring type. A
   store to an instance field is accepted anywhere. The finding does not say whether the rejected
   store is invalid or unverifiable.
4. Accepted anywhere, for both.

**The text each rests on.** Option 1 rests on the four sentences with "shall" in §II.16.1.2, on
§I.8.6.1.2, §II.10.5.1 and §II.10.5.3, which agree with them, and on the words "such code is not
valid" in the note of §II.16.1.2. Option 2 takes those passages to be about the contract of the
field, and not about the validity of an instruction. Option 3 rests on the augments document: its
note is about static fields, and its last sentence says that instance fields are not affected. That
sentence leaves instance fields as they were, and does not itself allow a store. So option 3 must
also assume that the passages of Partitions I and II put no condition on a store to an instance
field. Option 4 rests on the note of §III.4.28 as the 6th edition prints it. The note is about
static fields and about verification. So option 4 must extend it to both kinds of field, and must
assume that the passages of Partitions I and II put no condition on a store to either.

**A write through an address.** Author 2 also makes `stind` and `initobj` invalid at the address of an
init-only field, on a fact given as input. The library does not test this. The type of an address
does not show where the address came from, so the state does not carry the fact. The instruction that
takes the address, `ldflda` of an init-only field, is already unverifiable. By the note of
§II.16.1.2 such a write is not valid either, and F-161 says so. A clause of each of the two rules
says that the origin of the address is not tested, and cites F-161. So when a rule accepts a
`stind` or an `initobj`, the library reports that the answer depends on F-161.

**Recommendation.** Option 1. The advisor read the passages independently and agrees. The passages
of §I.8.6.1.2, §II.10.5.1 and §II.10.5.3 were added to this page after that. Request
[OR-025](../../observations/requests/OR-025.md) has cases that separate the four options.

**In the library meanwhile.** Option 1. By the maintainer's decision of 2026-12-22 it stands until the cases have been
observed. The clause `stfld.initializer` cites F-161. Where the instruction stands is given to the
rule as two inputs. Examples in `Codicil/Families/Stfld.lean` check both kinds of field in both
places, and in neither.

**Decision (2026-12-22).** No ruling. The working choice, option 1, stands until the cases of request
OR-025 have been observed. The request is approved as written.

### Question J. `newobj` of a constructor of an abstract class (finding F-165)

**The question.** Is `newobj` invalid, unverifiable or accepted where the constructor belongs to an
abstract class? If it is accepted, it throws an exception when it is run.

**The text.**

- §II.10.1.4: "abstract specifies that this type shall not be instantiated."
- §II.11: "A concrete class can be instantiated to create an object, but an abstract class
  (§II.10.1.4) shall not be instantiated."
- §I.8.9.6.2: "It is an error to attempt to create an instance of an abstract object type, whether or
  not the type has abstract methods." It does not say what kind of error.
- §III.4.21, Exceptions: "System.InvalidOperationException is thrown if ctor’s class is abstract."
- The Correctness and Verifiability paragraphs of §III.4.21 do not mention the condition. The section
  on `call`, §III.3.19, does state one like it, for a method, in its Verifiability paragraph: "the
  method is not abstract (i.e., it has an implementation)".

**What each draft says.** Author 1 accepts the instruction. It says that an abstract class gives an
exception at run time, and puts no condition on the instruction. Author 2 makes it invalid.

**An input on which they differ.** `newobj` of the constructor of an abstract class, with no
arguments: accepted for author 1, invalid for author 2.

**The options, and what each changes.**

1. Invalid.
2. Accepted. This accepts everything option 1 accepts, and more.
3. Unverifiable, and not invalid. This rejects the same code as option 1.

**The text each rests on.** Option 1 rests on the two sentences with "shall not" in Partition II.
Option 2 rests on the exception, which has a meaning only if the instruction can be run, and on the
silence of the Correctness and Verifiability paragraphs. The sentence of §I.8.9.6.2 does not choose
between them. It fits a rejection. It also fits an exception, which is an error of the attempt when
the instruction is run. Option 3 rests on `call`, where the like
condition is one of verification.

**Recommendation.** Option 1. It takes two decisions, on two grounds.

- *To reject the instruction, and not to accept it.* The text gives no ground to choose. The
  project has a convention for that case, C-3 ([`docs/conventions.md`](../conventions.md)): it takes
  the reading that accepts less. The advisor read the passages independently and agreed that the text
  gives no ground. The sentence of §I.8.9.6.2 was found after that. The advisor read it too, and
  agreed that it fits both readings.
- *To make it invalid, and not unverifiable.* C-3 does not decide this, since options 1 and 3 reject the
  same code. It rests on the words "shall not be instantiated", which §II.10.1.4 and §II.11 say of the
  class without a word on verification.

Request [OR-026](../../observations/requests/OR-026.md) has the case.

**In the library meanwhile.** Option 1. By the maintainer's decision of 2026-12-22 it stands until the case has been
observed. The clause `newobj.concrete` cites F-165. Examples in `Codicil/Families/Newobj.lean` check
it.

**Decision (2026-12-22).** No ruling. The working choice, option 1, stands until the case of request
OR-026 has been observed. The request is approved as written.

### Question K. A delegate made by `ldftn` for a virtual method (finding F-167)

**The question.** A delegate may be made by `ldftn` and then `newobj`, and this is verifiable under a
list of conditions. Can it be verifiable where the method is a virtual instance method?

**The text.** The list is in §III.4.21.

- Item 1: "function is a methoddef, methodref or methodspec metadata token for a static or
  non-virtual instance method".
- Item 6: "when function is a non-final virtual method and the target on the stack is not a boxed
  valued type, verification checks that target is the result of ldarg.s 0, ldarg 0 or ldarg.0 and the
  creator’s body does not contain starg.s 0, starg 0 or ldarga.s 0, ldarga 0."
- The note to item 6: "This mirrors the requirement, and rationale, for the call instruction
  (§III.3.19)."

Item 1 as printed excludes every virtual instance method, and item 6 has a condition for one.

Two passages elsewhere point in opposite directions.

- For item 1, §II.14.5: "A pointer to a static or instance method is obtained with the ldftn
  instruction, while a pointer to a virtual method is obtained with the ldvirtftn instruction."
- For item 6, §II.15.2, which forbids `ldftn` for an abstract virtual method only: "the address of
  an abstract virtual method shall be computed with the ldvirtftn instruction, and the ldftn
  instruction shall not be used." Its rationale supposes that `ldftn` can be used for a concrete
  virtual method: "With a concrete virtual method there is always an implementation available from
  the class that contains the definition, thus there is no need at runtime to have an instance of a
  class available."

**What each draft says.** Author 1 tests both items as printed, so a virtual instance method is always
unverifiable. Author 2 lets a non-final virtual method pass by item 6, and rejects a final one by
item 1.

**An input on which they differ.** `ldarg.0`, `ldftn` of a non-final virtual method of the class,
`newobj` of the delegate: unverifiable for author 1, accepted for author 2.

**The options, and what each changes.**

1. Item 1 as printed. Every virtual instance method makes the instruction unverifiable.
2. Item 6 governs virtual instance methods. A non-final one is accepted where the target is a boxed
   value type. It is also accepted where the target is argument 0, loaded as item 6 says, and the
   method that makes the delegate neither stores to argument 0 nor takes its address. A final one is
   accepted with any target of the right type.
3. Item 6 is an exception to item 1, for non-final methods only. A final virtual method is still
   rejected. This accepts more than option 1 and less than option 2.

**The text each rests on.** Option 1 rests on item 1, on the sentence earlier in §III.4.21 that
describes the sequence as one for "a static or non-virtual instance function", and on §II.14.5.
Option 2 rests on item 6, on §II.15.2, and on §III.3.19, which item 6 mirrors: that section restricts
non-final methods only. Option 3 rests on both items, read as rule and exception.

**A static virtual method.** The augments document adds these methods. One is a static method, and
passes item 1, so it is not part of this question. Author 1 tests item 6 for one, and author 2 does
not. The library follows author 2. The paragraph that item 6 mirrors is about a call "on an instance".
The augments document says that a call of a static virtual method "doesn't involve any instance or
`this` pointer". F-167 records author 1's reading.

**Recommendation.** Option 1, under C-3 alone. The advisor read the passages independently and agreed
that the text gives no ground to choose between the two items. Request
[OR-027](../../observations/requests/OR-027.md) has cases that separate the three options.

**In the library meanwhile.** Option 1. By the maintainer's decision of 2026-12-22 it stands until the cases have been
observed. The clauses `newobj.direct` (item 1) and `newobj.argument0` (item 6) cite F-167. Examples in
`Codicil/Families/Newobj.lean` check a non-final method with argument 0 and with another target, and a
final method.

**Decision (2026-12-22).** No ruling. The working choice, option 1, stands until the cases of request
OR-027 have been observed. The request is approved as written.

## Part 2. Differences that existing decisions cover

These are not new questions for the maintainer. The first follows a decision that the maintainer has
made. The second is to be settled together with earlier findings.

### An uninitialized `this` (findings F-140, F-154 and F-159)

**Why it is covered.** Question A of [the batch `loads-stores`](loads-stores.md) asks what may be
done with the value before the base class constructor is called. For the operands of the
instructions of this batch, its option 1 comes to this: an instruction that takes the value as an
operand is an operation on it, except the field accesses that §III.1.8.1.4 names. (The option also
excepts the load that puts the value on the stack and the call of the constructor.) The maintainer
decided on 2026-12-21 that this working choice stands until its cases have been observed. The rules
here follow it, and so take author 2's reading in each case. The marks that say which operand is the
uninitialized `this` are inputs.

| Finding | An input on which the drafts differ | Author 1 | Author 2, and the library | Example in `Codicil/Families/` |
|---|---|---|---|---|
| F-140: `box`, `isinst`, `stind`, `newobj`, `stelem.ref` | `box C` of the uninitialized `this` of the class `C` | accepted | unverifiable | `Box.lean`, `Isinst.lean`, `Stind.lean`, `Newobj.lean`, `Stelem.lean` |
| F-154: `ldflda` | `ldflda` of an instance field through it | accepted | unverifiable | `Ldflda.lean` |
| F-159: `stfld` | `stfld` to a static field through it; `stfld` of it as the value | accepted | unverifiable | `Stfld.lean` |

Both drafts and the library accept `stfld` to an instance field through the uninitialized `this`.
Request [OR-033](../../observations/requests/OR-033.md) has cases for F-154 and F-159. No request has a
case for F-140 yet.

### The verdict of a value that does not suit (findings F-160 and F-164, with F-109 and F-001)

**Why it is covered.** Findings F-109, on `starg`, and F-001, on `call` and `callvirt`, ask whether
a value of the wrong type makes the instruction invalid or only unverifiable. They are to be ruled
on together. F-021 asks the same about `stloc`. `stfld` and `newobj` raise the same question, and it
is to be settled with them.

- **`stfld` (F-160).** The input: a value of one class stored to a field of an unrelated class. It is
  invalid for author 1, and unverifiable for author 2, which takes any object reference to be correct for
  a field of a reference type. The library takes author 1's answer, as for `starg`. An example in
  `Codicil/Families/Stfld.lean` checks it.
- **`newobj` (F-164).** The Correctness paragraph asks that the arguments be "assignable-to
  (§I.8.7.3) the parameters of the constructor". Item 3 of the Verifiability paragraph asks for
  verifier-assignable-to. The input: a boxed `int32` for a parameter of type `object`. It is
  accepted for author 1. It is invalid for author 2, since no rule of assignable-to relates a boxed
  type to another type. The library takes author 1's answer. §III.1.8.1.2.3 says that
  verifier-assignable-to "extends assignable-to to deal with types that can occur only on the
  stack". Read by the letter, the Correctness paragraph would make invalid what item 3 accepts. An
  example in `Codicil/Families/Newobj.lean` checks the input. Request
  [OR-028](../../observations/requests/OR-028.md) has the case.

## Part 3. Differences that the text or a convention settles

Each row is a difference of reading or of verdict. The last column names the module in
`Codicil/Families/` whose examples check the library's answer.

| Input | Author 1 | Author 2 | The library, and why | Example |
|---|---|---|---|---|
| `box U` of a boxed `T`, where `T` is constrained to the generic parameter `U` | accepted | invalid | Accepted (F-141). §III.4.1 asks only that the value be verifier-assignable-to the type. | `Box.lean` |
| `box int32` of an object | unverifiable | invalid | Unverifiable, by convention C-1 (F-141). | `Box.lean` |
| `box` of a controlled-mutability managed pointer | unverifiable | invalid | Invalid, by §III.1.8.1.2.2, as for the loads and stores (F-116). | `Box.lean` |
| `box` and `newarr` of a generic parameter that allows byref-like types | accepted | `box` unverifiable, `newarr` invalid | Author 2's (F-142, F-163). The augments document says that the constraint "limits the potential instructions". | `Box.lean`, `Newarr.lean` |
| `initobj` of an enumeration | accepted | invalid | Invalid (F-143). §II.14.3: "they shall not be initialized with the initobj instruction". | `Initobj.lean` |
| `initobj` or `ldobj` of `void` | no condition | invalid | Invalid. §I.8.7: "No location or value shall have type System.Void." | `Initobj.lean`, `Ldobj.lean` |
| `ldflda` or `stfld` on a boxed value type, for a field of that type | invalid | accepted | Invalid (F-152): no rule of compatible-with relates a boxed type to the value type. | `Ldflda.lean`, `Stfld.lean` |
| a literal field | no condition | invalid | Invalid. §II.16.1.2: "literal fields become part of the metadata, but cannot be accessed by the code." | `Ldflda.lean`, `Ldsfld.lean`, `Stfld.lean` |
| a field of a class declared with a size and no information on its members | accepted | invalid | No condition. The sentence that forbids it is informative. | none |
| `ldflda` or `stfld` of a static field, through an object of a derived class | accepted | unverifiable | Unverifiable (F-153). §I.8.10.1: "Static fields are not inherited." | `Ldflda.lean`, `Stfld.lean` |
| `ldsfld` of a field that is not accessible | accepted | unverifiable | Unverifiable (F-155), by §I.8.8, as both have it for `ldflda` and `stfld`. | `Ldsfld.lean` |
| `ldind.i4` through a pointer to an `int64` | invalid | invalid | Unverifiable, as in the third draft (F-027). | `Ldind.lean` |
| `stind.i4` of a `native int` value through an `int32&` | invalid | accepted | Accepted (F-162). The two paragraphs compare the value with the location, and not with the suffix. | `Stind.lean` |
| an `unsigned int32` or a `bool` as the count of `newarr` | accepted | invalid | Accepted: the kind of the type is int32. | `Newarr.lean` |
| a `native unsigned int` as an address | unverifiable | invalid | Unverifiable: its kind is native int. | `Initobj.lean`, `Ldind.lean` |
| a delegate for an instance method, with a null target | accepted | invalid | Accepted (F-166): §III.1.8.1.2.1 permits a null where a reference type is asked for. | `Newobj.lean` |
| a delegate for a static method, with a target that is not null | unverifiable | invalid | Unverifiable: item 2 of the conditions is one of verification. | `Newobj.lean` |
| a delegate made from a `native int`, outside the two sequences of instructions in §III.4.21 | unverifiable | invalid | Unverifiable (F-168): "No other cases are verifiable." | `Newobj.lean` |
| a delegate made from a method pointer, outside those sequences | invalid | unverifiable | Unverifiable (F-168). | `Newobj.lean` |
| `stelem.ref` with a null array | unverifiable | accepted | Accepted (F-173), by §III.1.8.1.2.1 and the words "array shall be null" of §III.4.26. | `Stelem.lean` |

Request [OR-031](../../observations/requests/OR-031.md) has cases for a field that is not accessible,
and [OR-032](../../observations/requests/OR-032.md) for `stelem.ref` with a null array and with a boxed
value.

Some differences are on input that no program is known to supply. Examples are an enumeration as a
count, the boxed form of a class, which the maintainer's ruling R-002 excludes
([`RULINGS.md`](../../RULINGS.md)), and a method pointer that does not match the token of the `ldftn`
before it. An unmanaged pointer as a count can arise only under one reading of F-011.

One more difference could be confirmed only in part (F-169). For a delegate made after `ldvirtftn`,
author 2 takes two facts as inputs. What follows is about the rule for `newobj` alone.

- *The target is an instance of the class that defines the method.* This can be false where the target
  suits the method. A null target is the case: §II.11 says that null "is not an instance of any
  particular class". The library accepts it, and author 2 makes it invalid. Whether the fact can be
  false for another target is not settled.
- *The method is a virtual method on the type of the target.* Whether this can be false where the
  target suits the method is not settled.

## Part 4. What the rules do not test, and why

Four facts matter to these instructions and are not in the state. Each is about a value when the
program runs, or about where an address came from. The type of the address shows neither. Author 2
takes each fact as an input, and makes the instruction invalid where the fact does not allow it.
Author 1 tests none of them. The library tests none
of them, and says so.

| Fact | The text | Author 2 | The library |
|---|---|---|---|
| A managed pointer is past the end of an object or an array (F-145). | The augments document, §III.1.1.5.2: such pointers "are permitted but not dereferenceable". | A dereference is invalid. | A clause of `initobj`, `stfld`, `ldobj`, `stind` and `ldind` says that this is not tested. It is a property of the value at run time, as alignment is. |
| The location was declared with an enumeration type (F-143). | §II.14.3, on `initobj`, and "an unboxed enum freely interconverts with its underlying type". | `initobj` at its address is invalid, whatever the token names. | Only a token that names an enumeration is invalid. The address is tracked with the underlying type. |
| What a `native int` address points to (F-150). | §III.3.62: "Correct CIL ensures that addr is a pointer to T". | A type that does not suit is invalid. | Nothing is tested. Every such use is unverifiable already. |
| The address is that of an init-only field (F-161). | §II.16.1.2. | `stind` and `initobj` through it are invalid, outside the initializer. | Not tested: see question H. |

A fifth fact is whether an address came from a byref parameter (F-146). §I.12.4.1.5.2 says that in
verifiable code "byref parameters shall only be passed to other methods or referenced via the
appropriate stind or ldind instructions." Author 2 applies the sentence by its letter to `initobj`,
`ldobj`, `ldflda` and `stfld`, and makes them unverifiable. Author 1 does not mention it. The
library has no such condition. A clause of each of the four instructions says that the origin of the
address is not tested, and cites F-146. A list just above the sentence names "ldind.*, stind.*,
ldfld, etc." and "copy value types (ldobj and cpobj)" among the instructions that support byref
parameters. An informative passage, §I.12.1.6.2.4, calls the `this` of a method of a value type a
byref parameter. By the letter, no method of a value type could then use `stfld` on its own value in
verifiable code. Request [OR-029](../../observations/requests/OR-029.md) has cases.

## Part 5. Differences of scope and form

| | What each author did | What the library has |
|---|---|---|
| 1 | Delegate-assignable-to (§II.14.6.1). Author 1 takes the answer as an input. Author 2 defines the relation, in two forms with a proof that they agree. | Author 2's. The directions are those printed (F-052). |
| 2 | Whether the constructor is a delegate's. Author 1 takes it as an input. Author 2 reads it from the type. | It is read from the type. The two parameters are those that §II.14.6 gives. |
| 3 | The variant tables. Author 1 has them whole. Author 2 has the forms it needs. | Whole. |
| 4 | How a token enters a rule. Author 1 gives its kind and, if it names something, what it names. Author 2 gives one fact, whether the token is valid. | Author 1's. |
| 5 | `Nullable<T>`. Author 1 gives a function on types. Author 2 gives the declaration's number. | Author 1's. |
| 6 | Operands. In author 1's rules a missing operand hides the conditions below it. Author 2's report every condition that does not need it. | Author 1's, as in the earlier batches. |
| 7 | How a rule decides a relation on types. Author 1's rules ask for a way to decide every relation. Its examples supply a fallback that uses classical logic, and no example reaches it. Author 2 asks only for a way to decide the relation that the rule tests. | A decision for the types that the rule looks up. No example uses a classical step. |
| 8 | The tokens of `ldtoken`. Author 1 lists nine kinds, one of them for anything else. Author 2 has three groups. | Author 1's. |
| 9 | How conditions are divided. Author 2 has two clauses in several places where author 1 has one. | One clause for each condition that the text states. |

## Part 6. The findings

"Pending" means that no clause cites the finding; its text says why.

| Finding | Question | Raised by | Cited by |
|---|---|---|---|
| F-140 | May an uninitialized `this` be an operand? | author 2 | `box`, `isinst`, `stind`, `newobj`, `stelem` |
| F-141 | May `box` take an object where the type is no reference type? | author 2 | `box` |
| F-142 | Is `box` of a parameter that allows byref-like types verifiable? | both | `box` |
| F-143 | What does the ban on `initobj` of an enumeration cover? | author 2 | `initobj` |
| F-144 | How wide may a load, a store or an initialization be? | both | `initobj`, `ldobj`, `stind` |
| F-145 | Is the dereference of a pointer past the end invalid? | author 2 | `initobj`, `stfld`, `ldobj`, `stind`, `ldind` |
| F-146 | Which instructions may use a byref parameter? | author 2 | `initobj`, `ldflda`, `stfld`, `ldobj` |
| F-147 | May `isinst` name a type that no object has? | both | `isinst` |
| F-148 | Does `isinst` push the boxed form? | author 1 | `isinst` |
| F-149 | Is an operand of another kind invalid? | both | `ldflda`, `stfld`, `newarr`, `stelem` |
| F-150 | Must what a `native int` points to suit the instruction? | author 2 | `ldflda`, `stfld`, `stind`, `ldind` |
| F-151 | May `ldflda` name a fielddef? | both | `ldflda` |
| F-152 | Which objects suit the class of a field? | both | `ldflda`, `stfld` |
| F-153 | When does a type have a field? | both | `ldflda`, `stfld` |
| F-154 | May `ldflda` use an uninitialized `this`? | author 2 | `ldflda` |
| F-155 | Does verification test access to a field? | both | `ldflda`, `ldsfld`, `stfld` |
| F-156 | What may be done with a field through a controlled-mutability pointer? | each author one part | `ldflda`, `stfld` |
| F-157 | May `ldflda` name a field of managed pointer type? | both | `ldflda` |
| F-158 | May `stfld` store to a field of managed pointer type? | author 2 | `stfld` |
| F-159 | May `stfld` use an uninitialized `this`? | author 2 | `stfld` |
| F-160 | Which values are appropriate for `stfld`? | both | `stfld` |
| F-161 | Where may an init-only field be stored to? | both | `stfld`, `initobj`, `stind` |
| F-162 | What does the suffix of `stind` ask? | both | `stind` |
| F-163 | Is `newarr` of a byref-like type invalid? | both | `newarr` |
| F-164 | By which relation are the arguments of `newobj` correct? | both | `newobj` |
| F-165 | May `newobj` name a constructor of an abstract class? | author 2; author 1 notes the exception | `newobj` |
| F-166 | May a delegate for an instance method have a null target? | author 2 | `newobj` |
| F-167 | May `ldftn` of a virtual method make a delegate? | both | `newobj` |
| F-168 | Which second arguments of a delegate's constructor are correct? | both | `newobj` |
| F-169 | Which virtual methods are "on type T"? | both, in part | `newobj` |
| F-170 | What counts as a branch into a sequence that makes a delegate? | author 2 | `newobj` |
| F-171 | Is the result of `newobj` widened for a built-in type? | author 2 | pending |
| F-172 | What does `stelem.ref` ask of the element type? | both | `stelem` |
| F-173 | May the array of `stelem.ref` be null? | both | `stelem` |
| F-174 | May `stelem.ref` store a boxed value? | author 2 | `stelem` |
| F-175 | May `ldtoken` name a literal field? | a reader, after the reconciliation | `ldtoken` |
| F-176 | Can a delegate be made verifiably for an instance method of a value type? | the advisor, after the reconciliation | `newobj` |

**F-176 was found after the reconciliation, by the advisor.** The constructor of a delegate takes a
`System.Object`, and the target is to be verifier-assignable-to the `this` signature of the method. For an
instance method of a value type V that is not virtual, that signature is `V&`. A `V&` does not suit the
constructor, and neither boxed V nor null suits the method. So by the letter no such delegate can be made
verifiably, and the library follows the letter. For a virtual method of V the rule takes the `this` signature as
an input: a boxed V is accepted if it is boxed V, and not if it is `V&` (F-102 and F-268). The other readings
take boxed V as the target. No condition of the rule changed.

F-141, F-149 and F-160 name convention C-1, F-147 and F-157 name C-2, and F-165 and F-167 name C-3.
The clauses of the batch also cite twenty-five earlier findings: nineteen on the shared
definitions and `ldind`, three on the loads and stores (F-106, F-107 and F-116), and three on the numeric
instructions (F-121, F-122 and F-129).

### Changes to earlier findings

- **F-022**, on the kind of an address that `ldind` takes. It now covers `stind`, `initobj` and
  `ldobj` too, since their Descriptions name the same two types. Both authors raised it, and answered
  alike. Its other reading, by which only a Correctness paragraph makes code invalid, does not reach
  `stind`: that paragraph of `stind` asks for a pointer.
- **F-107**, on the address of a slot of type `typedref`. It now covers `ldflda` of a field of that type,
  which the augments document allows. The working choice is the same: the address may be taken.
- **F-027**, on "a manner consistent with the type of the pointer". Its two other readings are now
  the ones that the authors hold. Author 1 makes the sentence a condition of validity, over
  assignable-to. Author 2 makes it one over equal verification types. The working choice is still
  the third draft's: the sentence has no clause of its own.
- **F-052**, on the directions of delegate-assignable-to. It was pending, because the library did not
  define the relation. `newobj` now defines it as printed, and the clause `newobj.signature` cites
  the finding. The effect of its two other readings has been worked out. Each rejects some delegates
  that the printed rule accepts, and accepts some that it rejects.
- **F-033**, on what has a boxed form. The maintainer has ruled on it (R-002). It was pending, and the
  effect of each of its three other readings was not established. They have been worked out: each
  accepts more. The clauses `box.boxable` and `isinst.target` cite the finding.

The rule for an instruction with its prefixes (`Codicil/Instr.lean`) included the third draft of
`ldind`. The reconciled `ldind` uses the library's own types and the definitions on them. When this batch
was reconciled the rule with prefixes still allowed any representation of types, and so it left out
`ldind`, and `add` as well. It now uses the library's own types and includes every family of the first
slice.

## Part 7. Slips in the drafts

These are not readings. The reconciled text corrects them.

- Author 1's finding on the suffix of `stind` does not describe its rule. It says that the rule
  accepts a `native int` value, and the rule makes one invalid.
- Author 1's finding on `ldftn` says that item 6 decides no verdict. In its rule item 6 decides one,
  for a static virtual method.
- Author 1's finding on the value of `stfld` says that Table III.9 and its rule reject the same
  stores. The table marks every box for a typed reference with a cross, and the rule accepts one.
- Author 1's finding on init-only fields does not cite §II.16.1.2.
- Author 1 accepts `initobj` of an enumeration, with no finding, against a sentence that forbids it.
- Author 1 has a reading of "has a field" by which any field will do. It gives an example that is
  invalid by the Correctness paragraph in any case. F-153 states the reading with a static field.
- Author 1 says that nothing is missing from its draft. It does not mention the uninitialized `this`
  for five families.
- Author 1 gives §III.3.47 as the section of `ldvirtftn`. It is §III.4.18.
- Author 2 compares the type that `initobj` names with the type pointed to, which is a verification
  type. Its rule so rejects every `initobj` of a `bool`, a `char` or an unsigned type through the
  address of a local. Its finding does not say so.
- Author 2 cites a remark of §III.4.11 for its condition on a write to an init-only field. The remark
  states no rule.
- Author 2 does not transcribe the variant tables whole, as its brief asked.

The comparison found no inexact quotation of the standard in author 1's draft, among those that were
checked. Author 2 quotes nothing. It names the place.

## What was checked mechanically

For the batch's helper definitions that have two forms, Lean proves that the two agree. It also
proves that the two forms of Table III.9 agree. To see whether the examples would notice a wrong
rule, each condition of each rule, and each helper that a rule reads, was changed one at a time.
Each change was run against that family's examples.

| Family | Examples | Changes | Noticed by an example |
|---|---|---|---|
| `box` | 31 | 27 | 27 |
| `initobj` | 37 | 23 | 23 |
| `isinst` | 27 | 28 | 28 |
| `ldflda` | 54 | 40 | 40 |
| `ldsfld` | 15 | 9 | 9 |
| `stfld` | 64 | 50 | 50 |
| `ldobj` | 23 | 17 | 17 |
| `ldind` | 40 | 33 | 33 |
| `stind` | 29 | 20 | 20 |
| `newarr` | 26 | 22 | 22 |
| `newobj` | 88 | 59 | 59 |
| `stelem` | 29 | 31 | 31 |
| `ldtoken` | 10 | 15 | 15 |
| **All** | **473** | **374** | **374** |

In the first run seven changes were noticed by no example, two in `initobj` and five in `stfld`. An
example was added for each. After the two reads described below, the changes were run again for the
nine families whose rules had changed, with twenty-seven more changes and as many more examples. For
every change, at least one example noticed it. The counts above are those after the reads,
with twenty-nine examples that were added later: three on F-033, ten on F-176 and sixteen on F-032.
The changes were not run again after those on F-176 and F-032.

**What a reader can check, and what this page only reports.** The examples and the theorems are in
the repository. Building the library checks them, and the examples can be counted there. The
one-at-a-time changes, the two reads described below and the audit of the authors' records are
reported here, and the repository does not hold their records.

**What this does not cover.** There are two limits.

- A helper that several rules share was changed at the place where a rule reads it, and not in the
  module that defines it.
- Some conditions look up a type and pass on a decision about it. They could be made stricter, and
  not laxer, because a laxer rule would have no decision to use.

And none of this shows that a rule reads the standard correctly.

## Two independent reads

After the reconciliation two readers, who took no part in writing the rules, read them against the
standard. One read the nine families on boxing, fields and access through an address. The other read
`newobj`, `newarr`, `stelem` and `ldtoken`, the tables and the registry. Five faults had been planted
in each reader's copy, to see whether a wrong rule would be noticed. Each reader found all five. The
planted faults were never in the library.

The readers raised twenty-one more points of their own. Each was checked against the text before it was
acted on. All twenty-one were taken. In one of them, a passage was read otherwise than the
reader read it. The main ones:

- **A rule was wrong for one operand.** `stind` of a controlled-mutability managed pointer as the value,
  through a `native int`, was unverifiable. By §III.1.8.1.2.2 it is invalid. `stind` now has a clause for
  the value.
- **Some failures were not reported.** In eight families a condition stood below a lookup that it does
  not use, so it was not reported when the lookup failed. These conditions now stand above it. No
  instruction is accepted or rejected otherwise than before. The tests of
  the marks for an uninitialized `this` in `newobj`, `stfld`, `stind` and `stelem` stay below the
  lookup that finds the operands, though they do not read what it finds. (In `stfld` this is the mark
  for the object.) A mark is about a value that the instruction takes, so it
  means something only where the lookup finds that value.
- **Choices to accept that no clause recorded.** F-146, F-161 for a write through an address, and F-107
  for a field are now cited by the clauses concerned.
- **A question that neither author raised.** Is `ldtoken` of a literal field allowed? §I.8.6.1.2
  says that such fields "are not permitted to be referenced from CIL", "but are available using
  reflection and tools that directly deal with the metadata". §III.4.17 says that the value
  `ldtoken` pushes "can be used in calls to reflection methods in the system class library". This is
  F-175. Both drafts accept the instruction, and so does the library.
- **Effects that were recorded wrongly.** An `isinst` that is accepted rests on F-148. One other
  reading of F-172 accepts a null stored to an array of `int32`. One other reading of F-169 rejects
  a null target.
- **Passages that a finding left out,** in F-022, F-144, F-162, F-167, F-168 and F-170.

The passage that was read otherwise is §II.15.2, on question K. The reader gave it as text that speaks
for item 1. It speaks for item 6, as question K now says.

**Later reads.** After these changes one more reader read the changes, and another read this page, the
requests and the texts beside them. Each had five planted faults again, and found all five. Their other
points changed no condition of a rule. They corrected the effects of two other readings of F-168, which
change acceptance for the rule alone, on inputs that no valid program supplies. They added the passages
of Partitions I and II that questions H and J now cite. They also corrected statements on this page and
the assembly in two of the requests.

## What is argued and not proved

- **The effects of the other readings.** Each finding says whether another reading accepts more,
  rejects more or changes only the verdict. The library does not define those readings, so these
  statements are argued. For F-052 the effects were also checked in Lean, on two pairs of signatures,
  outside the library.
- **F-162.** That one of its readings changes only the verdict: the one by which the value must also
  suit the type in the suffix of `stind`.
- **F-170.** That no valid method shows the difference between its two readings.
- **F-171.** That the name of the type `newobj` pushes changes no verdict.
- **F-174.** That it makes no difference which of two relations the words
  "(array-element-)compatible-with" mean, for a value of a reference type.
- **F-033.** The effects of its other readings on `box` and `isinst`. `box.boxable` and `isinst.target`
  cite the finding, because both ask whether the type named has a boxed form, and the maintainer has
  ruled on that (R-002). A typed reference has none, and fails both clauses. In `isinst` it fails no
  other. In `box` it also fails the test for byref-like types, since the augments document says that
  typed references "are byref-like types". The effects of the other readings were worked out in this
  batch. What `constrained.` does with a reference type stays the question of F-013.
- **The findings of the shared definitions that no clause cites.** The texts of F-039, F-042, F-048 and
  F-050 argue that none of their other readings changes what a rule of the library does, on an input that a
  valid program can supply. For these thirteen families the argument is this:
  - *F-039.* The two rules that the finding is about lead only to a controlled-mutability pointer, and from
    one only to another. So they matter only where a value is compared with a type that is such a pointer.
    These rules compare a value with the type of a field, of a parameter or of an element, with the class of
    a field, with the `this` signature of a method, with the type that a token names, and with
    `System.Object`. None of these is such a pointer.
  - *F-042.* F and `float64` count as one kind, and are verifier-assignable-to the same types. Two
    relations tell them apart: compatible-with and array-element-compatible-with. For a floating-point
    value and a vector of `float64`, `stelem.compatible` comes out differently under the other reading. For
    a floating-point value as the obj and a field that `System.Double` declares, so does `suits` in
    `ldflda` and `stfld`, and for a static field `has`. Each instruction is invalid under both readings,
    since the value is no object reference and no address. So no valid program supplies the input.
  - *F-048.* Where a rule tests verifier-assignable-to, rule 1 of that relation restores what the reading
    takes away. Where a rule tests a relation of §I.8.7 itself, the type compared with is that of a
    location, a class, a type that a token names, or a result type. None of these occurs only on the stack.
    A null and a boxed value are then related to it under neither reading. For a delegate, `newobj`
    compares the result type of the delegate with that of the target by assignable-to, and a result type
    may be `void`, which no location has. But `void` is not one of the types that occur only on the stack.
    A `void` result is the question of F-047.
  - *F-050.* The reading has an effect only if a declaration makes a built-in type an enumeration. No
    admitted text has one, and the declaration would belong to the class library and not to the program.
- **F-032, on controlled-mutability pointers.** The finding is now cited, by the clause of the calls that says
  what a call pushes ([the batch `calls-prefixes`](calls-prefixes.md), Part 7), and by no clause of these
  families. After `readonly.` its readings push different pointers, and `ldflda` and `stfld` tell those pointers
  apart. But for one and the same pointer on the stack each rule here does the same under every reading. That
  is argued. Examples in `Ldflda.lean` and `Stfld.lean` check it for one pointer and one other reading.

## Two points that are open

These are two more answers that the library gives and that may be wrong. Each is recorded in a finding.
Neither is a question for the maintainer yet: those are in Part 1.

**A boxed generic parameter as the object of a field instruction (F-152).** Take a generic parameter
constrained to a class. The rules make `ldflda` and `stfld` of a field of that class, on a boxed value
of the parameter, invalid. Both drafts do so, because no rule of compatible-with relates a boxed type
to a class. But a note in §II.9.11 says that a field which a parameter is known to have through a
constraint "cannot be directly accessed/called via the generic parameter unless it is first boxed". So
the note supposes that the access is possible once the value is boxed. F-152 records the reading that
accepts it. Examples in `Ldflda.lean` and `Stfld.lean` check the rejection. Request
[OR-030](../../observations/requests/OR-030.md) has cases for this point, and for a boxed value type.

**An `int32` as the second argument of a delegate's constructor (F-168).** The rule makes it
invalid. On a path that executes either sequence of instructions this cannot happen, since `ldftn`
and `ldvirtftn` push a method pointer. §II.14.6 says that "the second argument shall be a method
pointer". But the parameter has type `native int`, and `int32` is assignable-to `native int` by rule
4 of §I.8.7.3. By the Correctness paragraph of `newobj` alone, the argument is correct. The
instruction would then be unverifiable, and not invalid. F-168 records that reading. An example in
`Newobj.lean` checks the rejection.
