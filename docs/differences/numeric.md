# Differences between the drafts of the batch `numeric`

> **TL;DR:** Two authors independently wrote the rules for nine families of arithmetic,
> bitwise, shift, comparison and conversion instructions, from the text of ECMA-335. Their
> rules give the same answer for every pair of ordinary stack types. They differ on a method
> pointer as an operand (question D). They also read one box of a table differently, for
> `cgt.un`, an instruction that has no rule yet (question E). The maintainer decided on both on
> 2026-12-22. Question D stays open under its working choice until its cases have been observed.
> Question E is ruled: the box admits `cgt.un`. Two more differences fall under decisions already
> made. The rest are differences in the kind of a type, in scope and in form, settled as set
> out below. The batch records twenty-one findings, twenty of them new. Its clauses cite
> thirteen of these, and one earlier finding on unmanaged pointers, F-011.

This page records how the lead compared and reconciled the two drafts of the batch
`numeric` (step 4 of the project), by the procedure in [`docs/process.md`](../process.md),
section 3. The families are `add`, `sub`, `mul`, `and`, `or`, `xor`, `shl`, `ceq` and
`conv`. Of `conv` the batch covers five forms: `conv.i`, `conv.i8`, `conv.u`, `conv.u2` and
`conv.u8`. The maintainer decides which readings to adopt.

## How to read this page

- **The drafts.** Each of two authors, **author 1** and **author 2**, worked in a sandbox.
  Neither saw the other's draft. Before the drafts, the lead had written a rule for one of the
  nine families, `add`, as a demonstration of the format. It is called **the third draft**
  here. It has no more weight than either author's draft, and the reconciled rule replaces it.
- **How the drafts were written.** Both authors stayed within their sandboxes. The project's
  advisor audited the records of both and found nothing against either draft. Author 2 reports
  no departure from its instructions. Author 1 reports the following departures. It added a
  module that names types for the examples, and records of what its shared definitions rest on,
  which the brief did not ask for. It wrote a check of its own in place of one of the library's
  that it was not given. In quotations it supplied symbols that the text copy of the standard
  loses, and it paraphrased one passage because the passage contains a word that the project's
  checks forbid in Lean files.
- **Kinds of difference.** A difference of *reading* is one where the two rules give
  different answers on some input: one accepts and the other rejects, or both accept and
  push different types. A difference of
  *verdict* is one where both reject the same input, one as invalid and the other as
  unverifiable. A difference of *scope* is one where one draft states something that the other
  leaves out. A difference of *form* changes no answer.
- **Findings.** Each question the text leaves open is a finding, with a number, the reading
  the library follows meanwhile (its *working choice*) and the other readings recorded for it.
  The new findings of this batch are F-120 to F-139. The one raised earlier is F-007. All are
  on [the page of findings](../generated/by-finding.md).
- **The six types.** §III.1.5 gives, for each instruction, a table of the operand types it
  accepts. The rows and columns are "the type as tracked by the CLI rather than the more
  detailed types used by tools such as CIL verification". There are six: "int32, int64, native
  int, F, O, and &". Here, the *kind* of a type on the stack is the one of these six that it
  counts as. The kind says which row or column of a table applies to it.
- **Examples.** Where the page says that an example checks something, the example is in the
  Lean module named, and Lean's kernel evaluates it. An example shows what the rule computes.
  It does not show that the rule reads the standard correctly.

## What the two drafts agree on

**The tables.** Both authors transcribed Tables III.2, III.4, III.5, III.6 and III.8 from the
PDF, since the text copy loses the marks and the shading. A shaded box marks a use that is not
verifiable. The two transcriptions agree with the PDF, and so with each other, in every box but
one. That box is the one for two object references in Table III.4. Author 1 copied it as
printed. Author 2 added `cgt.un` to it, on the strength of a footnote. That is question E.

**The rules.** For operands of type `int32`, `int64`, `native int`, F, &, and O, the two drafts
give the same verdict in all nine families, and push the same type where they accept. For
`add` the third draft agrees with them on all 36 pairs. The two drafts also agree on these
points:

- `shl` follows Table III.6, although its Correctness paragraph names another table (F-127).
- The shading of Table III.4 applies to `ceq` (F-128).
- An object reference or a managed pointer can be converted to a type of 8 bytes or of native
  size. That is correct and unverifiable (F-130, F-131).
- Two managed pointers may be compared by `ceq`, whatever they point to.
- `int32` mixes with `native int` in `mul`, the bitwise operations and `ceq`, as the tables
  have it and against an informative passage (F-126).
- No arithmetic is allowed on an object reference (F-125).
- An integer minus a managed pointer is invalid. A managed pointer minus an `int32` or a `native
  int`, or minus another managed pointer, is unverifiable.
- A controlled-mutability managed pointer makes every one of the nine instructions invalid.
- An unboxed generic parameter, a user-defined value type and a typed reference are invalid
  operands (F-129, F-007).
- Too few items on the stack is invalid.

## Part 1. Questions for the maintainer

The letters continue those of [the batch `loads-stores`](loads-stores.md), which put
questions A to C.

### Question D. A method pointer as an operand (finding F-121)

**The question.** A method pointer is on the stack with a type of its own. Which of the six
types of the operand type tables does it count as, if any?

**The text.** These passages speak for `native int`:

- §III.1.5, paragraph 1: "the type referred to here is the type as tracked by the CLI rather
  than the more detailed types used by tools such as CIL verification. The types tracked by
  the CLI are: int32, int64, native int, F, O, and &."
- §III.1.1, the list of basic CLI types: "Pointer types (native unsigned int and &) without
  distinction as to the type pointed to."
- §II.14.5, a note: "Like other pointers, method pointers are compatible with unsigned int64
  on 64-bit architectures, and with unsigned int32 and on 32-bit architectures. The preferred
  usage, however, is unsigned native int, which works on both 32- and 64-bit architectures."
- §I.8.9, paragraph 1, which counts function pointers among pointers: "Implicit types (e.g.,
  built-in types, arrays, and pointers including function pointers) are defined when they are
  used."
- §II.14.6, on the constructor of a delegate: it takes a second parameter "having type
  System.IntPtr", and "the second argument shall be a method pointer to the method to be
  called". Table I.1, in §I.8.2.2, gives `System.IntPtr` as the class library's name for
  `native int`. §III.4.21, Correctness, asks of every constructor "that the arguments on the
  stack are assignable-to (§I.8.7.3) the parameters of the constructor". Taken together,
  correct CIL passes a method pointer for a parameter of type `native int`, although no rule
  of §I.8.7.3 relates the two types.

These speak against it:

- §I.12.1.1.1 says of unmanaged pointers that "these types are translated into type native
  unsigned int for use by the VES". It does not name method pointers, and no other normative
  sentence says the same of them.
- §III.3.41, on `ldftn`: the instruction pushes a method pointer to native code "or to some
  other implementation-specific description of method". The note there says that this "can be an
  address (as specified), a data structure that contains the address, or any value that can be
  used to compute the address". "Verification tracks the method signature (§I.8.6.1.5) of the
  value".
- §III.3.20, on `calli`: verification checks that "the tracked type of ftn is a method
  signature".
- §I.8.9, a note, lists "Pointer types, function pointer types, and value types" apart.

**What each draft says.** Author 1 counts a method pointer as a `native int`. Author 2 gives it
none of the six types. It makes the instruction invalid by the project's convention C-2, under
which a use that the sources do not define is invalid
([`docs/conventions.md`](../conventions.md)). Each author records the other's reading.
The third draft does not say. The two authors of the later batch `branches` both count a
method pointer as a `native int` where a branch takes an operand. So three of four authors
counted a method pointer as a `native int` for the instructions they wrote rules for: one
author of `numeric`, and both authors of `branches`. That is a count of readers, and not a
passage of the standard.

**An input on which they differ.** `ceq` on two method pointers: accepted for author 1, which
pushes `int32`, and invalid for author 2. With a managed pointer as the other operand of `add`
or `ceq`, both reject. Author 1 calls it unverifiable, and author 2 invalid.

**The options, and what each changes.**

1. A method pointer is a `native int` for the tables. Each of the nine instructions accepts it
   wherever it accepts a `native int`. The result is what the table gives for a `native int`.
   It is not a method pointer.
2. It is a `native int` for correctness, and every use that option 1 accepts is unverifiable. A
   use that is invalid for a `native int` stays invalid. This accepts less than option 1.
3. It is none of the six types. Every such use is invalid, by C-2. This rejects the same code
   as option 2. Where option 2 calls a use unverifiable, option 3 calls it invalid.

**The text each rests on.** Option 1 rests on the first group of passages: the tables are
read with the six types that the CLI tracks, and not with verification's types. It also rests on
the shading. Observation request OR-023 asks what implementations do in three cases, and the
boxes that those cases use are not shaded. Option 2 rests on the first group of passages for
correctness. It takes the sentence of §III.3.41 on verification to mean that the value is not a
`native int` there. Option 3 rests on the second group. The passage of §II.14.5 is a note.
No passage says what arithmetic, comparison or conversion of a method pointer means. Options 1 and 2 also rest on the constructor of a delegate, where correct CIL
passes a method pointer as a `native int`. Whether that carries over to the operand tables is
the question. §III.4.21 has verification rules of its own for the creation of a delegate, and
the passages on it say nothing of arithmetic, comparison or conversion.

**Recommendation.** Option 3. The lead first leaned to option 1. The advisor read the passages
independently, and found that they are ambiguous and do not lean to option 1. The lead took that
view. Convention C-3 applies where one reading accepts everything the other accepts and more,
and the advisor independently agrees that the text gives no ground to choose. It then
prefers the reading that accepts less. It is not applied here, because C-2 already covers a use that the sources do not define.
Observation request [OR-023](../../observations/requests/OR-023.md) has cases that
separate the three options.

**In the library meanwhile.** Option 3. The clause `operands` of the eight binary families, and
`operand` of `conv`, cite F-121. Examples in `Codicil/Families/Add.lean`, `Ceq.lean` and
`Conv.lean` check that `add` of an `int32` to a method pointer, `ceq` of two method pointers and
`conv.u` of one are invalid.

**Decision (2026-12-22).** No ruling. The working choice, option 3, stands until the cases of
requests OR-023 and OR-036 have been observed. Both requests are approved as written.

### Question E. Does the box for two object references admit `cgt.un`? (finding F-134)

**The question.** Table III.4 has a box for two object references. Its list does not name
`cgt.un`, and its footnote does. Is `cgt.un` allowed there? No rule of this batch
depends on the answer. Nor does any rule of the first slice, the first group of instructions the
project covers. (The branches `bge`, `bgt`, `ble` and `blt` of the later batch
[`branches`](branches.md) depend on another question about the table, on two managed pointers. It
is finding F-224.)

**The text.** The box lists `beq[.s]`, `bne.un[.s]` and `ceq`, with the mark 2.

- §III.1.5, before the table: "Boxes with a list of instructions are valid only for those
  instructions."
- Footnote 2: "cgt.un is allowed and verifiable on ObjectRefs (O). This is commonly used when
  comparing an ObjectRef with null (there is no “compare-not-equal” instruction, which would
  otherwise be a more obvious solution)".
- §III.1.1.4: "the only comparison operations permitted are equality and inequality between
  two object references."
- §III.3.23, on what `cgt.un` computes, has a case "for floating-point numbers" and a case "for
  integer values, value1 is strictly greater than value2 when considered as unsigned numbers".
  It then says: "Otherwise, 0 (of type int32) is pushed on the stack." It names no case for
  object references.

**What each draft says.** Author 2 admits `cgt.un`, by the footnote. Author 1 transcribes the
list as printed and records the footnote beside it. Its finding leaves the question open, but its
function that reads the table for one instruction does not admit `cgt.un`.

**An input on which they differ.** `cgt.un` on two object references: the table as author 2 has
it admits the pair, and the table as author 1 reads it does not. Neither draft has a rule for
`cgt.un`.

**The options, and what each changes.**

1. The footnote adds `cgt.un` to the box. `cgt.un` on two object references is correct and
   verifiable.
2. The printed list is complete. `cgt.un` on two object references is invalid.

**The text each rests on.** Option 1 rests on footnote 2, which is attached to this box and
says "allowed and verifiable". Option 2 rests on the sentence that a box with a list is valid
only for the instructions listed, and on the words "equality and inequality" of §III.1.1.4.

**Recommendation.** Option 1. The lead and the advisor both think that the text decides it. The
footnote is not marked as a note. It also agrees with §III.1.1.4: it explains that `cgt.un` is
how inequality with null is written. The option settles only whether the instruction is
admitted. It does not settle what the instruction computes. If neither object reference is null,
§III.3.23 does not say what the result means.

**In the library meanwhile.** Option 1. The definition `CompareBox.Admits` in
`Codicil/Tables/Numeric.lean` states it, and an example there checks it. The box keeps the
printed list and the footnote mark as data. No clause cites F-134, because no rule
reads the box for `cgt.un`. Finding F-224 asks whether the signed ordered comparisons are
allowed on two managed pointers, and records a narrower reading of the box for them. The branches
`bge`, `bgt`, `ble` and `blt`, written since, depend on that, and their clause `table` cites
F-224.

**Decision (2026-12-22).** Ruled, on the text: option 1 (ruling R-003). `cgt.un` on two object
references is correct and verifiable. F-134 was divided when this question was ruled. The other
question that it held, on two managed pointers, is now finding F-224, and is still open.

## Part 2. Two differences that existing decisions cover

These are differences of reading. They are not new questions.

### An uninitialized `this` as an operand (finding F-120)

**What each draft says.** Author 2's rules take, as inputs, marks that say which operands are the
uninitialized `this` of a constructor. An instruction with such an operand fails a clause of
its own, and is unverifiable unless another clause makes it invalid.
Author 1 says nothing of the case. The third draft of `add` has no such condition.

**An input on which they differ.** In a constructor, before the base class constructor is
called: `ldarg.0`, `ldnull`, `ceq`. The `ceq` is unverifiable for author 2 and accepted for
author 1. In a constructor of a class, `ceq` is the only one of the nine whose outcome differs.
The other eight reject an object reference in any case, with the same verdict in both drafts.

**Why it is covered.** Question A of [the batch `loads-stores`](loads-stores.md) asks what may be
done with the value. Its option 1 says that every instruction that takes the value as an operand
is an operation on it. The maintainer decided on 2026-12-21 that this working choice stands until
its cases have been observed. The rules here follow it, and so take author 2's reading. F-120
records two other readings: that the instruction is accepted, and that it is invalid.

**The example.** `Codicil/Families/Ceq.lean` runs the rule on a null above an object reference.
With the mark on the reference it is unverifiable. Without the mark it is accepted.

**The request.** OR-019, the request for question A, has no case with `ceq`. Request
[OR-022](../../observations/requests/OR-022.md) adds one. The maintainer approved it as written on 2026-12-22.

### `add` and `sub` on an unmanaged pointer kept as its own type (findings F-123 and F-011)

**What each draft says.** Author 2 has a clause that fails for `add` and `sub` if an operand
has an unmanaged pointer type. That makes the instruction unverifiable, unless another clause
makes it invalid. Author 1 has no such clause, and accepts the operand as a `native int`.

**An input on which they differ.** `add` of an `int32` to a value of type `int32*`. Author 2
gives unverifiable. Author 1 accepts it and pushes `native int`. A load leaves the type `int32*` on
the stack only under one reading of finding F-011. Under the working choice of F-011, and under
its remaining reading, the load gives a `native int`, and both drafts accept the `add`.

**Why it is covered.** F-011 stays open for observation, by the maintainer's decision of
2026-12-21. The finding already said that the reading which keeps the type makes such an `add`
unverifiable, and request [OR-016](../../observations/requests/OR-016.md) has the case. The rules
take author 2's clause, `addresses`, which rests on §III.1.1.5: "None of these operations is
allowed in verifiable code." So they now state that effect. The clause reads only the types of
the two operands. The rule checks it before the clauses on their kinds and on the table. So a
failure of `addresses` is reported even where one of those later clauses makes the instruction
invalid.

**The example.** `Codicil/Families/Add.lean` runs the rule on what a load of an `int32*` gives
under each of the three readings of F-011. It is accepted under two and unverifiable under the
third. `Sub.lean` checks the clause for `sub`.

## Part 3. The kind of a type

Both drafts have a function from the types of the shared definitions to the six kinds. The table
shows where they agree and where they differ. The library states the kinds in two forms: a
relation, `KindOf`, and a function, `kindOf`. Both are in `Codicil/Families/Numeric.lean`, with
a proof that they agree.

| Type | Kind in the library | Author 1 | Author 2 |
|---|---|---|---|
| `int32`, `int64`, `native int`, F | itself | the same | the same |
| any other integer type of 1, 2 or 4 bytes; `bool`; `char` | int32 | the same | none |
| `unsigned int64` | int64 | the same | none |
| `native unsigned int` | native int | the same | none |
| an enumeration | the kind of its underlying type | the same | none |
| `float32`, `float64` | F | the same | none |
| an unmanaged pointer type | native int (F-122) | the same | the same |
| a managed pointer type | & | the same | the same |
| a controlled-mutability managed pointer type | & | the same | none |
| the null type; a reference type; the boxed form of a value type or of a generic parameter | O | the same | the same |
| the boxed form of a class or of a typed reference | none | O | none |
| a method pointer type | none (F-121) | native int | none |
| a generic parameter (F-129); a user-defined value type or typed reference (F-007); `void` | none | the same | the same |

An operand without a kind makes the instruction invalid. A controlled-mutability pointer is
invalid too, whichever kind it has (row 1 of Part 4).

**The types of locations: author 1's answer.** A variable or a field can have a short or
unsigned integer type, `bool`, `char`, an enumeration, `float32` or `float64`. Under the working
choices of the shared definitions a load never leaves one of these on the stack. So the difference
shows in no program under those choices. A first version of the reconciled rules took author 2's answer. It
was changed because the verdicts then depended on two open findings, F-037 and F-042, under whose other
readings an enumeration over `bool` or `char`, or `float64`, is on the stack. With author 1's
answer no verdict of these rules depends on either. When the rules accept, the type they push
is `int32`, `int64`, `native int` or F, even if an operand has one of these types of
locations.

The text for it: "the CLI makes no distinction between signed and unsigned integers on the stack"
(§III.1.5), and "For the purpose of stack operations the bool (§III.1.1.2) and char types are
treated as unsigned 1-byte and 2-byte integers respectively" (§III.1.1.1).

**A boxed type that has no boxed form: author 2's answer.** By ruling R-002
([`RULINGS.md`](../../RULINGS.md)) a reference type and a typed reference have no boxed form. No
instruction pushes one.

Examples in `Add.lean`, `Sub.lean`, `Mul.lean`, `BitAnd.lean`, `Ceq.lean` and `Conv.lean` check
every row but `void`.

## Part 4. Differences of scope and form

| | What each author did | What the library has |
|---|---|---|
| 1 | A controlled-mutability pointer. Author 1 gives it the kind & and rejects it by a clause of its own, in `add`, `sub`, `ceq` and `conv`. In the other five the table rejects every &. Author 2 gives it no kind. | Author 1's. The verdict is invalid either way. |
| 2 | The order of the first conditions. Author 1 has one clause for both operands. Author 2 has one for each, below its two conditions on the uninitialized `this`. | One clause for the depth of the stack, and then one for the marks. A stack that is too short is not reported as holding an uninitialized `this`. |
| 3 | Author 1 separates "each operand has a kind" from "the box admits the instruction". Author 2 joins them. | Two clauses. If the box that applies is marked with a plain cross, the rejection then does not rest on the findings about kinds. |
| 4 | Author 2 writes every table twice, with a proof that the two forms agree. Author 1 writes the tables once, and the reading of three of them for one instruction twice. | Every table twice. |
| 5 | Author 1 records the footnote marks as data. Author 2 has the footnotes in comments. | As data. |
| 6 | Author 2 adds a reading of Table III.5 for the unary `not`, and an index of Table III.8 by every conversion instruction. | The reading for `not` is kept. The index is left for the batch that writes those instructions. |
| 7 | The type that a shaded & box of `add` or `sub` would push. Author 1 gives the type of the pointer operand. Author 2 gives none. | No rule pushes one, since every such box is shaded. The question is kept as F-139. |
| 8 | A user-defined value type or a typed reference. Author 1 cites the sentence of §I.12.1 on "the only built-in operations on them". Author 2 cites nothing for it. Neither records a finding. | The clause cites that sentence, and F-007, which the third draft had raised. |
| 9 | An unboxed generic parameter. Author 1 records a finding under C-2, cited in all nine families. Author 2 records part of a finding, with no convention, cited in two. | F-129, under C-2, cited in all nine. |
| 10 | The informative §I.12.1.4. Author 1 has one finding for it, and author 2 has two. | Two: F-125 and F-126. |
| 11 | The other readings of the finding on `shl`. Author 1 gives three, one for each effect of Table III.5. Author 2 gives two. | Author 1's three, and author 2's reading that only what both tables admit is allowed (F-127). |
| 12 | Only author 1 records what its shared definitions rest on. It also proves that Tables III.4 and III.5 are symmetric, and that `conv` pushes the same types under every reading of the shared definitions that the library defines. | All of these. |

## Part 5. The findings

The table has twenty-one findings: twenty new ones, and F-007, which was raised earlier. Clauses
of the batch cite thirteen of them. Two clauses also cite F-011, an earlier finding that is not
in the table (see Part 2). Each row says which draft raised the question. "Pending" means that
no clause cites the finding; its text says why.

| Finding | Question | Raised by | Cited by |
|---|---|---|---|
| F-007 | Is a user-defined value type or a typed reference invalid as an operand, or only unverifiable? | the third draft | all nine |
| F-120 | May an uninitialized `this` be an operand? | author 2 | all nine |
| F-121 | What kind has a method pointer? | both | all nine |
| F-122 | What kind has an unmanaged pointer kept as its own type? | both | all nine |
| F-123 | How far does the ban on pointer arithmetic reach? | both | `add`, `sub` |
| F-124 | May an unmanaged and a managed pointer be subtracted in both orders? | author 2 | `sub` |
| F-125 | May an integer be added to or subtracted from an object reference? | both | `add`, `sub` |
| F-126 | Must both operands have the same type outside `add` and `sub`? | both | `mul`, `and`, `or`, `xor`, `shl`, `ceq` |
| F-127 | Which table governs `shl`? | both | `shl` |
| F-128 | Does the shading of Table III.4 bind `ceq`? | both | `ceq` |
| F-129 | What kind has a value whose type is a generic parameter? | both | all nine |
| F-130 | May an object reference be converted? | both | `conv` |
| F-131 | May a managed pointer be converted other than by `conv.u`? | author 2 | `conv` |
| F-132 | Does `conv.u2` extend by zeros or by the sign? | both | pending |
| F-133 | Is a shift by exactly the width unspecified? | author 2 | pending |
| F-134 | Is `cgt.un` allowed on two object references? (question E; ruled, R-003) | both | pending |
| F-135 | May `conv.r.un` take a floating-point value? | author 2 | pending |
| F-136 | Does "Sign extend" in Table III.8 hold for `conv.ovf.i8.un`? | author 2 | pending |
| F-137 | Can `conv.u` of a managed pointer throw? | author 2 | pending |
| F-138 | Is pointer arithmetic defined within an object that is not an array? | author 2 | pending |
| F-139 | What does the & that `add` or `sub` gives point to? | author 1 | pending |

## Part 6. Slips in the drafts

These are not readings. The reconciled text corrects them.

- Author 1 gives the effect "accepts more" to a reading that lets `add` and `sub` take an object
  reference as they take a managed pointer. The boxes for a managed pointer are shaded, so the
  reading changes only the verdict. Author 2 has it so.
- Author 1 cites paragraph 6 of §III.1.8 for a sentence in paragraph 5, and sentence 5 of the
  paragraph before Table III.5 for its sentence 6.
- Author 1 cites two passages for one statement on the width of a shift. The two say different
  things, which is finding F-133.
- Author 1 cuts short two quotations, from §II.14.5 and §I.12.3.2.1, before words that bear on
  the question. The words quoted are exact. The library gives the passages in full.
- Author 2 gives one effect to a reading of `shl` that both gains and loses cases.
- Author 2 names F-042, on floating-point types, in clauses of `and`, `or`, `xor` and `shl`.
  Their tables admit no floating-point operand under any reading.
- Each author passes over a doubt without a finding: author 1 the uninitialized `this`, and
  author 2 the value types and typed references of row 8 in Part 4.

The comparison found no inexact quotation of the standard in either draft. Author 2 quotes very
little. It mostly names the place.

## What was checked mechanically

Lean proves that the two forms of every table, of the kind of a type and of the batch's other
helper definitions agree. To see whether the examples would notice a wrong rule, the rules were
changed in one place at a time, and each change was run against that family's examples.

| What was changed | Changes | Noticed by an example |
|---|---|---|
| A condition or a result of a rule, a box as a rule reads it, or the target type or table row of a `conv` form | 611 | 610 |
| A case of the kind of a type | 59 | 59 |

- The one change that no example notices makes `mul` read Table III.2 as `add` does. `mul`
  rejects shaded boxes, and the unshaded boxes are the same for both. So the changed rule is the
  same function, as worked out by hand from the table.
- In the first run, one change to `ceq` was also noticed by no example. An example was added for
  it: a method pointer compared with an `int32`. The counts above include that example, so they
  show the change as noticed.
- A change to the kind of a type counts as noticed if an example of at least one of the nine
  families notices it. Many are noticed by the examples of `add` alone.

**What this does not cover.** The readings of the tables for instructions that have no rule
were not changed: those for `div`, `rem`, `not`, the other comparisons and the other forms of
`conv`. Some of them read boxes that a rule reads too. The actions and footnote marks in the
boxes of Table III.8 were not changed either. The rule for `conv` reads only whether a box
admits the conversion and whether it is shaded, so its examples do not look at them. For all of
these there are the proofs that the two forms agree, which cover the actions and the marks, a
few examples of the readings that have no rule, and the reading against the PDF. The comments
quote the footnotes, leaving out the worked example in footnote 1. The footnotes were checked
by reading. And none of this shows that a rule reads the standard correctly.

## What is argued and not proved

**F-127, the reading in which Table III.5 decides the result of `shl`.** It is the third of the
readings recorded beside the working choice. Under it, an `int32` shifted by a `native int` gives
a `native int` and not an `int32`. The effect is recorded as "rejects something the working choice
accepts". That rests on an argument: it takes the result of `shl` to the later instructions that
may use it, and reads what their sections ask of it. `endfilter` is the case that
decides it. Its section says that the value "shall be of type int32", and that "The
stack shall contain exactly one item (of type int32)." (§III.3.34). On those words as printed, the `native int` is rejected there and the `int32` is accepted. For the other instructions
whose sections settle it, only the kind of rejection changes. For two the text does not settle the
matter: `brtrue`, whose section speaks of "value (of type native int)" (§III.3.18), and `switch`,
whose section gives no type for its value (§III.3.66). `endfilter`, `brtrue` and `switch` all belong
to the batch `branches`. The question has been checked again there, against the rules for the three:
`endfilter` rejects the `native int` and accepts the `int32`, and `brtrue` and `switch` accept both
([the batch `branches`, Part 7](branches.md#three-findings-of-numeric)).

**The findings of the shared definitions.** The rules use the shared definitions on types, which
rest on findings of their own. [`docs/rule-format.md`](../rule-format.md), section 6, says when a
clause cites such a finding.

| Finding | Cited? | Why |
|---|---|---|
| F-011 | by the clause `addresses` of `add` and `sub` | One reading keeps an unmanaged pointer type on the stack. The clause then rejects it. |
| F-032 | no | The rules ask only whether an operand is a controlled-mutability pointer. They relate it to no other type. |
| F-033 | no | The readings differ on the boxed form of a class or a typed reference. No instruction pushes one. |
| F-036 | no | The other reading adds the pointer types and the boxed types to the reference types. Those already have kinds of their own here, except the boxed types of F-033. |
| F-037 | no | An enumeration over `bool` or `char` has the kind int32, and so has the type that the working choice puts on the stack in its place. |
| F-042 | no | F and `float64` have the same kind. Only the name of the type pushed would differ. |

The library proves that a type and the type a load gives for it have the same kind, under each
reading that it defines (`kindOf_intermediate`). For F-033, F-036, F-037 and F-042 it defines
only the working choice, so the proof does not cover their other readings. What the table says of
those four is argued, and not proved.
