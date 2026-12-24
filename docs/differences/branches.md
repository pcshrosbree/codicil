# Differences between the drafts of the batch `branches`

> **TL;DR:** Two authors independently wrote the rules for twenty families of instructions that transfer
> control, from the text of ECMA-335. The drafts differ in 22 places. One is a question on which the
> maintainer decided on 2026-12-22 to make no ruling until its cases have been observed: which types the
> operand of `brtrue` may have (L). Meanwhile the library accepts an
> `int32`, a `native int` and an object reference. For the others the library's answer is given below, with
> its ground: the text, a decision already made or a convention of the project. The answer on a wrong type at
> `ret` (F-209) is to be ruled on with earlier findings. In two places the library goes against both drafts: a
> method pointer at a branch is invalid, and an uninitialized `this` as an operand is unverifiable. The batch
> records twenty-four new findings, F-200 to F-223. Clauses cite nineteen of them. The rules are the first to
> use the shared definitions on exception handling, and cite twelve of the findings on those.

This page records how the lead compared and reconciled the two drafts of the batch `branches` (step 4
of the project), by the procedure in [`docs/process.md`](../process.md), section 3. The families are
`br`, `brfalse`, `brtrue`, `beq`, `bge`, `bge.un`, `bgt`, `bgt.un`, `ble`, `ble.un`, `blt`, `blt.un`,
`bne.un`, `switch`, `ret`, `leave`, `throw`, `rethrow`, `endfilter` and `endfinally`. The maintainer
decides which readings to adopt.

## How to read this page

- **The drafts.** Each of two authors, **author 1** and **author 2**, worked in a sandbox. Neither saw
  the other's draft. Before the drafts, the lead had written a rule for one of the twenty families,
  `leave`, as a demonstration of the format. It is called **the third draft** here. It has no more
  weight than either author's draft, and the reconciled rule replaces it.
- **What the authors were given.** Both authors had the shared definitions on exception handling
  (`Codicil/Exceptions/`) whole. The maintainer decided on 2026-12-21 that they be given them. Those modules
  say which reading each definition follows. They also name four findings of the third draft of `leave`. (A
  *finding* is a recorded question on the text, as explained below.) [`docs/process.md`](../process.md),
  section 2, gives the ground of the decision. So where the two drafts agree on where control may go, that is
  weaker evidence than an agreement reached from the standard alone.
- **How the drafts were written.** Both authors stayed within their sandboxes. The project's advisor, who also
  reads disputed passages independently, audited the records of both. Author 1's notes report no known
  omission from its brief. Author 2's notes say that it used scripts of its own to generate and revise the
  modules, that one clean-up command was refused because it forced a removal, and that no family is
  unfinished. Neither changed a file it was given.
- **Kinds of difference.** A difference of *reading* is one where the two rules give different answers
  on some input: one accepts and the other rejects. A difference of *verdict* is one where both reject
  the same input, one as invalid and the other as unverifiable. A difference of *scope* is one where one
  draft states a condition that the other leaves out. A difference of *form* changes no verdict. The 22
  differences are 9 of reading, 1 of verdict, 2 of scope and 10 of form.
- **Findings.** Each question the text leaves open is a finding, with a number, the reading the library
  follows meanwhile (its *working choice*) and the other readings recorded for it. A *clause* is one
  condition of a rule, or one statement about it, such as `leave.srcCatch`. It cites the findings that
  it depends on. All are on [the page of findings](../generated/by-finding.md).
- **The kind of a type.** The CLI tracks six types of value on the stack: `int32`, `int64`, `native int`, F
  (floating point), O (an object reference) and & (a managed pointer). The *kind* of a type is the one of the
  six that it counts as. [The batch `numeric`](numeric.md), Part 3, defines it.
- **Examples.** Where the page names a Lean module for an example, the example is there, and Lean's
  kernel evaluates it. An example shows what the rule computes. It does not show that the rule reads the
  standard correctly.

## What the two drafts agree on

**Table III.4.** Both authors transcribed the table of operand types for comparisons and branches from the
PDF. The two transcriptions agree in all 36 boxes and in the shading. They also agree, box by box, with the
table that the library has from the batch `numeric`, in `Codicil/Tables/Numeric.lean`. The branches use the
existing table from `numeric` without transcribing it again.

**The rules.** These are the main points on which the two drafts give the same answer:

- The target of a branch, a `switch` or a `leave` is the first byte of an instruction of the method, or
  the instruction is invalid (F-200).
- A branch and a `switch` follow the rules of §I.12.4.2.8.2.7, and `leave` those of §I.12.4.2.8.2.8. An
  instruction that breaks one of these rules is invalid.
- The *ordering branches* are `bge`, `bgt`, `ble`, `blt` and their `.un` forms. All eight are invalid on two
  object references, `bgt.un` among them (F-205).
- A `native int` with a managed pointer is unverifiable for `beq` and `bne.un`, and invalid for the
  eight ordering branches.
- The footnote of Table III.4 on pointers into one array adds no condition (F-206).
- `switch` takes an `int32`, an `int64` or a `native int`, and nothing else (F-207).
- `ret` is invalid within a protected block, a filter or a handler, and if the stack holds anything besides
  the value returned (F-208).
- A `ret` in a constructor that has not called another constructor is unverifiable (F-211).
- `throw` takes an object reference, the null type and boxed types included. It may stand anywhere.
- `rethrow` stands in a catch handler, and in no handler and no filter nested in that catch handler
  (F-060, F-061).
- `endfilter` takes an `int32`. A `native int` is invalid (F-214). A second item on the stack is
  unverifiable (F-215).
- `br`, `ret`, `leave`, `throw`, `rethrow`, `endfilter` and `endfinally` do not fall through to the next
  instruction. (F-217 is about `leave`, `endfilter` and `endfinally`.) The target of a `br` or a `leave` may
  still be that instruction.
- No branch, `switch`, `throw` or `endfilter` takes an unboxed generic parameter, a user-defined value type or
  a typed reference as its operand.

## Part 1. The question for the maintainer

The letter continues those of [the batch `objects`](objects.md), which asks questions G, H, J and K. The
letter **M** is not used. It was kept for a candidate question, on returning a managed pointer, a typed
reference or another byref-like value. The text settled that without the maintainer. It is finding F-210,
in Part 4.

### Question L. The operand of `brtrue` (finding F-204)

**The question.** Which types may the operand of `brtrue` have?

**The text.**

- §III.3.18, on `brtrue`: "The brtrue instruction transfers control to target if value (of type native
  int) is nonzero (true)." It goes on: "If the value is an object reference (type O) then brinst (an
  alias for brtrue) transfers control if it represents an instance of an object". It names no other
  type.
- §III.3.17, on the opposite instruction, `brfalse`: "The brfalse instruction transfers control to
  target if value (of type int32, int64, object reference, managed pointer, unmanaged pointer or native
  int) is zero (false)."
- §III.3.5, on `beq`: "The effect is identical to performing a ceq instruction followed by a brtrue
  target." By §III.3.21, `ceq` pushes an `int32`.
- As to the operand, the Correctness paragraphs of `brfalse` and `brtrue` require only "a minimum of one item
  on the stack". Finding F-203 asks whether an operand of a wrong type makes either instruction invalid, or
  only unverifiable.

**What each draft says.** Author 1 gives `brtrue` the list of `brfalse`. Author 2 accepts an `int32`, a
`native int` and an object reference. Each records another reading, that only the two types §III.3.18
names are allowed. Author 2 also records author 1's.

**An input on which they differ.** `brtrue` on an `int64`, or on a managed pointer: accepted for author
1, invalid for author 2.

**The options, and what each changes.**

1. `int32`, `native int` and O. An `int64`, a managed pointer and an F are invalid.
2. The words of §III.3.18 as printed: `native int` and O. This rejects an `int32` too, such as the
   result of `ceq` or of `ldc.i4.1`. It accepts less than option 1.
3. The types that `brfalse` takes. This adds an `int64` and a managed pointer to option 1, and so accepts
   more.

An unmanaged pointer counts as a `native int` under all three (F-122).

**The text each rests on.** Option 1 rests on §III.3.18 for the `native int` and the object reference,
and on §III.3.5 with §III.3.21 for the `int32`. No sentence says that `brtrue` takes an `int64` or a
managed pointer. By convention C-2 ([`docs/conventions.md`](../conventions.md)) a use that the sources
do not define is invalid. Option 2 rests on §III.3.18 alone. Against it, §III.3.5 supposes a `brtrue` on
the `int32` that `ceq` pushes. Option 3 rests on §III.3.17, and on the relation between the two
instructions: one branches where the other does not. That relation is inferred. No sentence states that
the two take the same types.

**Recommendation.** Option 1, as the working choice. The advisor read the passages independently and agrees.
It rests on the text and on C-2. Convention C-3, for a text that gives no ground to choose, is not used: each
type that option 1 admits has a sentence for it, and the two that option 3 adds have none. Observation request
[OR-034](../../observations/requests/OR-034.md) asks for a record of what implementations do with cases that
separate the three options.

**In the library meanwhile.** Option 1. By the maintainer's decision of 2026-12-22 it stands until the cases have been
observed. The clause `brtrue.operand` cites F-204. An example in `Codicil/Families/Brtrue.lean` checks
each of the six kinds.

**Decision (2026-12-22).** No ruling. The working choice, option 1, stands until the cases of request
OR-034 have been observed. The request is approved as written.

## Part 2. Where the library goes against both drafts

These are the two points on which the two authors gave the same answer and the library gives another. Each
follows the working choice of an earlier batch for the same question. Neither is a ruling. The first stands
until the cases of observation requests [OR-023](../../observations/requests/OR-023.md) and
[OR-036](../../observations/requests/OR-036.md) have been observed, by the maintainer's decision of
2026-12-22. The second stands until the cases of request
[OR-019](../../observations/requests/OR-019.md) have been observed.

### A method pointer at a branch is invalid (finding F-121)

**Both drafts** count a method pointer as a `native int`, and accept it wherever a branch or a `switch`
accepts one. Each author recorded the question as a finding.

**The library** gives a method pointer no kind. So every conditional branch and `switch` on one is invalid.
This is the working choice of finding F-121. The finding is question D of [the batch `numeric`](numeric.md),
on which the maintainer has made no ruling. The passages for and against are on that page. They are about the
operand tables, and nothing in the sections of the branches adds to them. The question is the same one, so the
answer has to be the same. If the maintainer decides question D for another option, these rules change with
those of `numeric`.

`throw` and `endfilter` reject a method pointer whatever its kind, since they reject a `native int`.

Examples in the module of each conditional branch and of `switch` check the rejection. Request
[OR-036](../../observations/requests/OR-036.md) has cases for `brfalse` and `beq`.

### An uninitialized `this` as an operand is unverifiable (finding F-202)

**Neither draft** has a condition on this. Author 1 does not mention the question. Author 2's notes leave
it to the analysis of the whole method. So both rules accept `brfalse` on the `this` of a constructor
before the base class constructor is called.

**The library** has a clause, `initialized`, in six families: `brfalse`, `brtrue`, `beq`, `bne.un`,
`throw` and `ret`. The lead added it. §III.1.8.1.4 says: "No operations can be performed on an
uninitialized this except for storing into and loading from the object’s fields." The clause follows the
working choice of question A of [the batch `loads-stores`](loads-stores.md): an instruction that takes
the value as an operand is an operation on it. The maintainer decided on 2026-12-21 that this choice
stands until its cases have been observed. `ceq` already follows it (F-120), and §III.3.5 says that `beq`
has the effect of a `ceq` followed by a `brtrue`.

The eight ordering branches, `switch` and `endfilter` need no such clause. They reject every object
reference as invalid.

**For `ret` the clause makes no difference to a valid method.** Only a constructor has an uninitialized
`this`, and §II.10.5.1 says that an instance constructor "shall not return a value". The clause says so in
its own record, and F-202 says so too. The clause is there so that the rule for `ret` treats its operand
as the other rules treat theirs.

F-202 records two other readings: that testing or throwing the reference is allowed, which is what the rules
of both drafts do, and that the instruction is invalid. Examples in the six modules run each rule with an
operand marked as an uninitialized `this`. Request [OR-037](../../observations/requests/OR-037.md) has cases
for `brfalse` and `throw`.

## Part 3. Differences that existing decisions cover

### The verdict of a value that does not suit `ret` (finding F-209, with F-001, F-021 and F-109)

**Why it is covered.** Findings F-001, on the arguments of a call, F-021, on `stloc`, and F-109, on
`starg`, ask whether a value of the wrong type makes the instruction invalid or only unverifiable. They
are to be ruled on together. `ret` raises the same question, and is to be settled with them.

**What each draft says.** §III.3.57, Verifiability: "Verification requires that the type of retVal is
verifier-assignable-to the declared return type of the current method." Author 1 has this one condition, and a
failure is unverifiable. Author 2 has a second condition, which it checks first. The value must have the same
basic type as the return type, apart from an `int32` for a `native int` and the reverse, or the instruction is
invalid. Author 2 rests that on the Description, by which the return type "determines the type of value to be
fetched from the top of the stack".

**Inputs on which they differ.**

- An `int64` returned from a method that returns `int32`: unverifiable for author 1, invalid for author 2.
  This is the one difference of verdict in the batch.
- A boxed generic parameter with the constraint `int8`, returned from a method declared to return `int8`:
  accepted for author 1, invalid for author 2. This is a difference of reading. Author 2's second condition
  rejects the value, although verifier-assignable-to holds.

**The library** takes author 1's answer, by convention C-1. The words "determines the type of value" name
no type, and no level of type at which the two must agree. F-209 records author 2's reading with both of
its effects. Examples in `Codicil/Families/Ret.lean` check an unrelated class, a `native int` returned as
a class, and the boxed parameter.

### Operands of the types of locations (findings F-037 and F-042)

For some declared types, a load puts a value of a different type on the stack; among them are the short
integers, `bool` and `char`, the enumerations, and `float32` and `float64`. Four differences of reading are
about an operand that still has such a type. Author 1 gives it the kind that it would have after a load.
Author 2 takes the stack to hold no such type, and gives it no kind. Under the working choices of the shared
definitions no load leaves one there.

The batch `numeric` met the same difference, and took author 1's answer. [Its page](numeric.md), Part 3,
gives the reason. The rules here use its function from types to kinds. Examples in the modules of the
conditional branches check a `bool`.

## Part 4. Differences that the text or a convention settles

| Input | Author 1 | Author 2 | The library, and why | Example in `Codicil/Families/` |
|---|---|---|---|---|
| `ret` of a managed pointer | accepted | unverifiable | Unverifiable (F-210), as below. | `Ret.lean` |
| `ret` of a typed reference or of another byref-like value | accepted | unverifiable | Unverifiable (F-210), as below. | `Ret.lean` |
| `ret` of an unmanaged pointer derived from `this`, as below | invalid | accepted | The rule has no condition on the escape of `this` (F-213), as Part 5 says. | none |
| a branch, a `switch` or a `leave` into a sequence that creates a delegate, not at its start | no condition | unverifiable | Unverifiable, as below. | every branch, `Switch.lean`, `Leave.lean` |
| a conditional branch or a `switch` that breaks a rule on fall through | no condition | invalid | The rule has no such condition, as Part 5 says. | none |

**The input on the escape of `this`.** The module opts in, at version 11 or above
(`System.Runtime.CompilerServices.RefSafetyRulesAttribute`). An instance method of a value type, which is no
property accessor, is declared to return `int32*`, and returns an `int32*` derived from `this`, so `this`
escapes. The `ret` stands in no protected block, filter or handler, with only the returned value on the stack.
The exemption by annotation does not hold: neither the method nor any method it overrides has
`System.Diagnostics.CodeAnalysis.UnscopedRefAttribute`. The exemption by residence does: the instance resides
in stack-allocated storage. Author 1's rule rejects the `ret` as invalid, and author 2's accepts it, so the
difference is one of reading. The return type matters here. If the method were declared to return `int32&`
and returned an `int32&`, author 2's rule would reject the `ret` too, as unverifiable, by its condition on
returning an address.

**Returning an address (F-210).** §I.8.2.1.1 says: "Using a managed pointer type for the return type of
methods (§I.8.6.1.5) is not verifiable (§I.8.8)." The augments document (the .NET runtime project's addendum
to ECMA-335) replaces the sentence before this one, and leaves this one as it is. Author 1 does not cite it.

§III.1.8.1.2.1 says two things that do not fit easily: "calls upon such methods are not verifiable", and
"When returning byrefs, verification is done at the return site, not at the call site." Its rationale
says that some of these returns are "perfectly verifiable", and that tracking which ones "is a burden, and
therefore not included in this standard". An unverifiable `ret` agrees with §I.8.2.1.1, with the second
sentence and with the rationale. What the first sentence says of the call is for the batch
`calls-prefixes`, and is finding F-023.

For a typed reference two passages have to be read together. The 6th edition says that the type shall not
be used as a "return value" (§I.8.6.1.3). The augments document removes that. Its new text for §I.8.6.1.1
lists "return values" among the uses of the type. It also says that typed references "have the same
restrictions as normal byref-like types", and those "have the same restrictions as byrefs". So the return
is correct CIL, and unverifiable.

The advisor read the passages independently, and agreed that the text gives ground for this. F-210 records
three other readings: author 1's; that a pointer shown to outlive the method may be returned; and that the
`ret` is invalid. The rule is told, by an input, whether the return type is a byref-like type other than the
typed reference. Request [OR-035](../../observations/requests/OR-035.md) has cases.

**A branch into the creation of a delegate.** §III.1.8.1.5 says: "The verification algorithm shall fail if a
branch target is within these instruction sequences (other than at the start of the sequence)." Every
instruction with a target has the clause `delegate`. Which addresses lie within such a sequence is an input.
The rule for `newobj` states the same condition from the sequence's side: no branch targets an instruction of
the sequence after its first (`newobj.noBranch`). Whether a `leave` counts as a branch here is F-218. Author 2
raised that, and answered yes.

## Part 5. What the rules do not test, and why

- **The escape of `this` (F-213).** In a module that opts in, the augments document (§III.1.7.7.1) says that
  `this` of an instance method of a value type shall not escape the method, unless one of two conditions
  holds. Returning it is one way to escape. Whether a value comes from `this` is a fact about the data flow of
  the whole method. The second condition is about where the instance resides, and that is a fact of run time.
  Author 1's `ret` has one input for all of this: that `this` escapes, in a module that opts in, and that the
  exemption by annotation does not hold. It does not count the exemption by residence. Author 2's has four
  separate inputs: whether the module opts in at version 11 or above, whether `this` escapes, and whether each
  of the two exemptions holds. The library's rule takes no such input. A clause of `ret` records the passage,
  and says that the question is not asked. The condition is for a judgment on a whole method. The judgments
  written since do not state it: by the maintainer's decision on question Z of
  [the batch `method-marks`](method-marks.md), the library follows no origin of a managed pointer for now
  (findings F-213 and F-340).
- **The rules on fall through.** A note in §I.12.4.2.8.2.7 says: "Since the conditional branches and switch
  have a fall-through case, they shall also obey the rules for fall through." Author 2 states three of
  those rules as clauses of these families. Author 1 leaves them to the judgment on a whole method. The
  library does as author 1 does. The rules bind every instruction that can fall through, in the same way,
  and no rule of the library states them. The clause on the result of each of these families says what is
  left out.
- **Facts about a constructor.** Whether the operand is an uninitialized `this`, and whether a constructor has
  called another constructor, are inputs. The state does not carry them. The judgment `method-marks`, written
  since, says what they are, and the rules are given them where a whole method is followed
  ([`Codicil/Method/Joined.lean`](../../Codicil/Method/Joined.lean)).
- **The exception table.** The rules take the table as given. They do not check it against §I.12.4.2.7.
  This matters for F-005, F-075 and F-076 (Part 7).
- **Values.** The rules do not ask which way a branch goes, whether the value of `endfilter` is 0 or 1
  (F-216), or whether two managed pointers point into one array (F-206). The types on the stack do not
  show it.

## Part 6. The findings of the batch

"Pending" means that no clause cites the finding; its text says why. "The ordering branches" are `bge`,
`bgt`, `ble`, `blt` and their `.un` forms.

| Finding | Question | Raised by | Cited by |
|---|---|---|---|
| F-200 | Is a branch to a bad target invalid? | both | every branch, `switch`, `leave` |
| F-201 | May a value type or a typed reference be the operand, where no table is read? | author 1 | `brfalse`, `brtrue`, `switch` |
| F-202 | May an uninitialized `this` be the operand? | the lead | `brfalse`, `brtrue`, `beq`, `bne.un`, `throw`, `ret` |
| F-203 | Is `brfalse` or `brtrue` invalid on an operand outside the types it permits, or only unverifiable? | author 2 | `brfalse`, `brtrue` |
| F-204 | Which types does `brtrue` take? (question L) | both | `brtrue` |
| F-205 | Is `bgt.un` allowed on two object references? | both | `bgt.un` |
| F-206 | Must two managed pointers point into one array? | both | the ordering branches |
| F-207 | Which types does `switch` take? | both | `switch` |
| F-208 | Is a `ret` that leaves items on the stack invalid? | author 1 | `ret` |
| F-209 | Is a value of the wrong type at `ret` invalid? | both | `ret` |
| F-210 | May verifiable code return a managed pointer or a byref-like value? | both | `ret` |
| F-211 | Is a constructor that returns too early invalid? | both | `ret` |
| F-212 | May the constructor of `System.Object` return without calling another constructor? | author 2 | `ret` |
| F-213 | What does `ret` make of a `this` that escapes? | author 1 | `ret` |
| F-214 | Is `endfilter` invalid if its value is no `int32`? | author 1 | `endfilter` |
| F-215 | Is an `endfilter` with more than one item on the stack invalid, unverifiable or accepted? | both | `endfilter` |
| F-216 | Must the value of `endfilter` be shown to be 0 or 1? | author 2 | `endfilter` |
| F-217 | Does control also pass from `leave`, `endfilter` or `endfinally` to the next instruction, as if it fell through? | both; `leave` by author 1 | `leave`, `endfilter`, `endfinally` |
| F-218 | Is `leave` a branch, for the creation of a delegate? | author 2 | `leave` |
| F-219 | Does §I.12.4, item 5, on the stack after an unconditional transfer, still stand? | both | pending |
| F-220 | Is a short value truncated at `ret`? | author 2 | pending |
| F-221 | Does `bge` compare integers by `clt` or by `clt.un`? | author 2 | pending |
| F-222 | May a path end with a `rethrow`? | author 2 | pending |
| F-223 | Are `bne` and `bne.s` names of `bne.un` and `bne.un.s`? | author 2 | pending |

F-219 and F-222 were pending when this table was written. Since 2026-12-23 clauses of the judgment on
control flow in a whole method cite them ([its differences](method-flow.md), Part 4).

F-203, F-209 and F-214 name convention C-1. F-201, F-204 and F-207 name C-2. None names C-3.

The clauses of the batch also cite earlier findings: the four of the third draft of `leave` (F-004, F-005,
F-010 and F-020), five of the batch `numeric` (F-007, F-121, F-122, F-126 and F-129), and twelve on
exception handling (Part 7). They also cite F-224, which is not among the twenty-four in the table. It was a
part of a finding of `numeric` until 2026-12-22 (Part 7). The clause of `ret` on verifier-assignable-to cites fifteen on the shared
definitions of types.

## Part 7. Findings of other modules that changed

### Three findings of `numeric`

- **F-126**, on operands of different types. It now covers the branches on two operands as well, since
  they read the same table as `ceq`. Neither author of this batch raised it. The reconciled text adds it
  so that `beq` and `ceq` rest on the same finding.
- **F-127**, on the table that governs `shl`. One of its other readings gives a `native int` where the working
  choice gives an `int32`. The effect turns on what later instructions make of the result. Its text said that
  some of their rules were not written. It now says what they do. `endfilter` rejects the `native int` and
  accepts the `int32`. `brfalse`, `brtrue` and `switch` accept both. For `beq` and `bne.un`, as for `ceq`, it
  matters which of the two types an operand has only if the other operand is a managed pointer.
- **F-134**, on two boxes of Table III.4. It was cited by no clause. It asked two questions. The first,
  about `cgt.un`, is question E of [the batch `numeric`](numeric.md), and still no rule depends on it. The
  second is whether the signed ordered comparisons are allowed on two managed pointers. `bge`, `bgt`,
  `ble` and `blt` depend on that. F-134 was divided on 2026-12-22, when question E was ruled. It keeps the
  first question. The second is now finding F-224, which is open, and the clause `table` of the four
  branches cites it.

### The findings on exception handling, F-060 to F-080

These were recorded with the shared definitions. No rule used those definitions, so no clause cited them,
and a theorem in the library said that all of them were uncited. It is no longer true, and it has been
removed. A theorem over the whole library still checks that every finding is either cited or says why it is
not, and never both.

**Cited now:**

| Finding | Question | Cited by |
|---|---|---|
| F-060 | May a `rethrow` stand in a handler nested in the catch handler? | `rethrow.notEmbedded` |
| F-061 | May it stand in a filter within the catch handler? | `rethrow.notInFilter` |
| F-066 | May a block within another share its start or its end? | `rethrow.notEmbedded`, `rethrow.notInFilter`, `endfinally.innermost`, `leave.srcProtected`, `leave.srcCatch` |
| F-072 | Must the stack be empty where a branch enters a protected block? | the clause `protectedTarget` of every branch and of `switch` |
| F-073 | May a branch enter a protected block at its first instruction? | the same |
| F-074 | Is a filtered handler a catch handler for `rethrow`? | the three conditions of `rethrow` |
| F-075 | What is the innermost enclosing block? | `endfinally.innermost` |
| F-076 | What does an "enclosing protected block" enclose, in source rule 2 of `leave`? | `leave.srcProtected` |
| F-077 | Which handlers are associated with a shared protected block? | `leave.tgtProtected` |
| F-078 | Does the permission of §III.3.46 override the other rules for `leave`? | the five conditions of `leave` on exception handling |
| F-079 | Must a finally or fault handler end in `endfinally`? | `throw.anywhere` |
| F-080 | Is a `rethrow` outside a catch handler invalid? | the three conditions of `rethrow` |

**Still uncited:**

- F-062, F-064, F-065, F-067, F-068, F-069 and F-070 are about when a method's exception table is allowed.
  That is a condition on a whole method.
- F-063 is about what an entry of the table holds. The form of the data fixes that before any instruction
  is looked at.
- F-071 is about the restrictions on fall through, which are for the judgment on a whole method too.

That was so when this page was written. Since 2026-12-23 clauses of the judgment on control flow in a
whole method cite all of these but F-063 ([its differences](method-flow.md), Part 4).

**F-078 and the five conditions of `leave`.** §III.3.46 says that "it is valid from within a catch block to
use a leave instruction to transfer control to any instruction within the associated try block". The working
choice is that this permission does not override the rules for the other blocks around the source or the
target. Its other reading gives the permission priority. Read to the letter, that reading would accept a
`leave` that any of the five conditions rejects. So all five clauses cite F-078. Two had the citation from the
start, and the finding gives a case for each: the `leave` at EX4 of Example 3 in §I.12.4.2.8.2.9
(`leave.srcCatch`), and one into the middle of a nested protected block (`leave.tgtProtected`). The other
three were added after the third of the reads described below. Each has an example with a table on which that
clause alone rejects the `leave`. Those three tables meet the library's conditions on an exception table,
which the examples in `Codicil/Families/Leave.lean` check too:

| Clause | The `leave` that it alone rejects |
|---|---|
| `leave.srcProtected` | from a protected block nested in the catch handler, into the middle of the protected block associated with that handler |
| `leave.tgtHandler` | from the catch handler, into a handler nested in its associated protected block |
| `leave.srcSealed` | from a finally handler nested in the catch handler, to the protected block associated with that catch handler |

For the third, the sentence just before the permission speaks against the other reading: "It is not valid to
use a leave instruction to exit a finally block." The finding says so.

**F-075 and F-076 are cited although no table that §I.12.4.2.7 allows is known to separate their readings.**
By an argument of author 1 of the shared definitions, the readings of each differ only on tables in which two
blocks overlap and neither lies within the other. §I.12.4.2.7 forbids such a table. A clause cites a finding
where its readings differ on an input that a valid program can supply, or on one whose validity the sources do
not settle ([`docs/rule-format.md`](../rule-format.md), section 6). The second case applies here. F-068 leaves
open whether a table that breaks those rules makes the method invalid, or only unverifiable. Each of the two
findings now says so. The same holds of F-005, which `leave.srcCatch` cites. Examples in `Endfinally.lean` and
`Leave.lean` show what the rules do on such tables.

## Part 8. `leave`

**What the reconciled rule replaces.** The third draft took the target as an address. It had an exception
table and a form of the five conditions of its own. The reconciled rule takes the offset, and counts the
target from the next instruction. It uses the library's exception table, and the definitions `leaveSource1` to
`leaveTarget2` of `Codicil/Exceptions/Flow.lean`. It has two new clauses: `offset`, that the offset fits the
form, long or short, and `delegate`, on the creation of a delegate. The second makes `leave` unverifiable
where the third draft and author 1 have no condition.

**Its four findings.** F-004, F-005, F-010 and F-020 keep their numbers, and all three drafts take the working
choice of each. F-010 and F-020 keep their texts. The texts of the other two were corrected after the reads
described below:

- **F-004**, on the verdict of the five conditions. Its working choice said that `leave` "has no further
  verifiability condition". With the clause `delegate` that is not so. It now says that the finding is about
  the five conditions alone, and names F-218 for the other.
- **F-005**, on what a "disjoint" protected block is disjoint from. One reading was listed twice, once for each
  of its two effects. It is now listed once, with both. The finding also names F-068, as said in Part 7. Its
  working choice did not change.

**Old and new conditions.** The examples of the third draft were written again for the library's table, and
the rule gives the same outcome on each. That the old and the new form of the five conditions agree on every
table is not proved. Reading the two side by side shows one place where they can differ: a region that holds
no instruction. F-065 excludes such a region.

## Part 9. Differences of scope and form

Rows 1 and 2 are the two differences of scope, and Part 4 has their inputs. The other ten are differences of
form.

| | What each author did | What the library has |
|---|---|---|
| 1 | A target within a sequence that creates a delegate. Author 1 has no condition. Author 2 has a clause. | Author 2's. |
| 2 | The rules on fall through. Author 1 leaves them to the judgment on a whole method. Author 2 has three clauses. | Author 1's. |
| 3 | A controlled-mutability managed pointer at a conditional branch. Author 1 rejects it by a clause of its own. Author 2 gives it no kind. | Author 1's. The verdict is invalid either way. |
| 4 | A bad target. In author 1's rules it hides the conditions on the stack. Author 2 still checks everything below it, with a number that is the address of no instruction. | Where the rule checks the stack, it does so before looking for the target. So a bad target hides only the conditions that need the target. |
| 5 | The offset. Author 1 takes any integer and tests that the form can hold it. Author 2 takes a number of 8 or 32 bits. | Author 1's. |
| 6 | The shaded boxes of Table III.4. Author 1 tests the shading in all ten branches on two operands. Author 2 tests it in `beq` and `bne.un`. | Author 2's. Lean proves that no box an ordering branch finds is shaded. |
| 7 | The table itself. Author 1 records each box as printed. Author 2 records what the box means for each instruction. | The library's own, from `numeric`, which has the boxes as printed. |
| 8 | The stack of `ret`. Author 1 has one clause for the value and one for what is beneath it. Author 2 has one for the depth. | Author 1's. |
| 9 | `ret` in a constructor. Author 1 has one input. Author 2 has two, and a finding on `System.Object`. | One input, and the finding (F-212). |
| 10 | `endfilter`. Author 1 says in the clause on the type that the value 0 or 1 is not tested. Author 2 has a clause and a finding for that. | A clause and a finding (F-216). |
| 11 | How `ret` decides verifier-assignable-to. Author 1 asks for a decision for every type. Author 2 asks for one for the value on top of the stack. | A decision for the value returned. |
| 12 | The number of targets of `switch`. Neither tests it. Author 1 argues that no method can hold too many. Author 2 leaves it to the decoder. | Author 1's reason, recorded with the clause on the offsets. |

## Part 10. Slips in the drafts

These are not readings. The reconciled text corrects them.

- Author 1's finding on returning a managed pointer says that no text says what is verified there, beyond the
  Verifiability paragraph of `ret`. §I.8.2.1.1 does. The draft and its notes do not cite that section.
- Author 1 cites paragraph 6 of §III.1.8 for text in paragraph 5.
- Author 1 calls one sentence of §III.1.8.1.1 a paragraph.
- Author 2 cites the bans on `leave` in §III.3.34 and §III.3.35 as sources of a clause that does not enforce
  them, and the clause does not say so.
- Author 2 cites the amended §I.8.6.1.1 for making a returned typed reference unverifiable. That text lists
  return values among the allowed uses.
- Author 2 cites an informative list in §II.14.4.2 for the same clause. The list says that managed pointers can
  be returned as values.
- Author 2 rejects as invalid a returned value that its own condition on verifier-assignable-to accepts: the
  boxed parameter of Part 3.
- Author 2 names F-004, on the verdict of a failure, in a clause of `leave` that cannot fail.

The comparison found no quotation in author 1's draft with a wrong word, among those that were checked. One
stops before the end of its sentence, and two have a small letter where the standard has a capital. Author 2
quotes very little. It names the place.

## What was checked mechanically

For the batch's helper definitions that have two forms, Lean proves that the two agree. It also proves that each branch on one or two operands has the rule it shares with its group.

To see whether the examples would notice a wrong rule, each condition of each rule, and each helper, was changed
one at a time. The library was built after each change.

| Module | Examples | Changes | Noticed by an example |
|---|---|---|---|
| `br` | 31 | 10 | 10 |
| `brfalse` | 46 | 14 | 14 |
| `brtrue` | 46 | 14 | 14 |
| `beq` | 57 | 19 | 19 |
| `bne.un` | 57 | 19 | 19 |
| `bge` | 53 | 16 | 16 |
| `bge.un` | 51 | 16 | 16 |
| `bgt` | 53 | 16 | 16 |
| `bgt.un` | 53 | 16 | 16 |
| `ble` | 53 | 16 | 16 |
| `ble.un` | 51 | 16 | 16 |
| `blt` | 53 | 16 | 16 |
| `blt.un` | 51 | 16 | 16 |
| `switch` | 35 | 10 | 10 |
| `ret` | 40 | 14 | 14 |
| `leave` | 51 | 12 | 12 |
| `throw` | 20 | 4 | 4 |
| `rethrow` | 14 | 4 | 4 |
| `endfilter` | 21 | 6 | 6 |
| `endfinally` | 10 | 2 | 2 |
| the shared helpers | 16 | 28 | 28 |
| the three shared rules | none | 3 | 0 |
| **All** | **862** | **287** | **284** |

- The three changes that no example noticed are changes to a shared rule. Each breaks the proof that a
  family's rule is the shared rule. The examples run each family's own rule.
- In the first run, one change to a helper broke only a proof. An example was added for it, and the change was run
  again. The table has the second result.
- All of this, with the change that was run again, was done before the reads described below. No condition of
  a rule has changed since. The examples are counted as they are now, with those added since. Nine of them, on
  finding F-224, were added when F-134 was divided.

**What a reader can check, and what this page only reports.** The examples and the theorems are in the repository.
Building the library checks them. The one-at-a-time changes, the reads and the audit of the authors' records are
reported here, and the repository does not hold their records. None of this shows that a rule reads the standard
correctly.

## Four independent reads

After the reconciliation two readers, who took no part in writing the rules, read them against the standard.
One read the branches and `switch`. The other read `ret`, `leave`, `throw`, `rethrow`, `endfilter` and
`endfinally`, the findings on exception handling and the registry. A third read was made after the corrections
that came of those two, and a fourth after the corrections that came of the third. Five faults had been
planted in each reader's copy, to see whether a wrong rule would be noticed. All twenty were found. The
planted faults were never in the library.

**Apart from the planted faults, no read found a fault in a condition of a rule.** The other points were about
findings, citations, examples and comments. The main ones:

- **Citations.** `throw` no longer cites F-201, since its own Correctness paragraph answers the question.
  `endfilter` no longer cites it either. Three citations of `leave` were dropped, because the finding was about
  another rule for `leave`: F-005 from `leave.srcProtected`, and F-076 and F-077 from `leave.srcCatch`. F-078 was
  added to three clauses, as Part 7 says.
- **Texts of findings.** F-004 and F-005, as Part 8 says. F-209 now names a case in which author 2's second
  condition does reject what verifier-assignable-to accepts. F-210 now tells the ban of the 6th edition on
  returning a typed reference apart from the amended text. F-213 now gives the exemption in full.
- **Examples.** The examples use a made-up method in which every instruction is one byte long. Every branch is
  longer. The text now says so, and `br`, `br.s` and `switch` have examples with true lengths.

One proposal was not taken: to leave F-075 and F-076 uncited, since their readings differ only on tables that the
standard forbids. Part 7 gives the reason.

## What is argued and not proved

- **The effects of the other readings.** Each finding says whether another reading accepts more, rejects more or
  changes only the verdict. The library defines few of those readings, so most of these statements are argued.
- **F-005, F-075 and F-076.** That their readings agree on every table that §I.12.4.2.7 allows.
- **F-078.** That its other reading would accept the three `leave` instructions of Part 7. The library does not
  define that reading. It is read from its words.
- **`leave`.** That the third draft's five conditions and the library's agree, as Part 8 says.
- **The boxed parameter at `ret`.** Author 2's second condition rejects it, and verifier-assignable-to accepts
  it. `box` can put a boxed generic parameter on the stack, and so can `isinst` as the library reads it
  (F-148). No load pushes one (§III.1.8.1.1). No such case was found among values of types that a load does
  leave there. That there is none is not proved.
- **The findings of the shared definitions that no clause of `ret` cites.** The texts of F-039, F-042, F-048 and
  F-050 now argue for the branches and the other transfers of control too that none of their other readings changes
  an outcome. Of these rules only `ret` tests a relation on types: verifier-assignable-to, between the value and
  the declared return type, which is no type that occurs only on the stack. That is what the stores test, and the
  arguments are the same. The other rules ask at most for the kind of an operand, and F and `float64` have one
  kind. The text of F-033 does not mention `ret`. There the argument for the stores carries over by reading. F-032
  is cited by the rules for the calls, for a type that they push. Its text argues that no other rule but
  those for the fields tells its readings apart.
