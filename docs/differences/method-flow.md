# Differences between the drafts of the batch `method-flow`

> *Two authors independently wrote what ECMA-335 asks of a whole method about the flow of
> control and the evaluation stack, beyond what it asks of each instruction. They agree on
> most of it: the conditions on the exception table, how handlers are entered, that an
> instruction is checked again when the state kept for it changes, and that a method is
> accepted only if following it succeeds in every order. Five questions are put to the
> maintainer below, T to X. On T, U and V the drafts give different answers. On W they give
> the same answer to a question that the standard leaves open. On X their arrivals differ,
> though with the stack alone no method is argued to separate them. On 2026-12-23 the
> maintainer decided to make no ruling on any of the five until their cases have been
> observed, and the library follows a working choice on each meanwhile. One consequence
> on which they agree is set out for the
> maintainer too: no method with a tiny header is verifiable. The judgment is stated as
> four clause trees, with 38 clauses and 24 findings. How the trees are put together to
> follow a method is not part of this batch.*

This page records how the lead compared and reconciled the two drafts of the batch
`method-flow`, by the procedure in [`docs/process.md`](../process.md), section 3. The
reconciled judgment is in [`Codicil/Method/Flow.lean`](../../Codicil/Method/Flow.lean) and
on [its generated page](../generated/judgments/method-flow.md). The maintainer decides
which readings to adopt.

## How to read this page

- **The drafts.** Each of two authors, **author 1** and **author 2**, worked alone from the
  standard and the augments document (the .NET runtime project's addendum to ECMA-335).
  Neither saw the other's draft, the rule of any instruction but the example of the format,
  or the findings recorded with the rules.
  [`docs/process.md`](../process.md#what-an-author-is-given) says what they were given.
- **A judgment on a method** is not the rule of an instruction. It is a set of clause
  trees, each checked at its own kind of place. What is kept for an instruction as a method
  is followed is a *frame*: the state of the stack, and one more component that this batch
  carries and does not read; the batch [`method-marks`](method-marks.md) has since said
  what it holds. An *arrival* is control
  reaching an instruction with a frame.
- **Kinds of difference.** A difference of *reading* is one where the two drafts give
  different answers on some method. A difference of *scope* is one where one draft states
  something that the other takes as given. A difference of *form* changes no answer.
- **Clauses and findings.** A judgment is made of named conditions, called *clauses*. Each
  question that the text leaves open is a *finding*, with a number, the reading the library
  follows meanwhile (its *working choice*) and the other readings. All are on
  [the page of findings](../generated/by-finding.md). The new ones are F-305 to F-328.
- **Invalid and unverifiable.** A method that breaks a condition of correct CIL is
  *invalid*. A valid method that the verification algorithm does not accept is
  *unverifiable*.
- **The numbers of the drafts.** Each author numbered its findings from F-401, so their
  numbers and the library's mean different things. This page uses the library's:

| Library | The question, in a few words | Author 1's draft | Author 2's draft |
|---|---|---|---|
| F-305 | May the instruction block be empty? | F-403 | F-433 |
| F-306 | The verdict of restrictions 4 to 6 of §I.12.4 | F-402 | F-421 |
| F-307 | A catch token that names no type | none | F-429 |
| F-308 | What type a catch token may name | none; the draft has no condition | F-408 |
| F-309 | Which methods the localsinit flag binds | F-404 | F-402 |
| F-310 | Whether unreached instructions are bound | F-417 | F-422, F-428 |
| F-311 | Whether control may go to a `tail.` prefix | F-414 | F-416 |
| F-312 | Where a path may end | F-401 | F-423 |
| F-313 | Which instructions reach which handlers | F-410 | F-411 |
| F-314 | The type at the entry of a catch handler | part of F-411 | F-409 |
| F-315 | The stack at a filter and a filtered handler | part of F-411 | F-410 |
| F-316 | The stack at a finally or fault handler | part of F-411 | F-435 |
| F-317 | From where a filtered handler is reached | F-412 | F-412 |
| F-318 | What `leave` and `endfinally` cause | F-413 | F-413 |
| F-319 | Whether an `endfilter` resumes execution | none | F-438 |
| F-320 | Whether one entry is both catch and filtered | none | F-439 |
| F-321 | What the maximum stack is compared with | F-406 | none |
| F-322 | Restriction 5 at the start of a handler | none | F-418 |
| F-323 | Restriction 5: its list, and the earlier branch | none | F-419 |
| F-324 | What is asked where paths meet | F-407 | F-420, F-421 |
| F-325 | The kind of a method pointer | none | F-430 |
| F-326 | A failure to combine the open component | F-408 | F-426 |
| F-327 | Whether an instruction is checked again | F-415 | F-424 |
| F-328 | The order in which a method is followed | F-416 | F-425 |

## What the two drafts agree on

- **The exception table.** Both state the ten conditions of the shared definitions on the
  table, one clause each and in the same order, and that no filter or handler holds the
  first instruction of the method. A failure of any makes the method invalid.
- **The instruction block.** The instructions fill the block, an instruction begins at
  address 0, and an empty block is invalid (F-305).
- **Fall through.** Which instructions can fall through; that control does not fall
  through into a filter or a handler, or out of a protected block, a filter or a handler;
  and that it falls through into a protected block only with an empty stack.
- **Targets and `tail.`** Every address that an operand names is the start of an
  instruction. The instruction after a call with the `tail.` prefix is `ret`. No target is
  an instruction with that prefix, and a branch to the `ret` after it is allowed. A call
  with the prefix falls through to its `ret` (F-277).
- **Where a path may end.** Restriction 6 of §I.12.4 names `ret`, `throw`, `jmp` and a
  call after `tail.`. Both authors read its list as not complete: a path may also end at
  `rethrow` (F-222), `endfilter` or `endfinally` (F-312).
- **Arrivals at handlers.** An instruction that control reaches in a protected block, and
  that is not within a filter, causes an arrival at each entry that covers it, from the
  frame before the instruction, whether or not the instruction can throw and whether or
  not an earlier entry would catch first (F-313). For an instruction within a filter the
  drafts differ (question X). A
  filter and a filtered handler are entered with one `System.Object`, a finally or fault
  handler with an empty stack. A filtered handler is reached from the `endfilter` of its
  filter. An `endfinally` causes no arrival of its own.
- **Where control arrives.** The stack is no deeper than the maximum stack of the
  header, and the object at the entry of a handler counts. A difference of depth where
  paths meet is invalid. Slots that do not merge by §III.1.8.1.3 make an otherwise valid
  method unverifiable. The first frame to arrive is kept as it is.
- **Following a method.** An instruction is checked again when the frame kept for it
  changes (F-327). Since the standard names no order and the merge depends on it, a
  method is accepted only if following it succeeds in every order (F-328, question W
  below). Code that no path reaches is given no stack.
- **The localsinit flag** binds every method, and its absence makes the method
  unverifiable. Part 2 sets out what follows.

## Part 1. Questions for the maintainer

### Question T. Do the conditions that read no state bind code that control never reaches? (finding F-310)

**The question.** Six conditions on an instruction can be checked without knowing the
state of the stack there: its targets are the starts of instructions; a `tail.` call is
followed by `ret`; no target is an instruction with a `tail.` prefix; an instruction that
can fall through is not the last of the method; control does not fall through into a
filter or a handler; and it does not fall through out of a protected block, a filter or a
handler. Do they bind an instruction that no path of control reaches?

**The text.**

- §III.1.7.6: "The target of all branch instruction shall be a valid branch target
  (see§III.1.7.2) within the method holding that branch instruction."
- §III.2.4, Description: "The instruction following the call instruction shall be a ret."
  and "Correct CIL shall not branch to the call instruction, but it is permitted to
  branch to the ret."
- §III.1.7.1, a note: "Unreachable code can appear as the result of machine-generated
  code and is allowed, but it shall always be in the form of properly formed instruction
  sequences."
- §I.12.4.2.8.1, a note: "The determination of validity with respect to fall through can
  be done lexically; no control-flow or data-flow analysis is required."
- §I.12.4, item 6: "Control is not permitted to simply “fall through” the end of a
  method. All paths shall terminate with one of these instructions: ret, throw, jmp, or
  (tail. followed by call, calli, or callvirt)."
- §III.1.8.1.1: the verification algorithm "shall simulate all possible control flow
  paths through the code and ensure that a valid stack state exists for every reachable
  CIL instruction".

**What each draft says.** Each author raises the question, and each takes as its working
choice what the other lists as the other reading.

- *Author 1* checks the six conditions where a state is kept for the instruction, after
  the instruction's own rule has accepted. Verification is about reachable instructions,
  and item 6 speaks of paths.
- *Author 2* checks them at every instruction, in a tree of its own that takes no state.
  The conditions are stated of instructions without a word on reachability, and the note
  on fall through says that no analysis of control flow is required.

**Inputs on which they differ.** `ret` followed by `nop`, in a block of two instructions:
the `nop` is never reached and is the last instruction. Author 1 accepts the method.
For author 2 it is invalid. The same holds of `ret` followed by a branch to an address
that is no instruction. The difference also decides what is said of a method that is
rejected anyway. In `ldarg.0`, `stloc.0`, `nop`, where the argument is an `int64`, the
local variable an `int32` and the `nop` ends the block, the store is unverifiable. Author
1 stops there, and the method is unverifiable. Author 2 also finds the `nop` at the end,
and the method is invalid.

**The options.**

1. All six bind every instruction. This is author 2's reading.
2. All six bind only an instruction that control reaches. This is author 1's reading.
3. The three on fall through bind every instruction, as the note of §I.12.4.2.8.1 says of
   them. The other three bind only an instruction that control reaches.

**What each changes.**

| | Option 1 | Option 2 | Option 3 |
|---|---|---|---|
| `ret`, then `nop` at the end of the block | invalid | accepted | invalid |
| `ret`, then a branch to no instruction | invalid | accepted | accepted |
| `ret`, then `tail.` `call`, then `throw` | invalid | accepted | accepted |
| `ldarg.0`, `stloc.0`, then a final `nop`, where the store is of an `int64` to an `int32` variable | invalid | unverifiable | invalid |
| What the judgment needs | a tree checked at every instruction | nothing more | the same tree, with three conditions |

**The text each rests on.** Option 1 rests on the sentences of §III.1.7.6 and §III.2.4,
which speak of every branch and of the instruction after a call, on the note that
unreachable code is to be "properly formed instruction sequences", and on the note that
fall through is judged lexically. Against it, the first note is informative, and item 6
of §I.12.4 speaks of paths. Option 2 rests on "every reachable CIL instruction". Against
it, that sentence is about the stack state, which these conditions do not read, and the
standard says that validity is "specified on a per-CIL instruction basis" (§III.1.8.1)
and not for paths. Option 3 rests on the note of §I.12.4.2.8.1 covering fall through
only.

**Recommendation.** Option 1 as the working choice. All six are conditions of validity
in both drafts, and the standard states validity of instructions and of the file, and
verification of paths.

**In the library meanwhile.** Option 1. By the maintainer's decision of 2026-12-23 it
stands until the cases have been observed. The six conditions are the clauses of the tree
`lexical`, which is checked at every instruction. Each cites F-310, which records options
2 and 3 and one reading more, which neither author takes: that unreached code is followed
too, from an empty stack, and obeys every condition. That reading rejects more.

### Question U. Where paths meet, is it invalid for two slots of the stack to be of different kinds? (finding F-324)

**The question.** Control arrives at an instruction by two paths, with stacks of the
same depth. In one slot the two stacks hold types of different kinds, as the CLI tracks
kinds on the stack: an `int32` and an `int64`, or an `int32` and a `native int`. The
merge of §III.1.8.1.3 fails for the first pair and succeeds for the second. Is the
method invalid, or is that for the merge alone to say?

**The text.**

- §I.12.3.2.1: "The type state of the stack (the stack depth and types of each element on
  the stack) at any given point in a program shall be identical for all possible control
  flow paths."
- §I.12.4, item 4: "each slot on the stack shall have the same data type at any given
  point within the method body".
- §III.1.8.1.3 merges the two states slot by slot: "if S := T then U=S", and "If the merge
  fails, the verification algorithm shall fail."
- §I.8.7.3, rule 4, makes `int32` and `native int` each assignable to the other: "T has
  intermediate type native int and U has intermediate type int32, or vice-versa."

**What each draft says.**

- *Author 1:* that the depths agree is a condition of validity. The types are for the
  merge, whose failure makes the method unverifiable. The passages of Partition I say of
  the types the CLI tracks what §III.1.8.1.3 makes exact. The draft records author 2's
  reading as the other one.
- *Author 2:* the two stacks must have the same kinds slot by slot, or the method is
  invalid, by the two passages of Partition I. Then the finer types are merged, and a
  failure of the merge makes the method unverifiable.

**Inputs on which they differ.** A method that loads an `int32` on one path and a
`native int` on the other, and then pops the value where the paths meet. Author 1
accepts it: each type is verifier-assignable-to the other, and the merge keeps whichever
was stored first. For author 2 it is invalid. With an `int64` in place of the
`native int`, both reject the method, author 1 as unverifiable and author 2 as invalid.

**The options.**

1. The kinds must be the same, as a condition of validity, and the merge then decides
   verifiability. This is author 2's reading.
2. Only the depth is a condition of validity. This is author 1's reading.

F-324 records two readings more, which neither author takes: that the two slots must have
the same type, so that no merge changes a type, which rejects more; and that a failure of
the merge makes the method invalid too, which changes a verdict only.

**What each changes.**

| | Option 1 | Option 2 |
|---|---|---|
| An `int32` meets a `native int` | invalid | accepted |
| An `int32` meets an `int64`, or an object reference | invalid | unverifiable |
| Two unrelated interfaces meet | unverifiable | unverifiable |
| Which of `int32` and `native int` is stored first | cannot matter in a valid method | decides which is kept (`merge_int32_native`) |

**The text each rests on.** Option 1 rests on the two sentences of Partition I, each with
"shall", read as they stand, with §III.1.8.1.3 as the further and finer condition for
verification. Against it, §III.1.8.1.3 and rule 4 of §I.8.7.3 treat an `int32` and a
`native int` as interchangeable on the stack. Option 2 rests on reading "identical" and
"the same data type" as what the merge then makes exact. Against it, the sentences say
"identical" and name the types of each element.

**Recommendation.** Option 1 as the working choice. It gives each passage something to
say, at its own level.

**In the library meanwhile.** Option 1. By the maintainer's decision of 2026-12-23 it
stands until the cases have been observed. The clause `sameKinds` of the tree `arrival`
compares the kinds of the two stacks slot by slot, and cites F-324. Author 2's draft
compared the kinds of the types as written, so that a `bool` and an `int32` were of two
kinds. The library takes the kind of the intermediate type, the type that a value has on
the stack, so that no two slots differ only in the storage form of one kind. Which kind a
method pointer has here is a question of its own, F-325: the working choice is author
2's, that of a `native int`.

### Question V. What may the token of a catch handler name, and what does the handler receive? (findings F-308 and F-314)

**The question.** A catch handler names a type by a metadata token. May the type be any
type, or only one whose instances can be thrown? And when control enters the handler,
what is the type of the one value on the stack, where the token names a value type?

**The text.**

- §I.12.4.2: "All exception objects are instances of some class (i.e., they can be boxed
  value types, but not pointers, unboxed value types, etc.)."
- §I.12.4.2: "A catch handler that handles any exception of a specified class or any of
  its sub-classes."
- §II.19.3: "This specifies the type of exception object the clause is designed to
  handle".

**What each draft says.**

- *Author 1:* the token must name a type. Which kind of type is not stated. The handler
  receives a value of the type that the token names, as it is. The notes weigh the boxed
  reading for a value type and do not take it, since its effect goes both ways.
- *Author 2:* the type must be an object type or a value type that can be boxed, or the
  method is invalid. A value type arrives boxed. This rejects an interface, which the
  draft lists as another reading, and a generic parameter, which it does not mention.

**Inputs on which they differ.** A catch handler whose token names an interface: author
1 accepts the table, and for author 2 the method is invalid. A catch handler whose token
names `int32` and whose first instruction is `throw`: for author 1 the handler receives
an `int32`, which `throw` cannot take, and the method is invalid; for author 2 it
receives a boxed `int32`, and the `throw` is accepted. With a store to an `int32` local
variable in place of the `throw`, author 1 accepts and author 2 does not.

**The options,** for what the token may name:

1. An object type, or a value type that can be boxed. This is author 2's reading. An
   object type is a class, a delegate type, an array type or a boxed type, and an
   interface is not one (§I.8.9, a note: "Array types, explicitly defined object types,
   and boxed types are object types.").
2. The types of option 1, and interfaces.
3. The types of option 1, and generic parameters, each received in its boxed form.
   Interfaces stay excluded.
4. Any type that the token names. This is what author 1's draft does.

And for what the handler receives where the token names a value type: (a) its boxed
form, author 2's reading; (b) the value type itself, author 1's.

The findings record three readings more, which neither author takes. For the token: only
a named class, so neither a value type nor an array type; or only a type that a TypeDef or
TypeRef token names, so no instantiated generic class. Both reject more. For what the
handler receives: `System.Object` whatever the token names. That rejects a handler that
uses the object as the class named, and accepts one in which the object meets, on another
path, a value of an interface that the class does not implement.

**What each changes.**

| | 1 | 2 | 3 | 4 |
|---|---|---|---|---|
| A catch of an interface | invalid | accepted | invalid | accepted |
| A catch of a generic parameter | invalid | invalid | accepted | accepted |
| A catch of a managed pointer type | invalid | invalid | invalid | accepted |

Under (a) a handler for a value type may use the value as an object reference and may
not store it to a variable of the value type. Under (b) it is the other way round.

**The text each rests on.** Option 1 rests on "instances of some class" and "of a
specified class". Options 2 and 3 rest on the token being a type and on nothing that
excludes those kinds by name. Option 4 rests on the standard stating no condition on the
token's type in §II.19.3. Reading (a) rests on "they can be boxed value types, but not
pointers, unboxed value types"; reading (b) has no passage of its own.

**Recommendation.** Option 1 with (a), as the working choice.

**In the library meanwhile.** Option 1 with (a). By the maintainer's decision of
2026-12-23 they stand until the cases have been observed. The clause `catchTypeSuits` of the tree
`method` cites F-308, which records options 2 to 4 and two narrower readings. The arrival
at a catch handler is made by the clause `throughExceptions` of the tree `instruction`,
which cites F-314.

### Question W. When the order in which a method is followed decides the outcome, which methods are verifiable? (finding F-328)

**The question.** §III.1.8.1.3 merges the state that arrives at an instruction with the
state stored there. The result can depend on which state arrived first, and with three
arrivals so can whether the merge succeeds at all. The standard names no order. Which
methods are verifiable?

**The text.**

- §III.1.8.1.1: the algorithm "shall simulate all possible control flow paths through the
  code and ensure that a valid stack state exists for every reachable CIL instruction",
  and it terminates "Successfully, when all control paths have been simulated."
- §III.1.8.1.3: "If there is no existing stack state, the simulated stack state is stored
  for future use. Otherwise the merge shall be computed as follows and stored to replace
  the existing stack state for the CIL instruction. If the merge fails, the verification
  algorithm shall fail."
- §III.1.8.1: the algorithm "creates a minimum level for all compliant implementations of
  the CLI".

**What each draft says.** Both authors raise the question, and both answer that a method
is accepted only if following it succeeds in every order. Author 2 calls the choice
tentative, since no passage speaks of an order. Both list "accepted if some order
succeeds" as the other reading.

**What is proved.** The laws are in
[`Codicil/Method/Orders.lean`](../../Codicil/Method/Orders.lean).

- The order can decide whether the merge succeeds, in an ordinary program
  (`Orders.order_decides_success`): a class `Left` that implements an interface `Shared`,
  and a class `Other` that does not. With `Left` stored, `Other` and then `Shared` merge
  to `System.Object`. `Shared` and then `Other` do not merge. This holds under either
  reading of question 1 (finding F-028).
- Where both orders succeed, the order can decide which state is stored
  (`Orders.order_decides_result`).
- A case in which the order of the last two of three arrivals decides nothing
  (`classes_orders_agree`): every slot of the three states holds a class type whose base
  classes are class types up to `System.Object`, in a program in which everything a type
  is declared to implement is an interface type. If the merges succeed in one order, they
  succeed with the last two arrivals exchanged, and each slot of either result is
  verifier-assignable-to the same slot of the other. The other orders of three arrivals
  are not treated.

**The options.**

1. A method is verifiable if following it succeeds in every order. This is both authors'
   reading.
2. If it succeeds in some order.
3. If a map of states exists, one for each instruction reached, that every arrival
   leaves unchanged, whether or not the algorithm finds it.
4. If it succeeds in one fixed order, which the library would have to choose.

**What each changes.** Option 1 accepts the fewest methods: a method that it accepts is
accepted under options 2 and 4. How option 3 stands to the others depends on a condition
that the scheme of [`Codicil/Method/Follow.lean`](../../Codicil/Method/Follow.lean) calls
*settling*: an arrival that has been taken in changes nothing if it comes again, and
still changes nothing after another arrival has been taken in. Where arrivals settle, a
successful run in any order leaves a map that every arrival leaves unchanged
(`runs_stable`), so a method accepted under option 2 is accepted under option 3. The
arrivals of this judgment settle under three conditions (`steps_settle` in
[`Codicil/Method/Whole.lean`](../../Codicil/Method/Whole.lean)): every type that a class
or delegate is declared to extend has the kind of an object reference; the test that is
given for verifier-assignable-to is right; and the open component of a frame meets three
conditions of its own. The judgment that has since defined the component, in the batch
[`method-marks`](method-marks.md), is proved to meet them. The other way fails. An
example (`interfaces` in
[`Codicil/Method/Whole/Examples.lean`](../../Codicil/Method/Whole/Examples.lean)) has
such a map, and no order of the visits follows it to an end with frames kept: every
order that ends is stopped, and one is. Two interfaces that require a third meet there;
they do not merge (finding F-035), and the map keeps the third. So option 3 accepts a
method that option 1 rejects. The rule of the instructions in the example is made up;
the merge is the library's. The scheme also proves, under a second condition, which
compares what instructions and arrivals do at smaller and larger frames, that a method
with such a map is never stopped when it is followed (`runs_not_stopped`). The steps of
the same example meet that second condition for no relation between frames
(`interfaces_not_monotone`). Its steps are its made-up rule, its test and the arrival
tree together, so this is not a statement about the merge alone. The scheme does not
prove that following ends.

Under option 1 an implementation that follows the algorithm in any order accepts every
verifiable method. Under option 2 an implementation that follows one order can reject a
verifiable method, so it would have to try the others. Under option 4 the library must
fix an order that the standard does not give. Under option 3 the judgment is no longer
that of an algorithm: the scheme's checker decides whether a map that is supplied is
stable, and whether one exists is a further question.

**The text each rests on.** Option 1 rests on the algorithm being "a minimum level for
all compliant implementations" and on the standard giving no order: a method that every
implementation must accept has to succeed whichever order an implementation follows. The
words "all possible control flow paths" speak of paths, and not of the order in which
they are followed. Option 2 rests
on the same silence, read as leaving the order to the implementation. Option 3 rests on
"ensure that a valid stack state exists for every reachable CIL instruction". Against
it, §III.1.8.1.3 says that the algorithm "shall fail" where a merge fails. Option 4 has
no passage.

**Recommendation.** Option 1 as the working choice, which is also what both authors
chose. The answer to question U does not remove the question: under option 1 of question
U an `int32` can no longer meet a `native int` in a valid method, but the types of the
counterexamples above are all object references, which are of one kind. The answer to
question 1 (F-028) bears on it, since the two readings of the closest common supertype
merge different pairs.

**In the library meanwhile.** Option 1. By the maintainer's decision of 2026-12-23 it
stands until the cases have been observed, the judgment has been joined to the rules of
the instructions, and it has been examined whether following a method ends. The judgment
has since been joined to the rules
([`Codicil/Method/Joined.lean`](../../Codicil/Method/Joined.lean)); the cases have not
been observed. Whether following a method ends has been examined
([`Codicil/Method/Follow/Ends.lean`](../../Codicil/Method/Follow/Ends.lean),
[`Codicil/Method/Whole/Ends.lean`](../../Codicil/Method/Whole/Ends.lean)). It is proved to
end, in every order of the visits and within a number of visits that can be computed
beforehand, under four conditions: the test for verifier-assignable-to is right; no class
or delegate is declared to extend a managed pointer (a controlled-mutability pointer does
not count as one for this condition); the types that the rules of the
instructions give for the method, and those with which its filters and handlers are
entered, lie in a finite list that has the base class of each of its types; and what is kept besides the stack has a bounded rank that every change raises,
with rules that keep it in step with the stack.
Under them `Accepted` is exactly "obeys the conditions that are asked at every
instruction, and is stopped in no order", and every method is accepted or rejected. Two
methods with made-up rules are proved never to be finished by the solver: one whose test
is wrong, and one whose types lie in no finite list. For the rules of this library the
finite list is proved ([`Codicil/Method/Joined/Ends.lean`](../../Codicil/Method/Joined/Ends.lean)):
no rule of the first slice builds a larger type out of one on the stack. So following a
method of real instructions ends, in every order and within a number of visits that is
computed from what is given of the method, under two conditions: the test for
verifier-assignable-to is right for every two types, and no class or delegate is declared
to extend a managed pointer of either kind, a controlled-mutability one included, which is
more than the condition above. A method of twenty real instructions with a wrong test is
proved never to be finished by the solver. Under the two conditions a method is accepted,
or rejected, or stopped only at judgments on types that the procedure does not settle.
With a right test, more fuel than that number of visits, and where every type that a class or
delegate is declared to extend is of the kind of an object reference, the solver ends on every accepted
method with frames kept, and they are a certificate
([`Codicil/Method/Joined/Complete.lean`](../../Codicil/Method/Joined/Complete.lean)). The
converse fails, and its example bears on this question: a method of ten real instructions,
with a right test, in which a class, System.Object and an interface meet at one address.
One order of the arrivals follows it to the end, and another is stopped, so that it is not
accepted under option 1 although the solver keeps frames for it.
**Not proved:** anything for a test that is only sound where it answers, as the test of
the command-line driver is. F-328
records the failed law (that the order decides
nothing) and option 1 as the working choice. No clause of the four trees cites it: the
trees are put together in [`Codicil/Method/Whole.lean`](../../Codicil/Method/Whole.lean),
by definitions and not by clauses. That module states option 1 as `Accepted`: every
instruction obeys the conditions that are asked at every instruction, following ends in
some order, and it is stopped in none. Where some order could go on without end,
`Accepted` says nothing of that order, so it is not quite "succeeds in every order";
following does not end for every rule and test, as the two examples show; for the rules
of this library it ends under the two conditions above. The module also states option 3, as
`Certified`, and proves how the two stand to each other.

### Question X. Two arrivals that the stack alone cannot tell apart (findings F-313 and F-318)

**The question.** (i) An instruction lies within a filter, and the filter lies within
the protected block of an outer entry of the exception table. Does an exception at that
instruction cause an arrival at the outer entry's handler? (ii) A `leave` exits a
protected block that has a finally handler. Does the `leave` cause an arrival at the
handler, besides the arrival that every instruction of the block causes through the
exception mechanism?

**The text.**

- §III.3.34: "If an exception is thrown inside the filter block, it is intercepted and a
  value of exception_continue_search is returned."
- §III.3.46: "The leave instruction empties the evaluation stack and ensures that the
  appropriate surrounding finally blocks are executed."

**What each draft says.**

- *Author 1:* (i) no arrival from an instruction within a filter; (ii) the `leave`
  causes an arrival at each finally handler it exits, from the state that the `leave`
  gives its target, with an empty stack.
- *Author 2:* (i) an arrival from every instruction of a protected block, within a
  filter or not; (ii) no arrival from the `leave` itself: the handler is reached through
  the exception mechanism, from the state before the `leave`.

**What separates them.** No verdict, in a judgment that keeps only the stack. For (i),
the instruction that brought control into the inner protected block, and so to its
filter, lies in the outer protected block too, and has already caused an arrival at the
outer entry. For (ii), the `leave` itself lies in the protected block, and has already
caused an arrival at the finally handler through the exception mechanism. The further
arrivals bring the same stacks as those already made. This is argued and not proved. The
lists of arrivals do differ, and so does what the judgment carries besides the stack,
which a later batch is to state: for example, whether `this` has been initialized in a
constructor when the handler is entered. Through that component author 2's reading of (i)
can reject more, and author 2's reading of (ii) can accept more.

**The options.** For (i): no arrival (author 1), or an arrival (author 2). For (ii): an
arrival from the `leave` (author 1), or none (author 2).

The two findings record six readings more, which neither author takes: that only an
instruction that can throw causes such arrivals; that a handler which an earlier entry
always takes first is not reached; that the frame after the instruction arrives as well;
that every filter and handler of the table is entered, reached or not; that an
`endfinally` causes arrivals of its own; and that the target of a `leave` is reached only
if each finally handler between can complete.

**The text each rests on.** For (i), "it is intercepted" says that the exception does
not leave the filter, and the search continues for the exception that the filter was
asked about, which the protected block's own instructions already account for. For
(ii), "ensures that the appropriate surrounding finally blocks are executed" describes
control passing from the `leave` to the handlers.

**Recommendation.** Author 1's reading on both, as the working choice.

**In the library meanwhile.** Author 1's on both. By the maintainer's decision of
2026-12-23 they stand until the batch that says what the open component of a frame holds
has been reconciled and the cases have been observed. The clause `throughExceptions` makes
no arrival from within a filter and cites F-313. The clause `fromLeave` makes the arrival
at each finally handler and cites F-318. Each finding says that with the stack alone no
method separates the readings.

**Since then.** The batch [`method-marks`](method-marks.md) is reconciled, and says what
the component holds: whether a constructor has still to be called on `this`, and two
flags for each value on the stack. With that component neither point is separated either,
as far as is argued. A filter or a handler is entered with what is owed in the frame
from which control enters, and with new flags. For (ii), a `leave` does not change what
is owed (`owed_after` in
[`Codicil/Method/Marks/Laws.lean`](../../Codicil/Method/Marks/Laws.lean)); so the arrival
from the `leave` brings what the arrival through the exception mechanism has brought.
For (i), an instruction within a filter can end what is owed and cannot start it. So a
further arrival from within the filter brings no debt that the outer handlers have not
received already from the instruction that entered the filter. Those two facts about the
functions are proved or plain from their definitions. The conclusion, that neither
change of the arrivals changes a verdict, is argued by hand. One of the six further readings
does change a verdict with this component: an `endfinally` that causes arrivals of its
own (finding F-318 has the method).

## Part 2. A consequence on which the drafts agree: no method with a tiny header is verifiable

Both authors read the requirement of the localsinit flag as binding every method, and
the library follows them (clause `localsInit`, finding F-309). §III.1.8.1.1 says:
"Furthermore, verifiable methods shall have the localsinit bit set, see Partition II
(Flags for Method Headers)." The flag is one of the flags of a fat header, which §II.25.4.4
calls "valid only for the Fat format". A tiny header has no flags, and a method with a
tiny header has no local variables (§II.25.4.2: "No local variables are allowed").

So under the working choice **no method with a tiny header is verifiable**, though it has
no local variable that could be read before it is assigned. Both authors say so. Neither
puts it to the maintainer as a question, and their working choices agree, so it is not a
question of this page. It is set out here because of what it would mean for a comparison
with implementations: the format allows a tiny header to a method that has no local
variables, and such a method reads none.

F-309 records four other readings, each of which accepts more: only a method that has
local variables or allocates local memory is bound; a method with a tiny header is
exempt; only an instruction that accesses a local variable is unverifiable, and not the
method; or a proof that every variable is assigned before it is read may stand in for
the flag. The last is option 3 of question S of [the batch `ldloc`](ldloc.md). Option 2
of that question lets a proof serve at a single load (finding F-006) and still asks the
method for the flag. A ruling on question S that speaks of the flag would do well to say
which methods it binds.

## Part 3. A difference of scope: the file format of a method body is left out

Author 2's draft has some thirty clauses on the encoding of §II.25.4: where the body
lies in the file, the tag and the fields of the header, the limits of a tiny header, the
sections after the body and their flags, and the layout of the rows of the exception
table. Author 1's draft has two clauses on it, that a tiny header has no exception
entries and that a fat header is allowed where a tiny one would do.

The authors were pointed at §II.25.4, since the two fields of the header that the
judgment reads, the maximum stack and the localsinit flag, are defined there, and they
were told to state what the header must satisfy. **The library leaves the encoding
out.** The [charter](../../CHARTER.md) gives the checker decoded input ("It is not a
metadata validator or a file parser"), and the same was decided for the file format of
an exception clause when the shared definitions were reconciled
([`DIFFERENCES.md`](../../DIFFERENCES.md)). What is given about a method (`Given` in
[`Codicil/Method/Frame.lean`](../../Codicil/Method/Frame.lean)) has the maximum stack and
the localsinit flag as decoded values. It has no raw header, no address in the file and
no width of a field, and no clause reads one. The drafts' clauses
on the encoding are kept as conditions on the input, each with its passage, in
[`docs/shared-conditions.md`](../shared-conditions.md), section 2.3. This is a decision
that the charter covers, and not a question.

Three questions that the authors raised go with the encoding and are recorded there, not
as findings of the library:

- **A conflict on the flag for a further section** (author 2's F-404). §II.25.4 asks for
  `CorILMethod_MoreSects` (0x8) "in the method header and for each chained item after
  that"; §II.25.4.5 gives sections a flag of their own, 0x80.
- **A conflict on the size of a section** (author 2's F-405). §II.25.4.5 first calls the
  length that "of the actual data", and then gives "Size of the data for the block,
  including the header".
- **Whether a method that could have a tiny header must have one** (author 1's F-405,
  author 2's F-401). Both allow a fat header. Author 1 records the other reading as
  rejecting more. Under the working choice of F-309 it changes a verdict only: a method
  that could have a tiny header and has a fat one without the localsinit flag is already
  unverifiable, and with the flag it could not have had a tiny header.

One condition on the input is in neither draft: that no address is listed twice among
the starts of the instructions. The clause `codeComplete` does not notice a repeated
address, and an example shows it.

## Part 4. Differences that the library already had a finding for

- **Restriction 5 of §I.12.4** (the stack is empty at an instruction that follows an
  unconditional transfer, unless an earlier branch names it). The augments document
  deletes §III.1.7.5, which states the same demand, and does not mention §I.12.4. That is
  finding F-219, from the batch on the branches, whose working choice keeps the
  restriction. Author 2 states it; author 1 reads the deletion as covering it. The
  library states it (clause `emptyAfterTransfer`), and F-219 now records author 1's
  reading with a method that separates the two: `br 3; pop; ret; ldnull; br 1`, where
  the last branch brings a null to an instruction that follows a `br` and that no
  earlier instruction names. Two questions inside the restriction are new: whether it
  binds the first instruction of a filter or a handler, of which a filter, a catch handler
  and a filtered handler are entered with an object on the stack (F-322; the working
  choice is that it does not), and which instructions
  its list means and what an "earlier" branch is (F-323).
- **The verdict of a target that is no instruction** is F-200, with the same answer in
  both drafts: invalid.
- **That `leave`, `endfilter` and `endfinally` do not fall through** is F-217, and that a
  call with the `tail.` prefix falls through to its `ret` is F-277.
- **That `rethrow` may end a path** is F-222.
- **Initializer calls and the localsinit flag** (author 2's F-403) are F-114, and whether
  a proof of assignment serves at a load is F-006. Both are questions of the rules that
  read a local variable. The clause `localsInit` cites neither: no reading of either
  changes whether the method must have the flag, which is F-309.

Sixteen findings of the shared definitions and of the branches said that no clause cited
them because the judgment on a whole method was not written. Clauses of the judgment now
cite them, and that sentence is gone from each: F-008, F-014, F-028, F-034, F-035, F-039,
F-062, F-064, F-065, F-067 to F-071, F-219 and F-222.

## Part 5. Differences of form, with the resolution

| The difference | Resolution |
|---|---|
| Author 1 has the three trees that the format asked for. Author 2 has a fourth, checked at every instruction and reading no state. | Four trees: `method`, `lexical`, `instruction`, `arrival`. The fourth is what option 1 of question T needs. Under option 2 its clauses would move into `instruction`. |
| Whether the instructions fill the block: one clause in author 1's draft, three in author 2's. | Author 1's one clause, `codeComplete`. That the two forms accept the same blocks is argued and not proved, and the library does not claim it. |
| Author 1 gives the arrivals through the exception mechanism in three clauses, by their kind. Author 2 gives all arrivals in one. | Author 1's three `note` clauses (`throughExceptions`, `fromEndfilter`, `fromLeave`), so that each question has the clause that cites it. |
| Where a path may end: a clause in author 2's draft, none in author 1's. | Author 2's clause, `pathEnds`. No flow that a rule of the library gives fails it; it is stated so that the judgment does not rest on that. |
| The order of the conditions at an arrival. In author 1's draft the depth is tested on a line that gives a value, so that a failure hides the conditions after it. | Author 2's order: the four conditions of validity are tests, and the merge and the combination come last. Every condition that fails is reported, but for a failure to combine that a failed merge hides. |
| Some definitions in each draft are written once, as a function. | Every definition that is more than a lookup is written as a proposition and as a function, with a proof that the two agree. |
| Author 2's draft raises two limits of the proof checker, the depth of recursion and the number of steps. | The library raises neither, here or anywhere. |

## Part 6. Slips in the drafts

None of these is carried into the library.

- **Author 1, where a handler ends.** The draft takes an instruction without a successor
  as the end of *any* finally or fault handler around it. An `endfilter` in a filter
  that lies within a finally handler would then make the method invalid, though
  §I.12.4.2.7 allows the nesting and requires the `endfilter`. The library asks for the
  innermost block around the instruction (`Completes`), and an example has the case.
- **Author 1, an example.** One example shows a method with a tiny header accepted. It
  can be so only because the example gives it the localsinit flag, which no tiny header
  has; the draft's own text says that for such a header the flag is unset.
- **Author 1, two sentence numbers.** "Furthermore, verifiable methods shall have the
  localsinit bit set" is sentence 3 of its paragraph, not 2; "A method is given a tiny
  header if" is sentence 4, not 3. Both quotations are exact.
- **Author 1, the effect of one reading.** The reading that a method must have a tiny
  header where it can is recorded as rejecting more. Part 3 says why it changes a
  verdict only.
- **Author 2, a silent rejection.** The clause on the type of a catch token rejects a
  generic parameter, which the draft's finding does not mention. F-308 records the
  reading.
- **Author 2, the kinds of types as written.** Question U, under "In the library
  meanwhile".
- **Author 2, a locator.** The words "The original exception is thrown." stand under
  Exceptions in the section of `rethrow`, not under Description. The library does not
  cite the passage here.
- **Author 2, informative passages** cited beside normative ones without the word
  "informative". The library marks each informative passage that it cites.
- **Both, one reading with two effects.** That a filtered handler is entered with an
  empty stack is recorded by author 1 as rejecting more and by author 2 as accepting
  more. Each is right on one method: a handler that pops the object is rejected, and one
  that pushes a value under a maximum stack of 1 is accepted. F-315 gives both
  directions.

## What was checked, and how

- **By the kernel.** Each of the four trees has each of its clauses once and no other;
  every clause has a source; every finding on a list that the module gives is cited by
  some clause or says why none cites it, and no clause cites a finding one of whose
  readings has an effect that is not established; no
  condition of validity stands below a condition of verification (`crossVerdict`); which
  conditions are of verification only is a theorem (`verdicts`: `localsInit`, `merge` and
  `combine`). Each definition's two forms are proved to agree; for a list of arrivals the
  proof is about which arrivals are in the list, and not about their order or number.
  Whether each clause cites every finding that it depends on is not something the kernel
  checks. That was for the readers below, and they found one such citation missing.
- **Quotations.** A script compared every quotation of five words or more in the four
  files with the text copy of the standard and the augments document: 169 quotations,
  one not found by the script, the sentence of §I.12.4.2 on exception objects, which
  crosses a page break of the copy and was compared by eye.
- **Changes that the examples and theorems must notice.** The writer of the module made
  210 changes, one at a time, to the trees, the data of the clauses and the definitions.
  Each is noticed by a theorem or an example, and 176 by an example. Of the 34 that no
  example notices, 31 change only the verdict of a clause, which the theorem `verdicts`
  notices, and three change nothing that is computed. These changes are the writer's own
  and show that the examples can fail, not that the reading is right.

## Four independent reads

Two readers, who took no part in writing the judgment, each read the four files against
one another: the text of each clause, the line of the tree that tests it, the definition
it calls, the words quoted, the findings and the examples. One had the trees `method`
and `lexical`, the other `instruction` and `arrival`. They did not have the standard;
the quotations were checked by the script above. Five faults had been planted in each
reader's copy, to see whether a wrong condition would be noticed: a wrong address in a
condition, a comparison off by one, a wrong verdict, a family in the wrong list, a
function that disagreed with its proposition, a finding with the wrong effect, an
example with the wrong result. All ten were found. The planted faults were never in the
library.

**Apart from the planted faults, neither read found a fault in a condition of a tree.**
What they found, all folded:

- **A citation was missing.** The clause `throughExceptions` sends an instruction of a
  protected block to the filter of a filtered entry, and not to its handler. That is the
  working choice of F-317, which only the clause on `endfilter` cited.
- **Two citations said too much.** The clause `localsInit` cited F-114, on what the flag
  does for a local variable of value type, and F-006, on a proof of assignment at a load.
  No reading of either changes the clause.
- **One effect was wrong.** F-315's reading that the exception object has a more exact
  type was recorded as accepting more. It also rejects: with the more exact class, the
  object no longer merges with a value of an interface that the class does not implement.
  The reading of F-314 that a catch handler receives `System.Object` goes both ways too,
  and its text now says so.
- **Four texts claimed more than is so.** That an `endfinally` "causes no arrival": it
  causes none of its own, and in a protected block it causes those of any instruction
  there. That under one reading of F-312 "every method with a filter is invalid": only
  one in which a path reaches the `endfilter`. That one reading of F-316 rejects "every
  method with a fault handler" under a maximum stack of 0: only one in which control
  reaches the handler. And that the reading of F-328 which asks only for stable states
  accepts more, without saying that this holds where arrivals settle.
- **What the trees take as given was not said:** that they are asked of an address where
  an instruction starts, with the instruction decoded there. The header of the module now
  says it.
- **The text of `sameKinds`** named value types as kinds of their own, and not the typed
  reference and generic parameters, which the definition treats alike.
- Three comments on examples said more, or other, than the example shows.

After those corrections, two more reads were made: one of this page and the other pages
that give an account of the judgment, and one of the registry, the generator of the pages
and the corrections themselves. Four and five faults were planted, and all nine were
found. What those reads found, all folded:

- **This page said of question W what the scheme does not prove.** It called one theorem
  the converse of another, and said that a checker decides whether a stable map exists.
  The account under question W is rewritten.
- **The opening said that the drafts differ on five questions.** On W they agree, and on
  X no verdict separates them.
- **The questions did not show every reading that the findings record.** Each now names
  the others.
- **Two claims had to go.** One was about what compilers do, which this project does not
  use as evidence. The other, listed as argued and not proved, was that `int32` with
  `native int` is the only pair of different kinds that merge: in the library's own type
  of programs, a generic parameter constrained to `int32` gives another.
- **The header of the module** said that the address after an instruction is the start of
  another. The last instruction ends at the end of the block.

The corrections that came of the last two reads have been read by the lead only. A read
by another reader shows what that reader looked at, and not that the reading of the
standard is right.

## What is argued and not proved

- That with the stack alone no method separates the two readings of question X, on
  either half.
- That the one clause on the instruction block accepts the same blocks as author 2's
  three. This is the lead's comparison of the two drafts, and the library does not state
  it.
- That in `codeComplete` the test that a start lies within the block follows from the
  others. The argument: there are finitely many starts, and each instruction ends at a
  higher address than it begins, at another start or at the end of the block. So the
  instruction at the highest start ends at the end of the block, and every start lies
  below that.
