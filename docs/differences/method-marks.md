# Differences between the drafts of the batch `method-marks`

> *Two authors independently wrote what ECMA-335 asks of a whole method about two things
> that the rules of the instructions take as given: whether `this` is still uninitialized
> in a constructor, and which values on the stack are the result of `ldarg.0`. They agree
> on most of it: what a constructor owes, which call settles it, that nothing fails where
> two paths meet, and what a handler starts with. Three questions are put to the
> maintainer below, Y, Z and AA, and a note sets out three points on which both authors
> read the text otherwise than a rule of the library does. On 2026-12-23 the maintainer
> decided: no ruling on Y and AA until their cases have been observed, and on Z that the
> library tracks no origin of a pointer for now; the working choices stand. Six more
> differences fall
> under findings that the rules already have. The reconciled judgment states no condition
> of its own: the rules of the instructions already test the conditions that are kept
> under the working choices, and the judgment supplies what they read. Part 2 says what
> became of every condition that a draft stated. It is four clause trees, with 12 clauses and 12
> findings, and it is proved to settle wherever paths meet.*

This page records how the lead compared and reconciled the two drafts of the batch
`method-marks`, by the procedure in [`docs/process.md`](../process.md), section 3. The
reconciled judgment is in [`Codicil/Method/Marks.lean`](../../Codicil/Method/Marks.lean)
and on [its generated page](../generated/judgments/method-marks.md). The maintainer
decides which readings to adopt.

## How to read this page

- **The drafts.** Each of two authors, **author 1** and **author 2**, worked alone from the
  standard and the augments document (the .NET runtime project's addendum to ECMA-335).
  Neither saw the other's draft, the rule of any instruction but the example of the format,
  the judgment on control flow, or the findings recorded with them.
  [`docs/process.md`](../process.md#what-an-author-is-given) says what they were given.
- **The component.** What is kept for an instruction as a method is followed is a *frame*:
  the state of the stack, and one more component. The judgment on control flow
  ([`method-flow`](method-flow.md)) carries that component and does not read it. This
  batch says what it holds, in four clause trees: `entry` gives the component at the
  first instruction, `instruction` the component after an instruction, `meeting` the one
  to keep where control arrives at an instruction that already has one, and `handler`
  the one with which a filter or a handler is entered.
- **An uninitialized `this`.** In a constructor of a class, `this` is *uninitialized*
  until a constructor of the base class, or another constructor of the same class, has
  been called on it (§III.1.8.1.4). The call that does this is called here the
  *initializing call*, and until it is made the constructor *owes* it. The judgment
  keeps whether the call is still owed. In the reconciled judgment a call settles the
  debt only where its `this` pointer is the result of `ldarg.0` on every path to it. So
  after two paths have met, the call can still be owed although each path, taken alone,
  has made it (finding F-333). In the examples,
  the class `C` has the base class `B`, and the method is a constructor of `C` unless it
  is said to be static.
- **Kinds of difference.** A difference of *reading* is one where the two drafts give
  different answers on some method. A difference of *scope* is one where one draft states
  something that the other leaves out. A difference of *form* changes no answer.
- **Clauses and findings.** A judgment is made of named *clauses*. Each question that the
  text leaves open is a *finding*, with a number, the reading the library follows
  meanwhile (its *working choice*) and the other readings. All are on
  [the page of findings](../generated/by-finding.md). The new ones are F-329 to
  F-340.
- **Invalid and unverifiable.** A method that breaks a condition of correct CIL is
  *invalid*. A valid method that the verification algorithm does not accept is
  *unverifiable*.
- **The numbers of the drafts.** Each author numbered its findings from F-501, so their
  numbers and the library's mean different things. This page uses the library's:

| Library | The question, in a few words | Author 1's draft | Author 2's draft |
|---|---|---|---|
| F-329 | Whether a constructor of a value type owes a call | F-503 | F-504 |
| F-330 | `ldarg.0` in a static method | F-511 | part of F-513 |
| F-331 | Which copies are still "the result of ldarg.0" | F-510 | F-512 |
| F-332 | Which call ends the uninitialized state | F-504, part of F-506 | F-506 |
| F-333 | Whether a call counts on a value that is `this` on one path only | none of its own | none of its own |
| F-334 | A call after a constructed and an unconstructed path have met | none | another reading of F-515 |
| F-335 | What is kept where two paths differ | F-508, F-509 | F-515 |
| F-336 | Whether a value is restricted for what another path owes | none | none |
| F-337 | The state on entry to a filter or a handler | F-513 | F-516 |
| F-338 | Which exception leaves `this` uninitialized | part of F-513 | F-517 |
| F-339 | Whether unreached instructions count in the scan of the body | F-514 | part of F-513 |
| F-340 | Where a managed pointer came from | F-515, F-516 | F-519, F-520, F-521, F-528 |

Findings of the drafts on questions that a rule of the library already records are in
Part 3, under the library's numbers.

## What the two drafts agree on

- **What a constructor owes.** `this` starts uninitialized in an instance constructor of
  a class, and in no other method. A constructor of a value type owes nothing
  (F-329). Both authors also exempt the constructor of `System.Object`; the library
  does not, and the note after the questions says why.
- **Which call settles it.** A `call`, and never a `callvirt`, of a constructor of the
  base class or of a different constructor of the same class, on a value that is
  certainly `this`. One and the same call ends the state both for the uses of `this` and
  for the return (F-332). A constructor that calls itself settles nothing.
- **What may be done meanwhile.** The uninitialized `this` may be the object of a store
  to an instance field, and the `this` pointer of the initializing call. It may not be
  the value stored to a field, an explicit argument of any call, or the object of
  `ldflda`, and it may not be stored to a local variable or an argument. Each of those
  is unverifiable, not invalid. `ldarg.0` itself is allowed. On `dup`, `pop` and a store
  to a static field the drafts differ (Part 3).
- **"The result of ldarg.0".** For the condition of §III.3.19 on a call of a virtual
  method that is not final, `dup` keeps the property on both copies. A store and a load
  back does not, and neither does `isinst` (F-331). The scan of the body for a store
  to argument 0 or a load of its address counts every instruction, reached or not
  (F-339).
- **Where paths meet, nothing fails.** §III.1.8.1.3 merges the types of the stack and
  says nothing of anything else that is kept. Both authors keep what can go wrong if it
  holds on either path, and what is guaranteed only if it holds on both (F-335). So
  the clause of the judgment on control flow that combines the component never fails,
  and finding F-326, on the verdict of such a failure, has no effect.
- **Filters and handlers.** Each of the five kinds of entry keeps the constructor state
  of the frame from which control enters it (F-337). The note of §III.1.8.1.4
  speaks of a catch block only. The object that a catch handler, a filter or a filtered
  handler starts with is not `this`.
- **The localsinit flag** binds every method. The judgment on control flow already
  states that (finding F-309), so it is not stated again.
- **Not tracked by either:** whether a local variable has been assigned; where a managed
  pointer that a method returns points; static fields.

## Part 1. Questions for the maintainer

### Question Y. Where a path on which `this` is constructed meets one on which it is not (findings F-334 and F-336)

**The question.** Two paths of a constructor meet. On one, the initializing call has
been made; on the other it has not. Both authors agree that the call is then still owed.
They differ on two points, which can be answered apart.

1. Can a call made *after* the meeting settle it, so that the method may return?
2. Is a value that is `this` on the constructed path, and something else on the other,
   restricted as an uninitialized `this` because the other path still owes the call?

**The text.**

- §III.1.8.1.4, paragraph 2: "An object constructor shall not return unless a
  constructor for the base class or a different construct for the object’s class has
  been called on the newly constructed object. The verification algorithm shall treat
  the this pointer as uninitialized unless the base class constructor has been called.
  No operations can be performed on an uninitialized this except for storing into and
  loading from the object’s fields." ("construct" is the standard's misprint.)
- The note that follows, informative: "If the constructor generates an exception the
  this pointer in the corresponding catch block is still uninitialized."
- §III.1.8.1.3: "The merge shall be computed by comparing the number of slots in each
  stack state. If they differ, the merge shall fail. If they match, then the overall
  merge shall be computed by merging the states slot-by-slot". It speaks of types only.
- §III.1.8.1.1: "The verification algorithm shall simulate all possible control flow
  paths through the code and ensure that a valid stack state exists for every reachable
  CIL instruction."
- §I.8.9.6.6: "CLS Rule 22: An object constructor shall not be called except as part of
  the creation of an object, and an object shall not be initialized twice." It is a rule
  of the Common Language Specification, not of verification.

**What each draft says.**

- *Author 1* keeps one flag for the path, "`this` is uninitialized", and a mark for each
  value on the stack. Where paths meet the flag is set if it is set on either. A later
  `ldarg.0` is `this` whatever the flag was, so a call on it clears the flag: yes on
  point 1. A value is restricted whenever the flag is set and its mark says that it may
  be `this`, and the flag may come from the other path: yes on point 2. The draft
  mentions neither case.
- *Author 2* keeps the debt, what argument 0 holds, and for each value whether it is
  possibly, and whether it is certainly, the uninitialized `this`. After the meeting
  argument 0 is only possibly that, and a call earns credit only on what is certainly
  that: no on point 1. Its notes foresee the rejection and name the remedy as another
  reading: "a mixed initialized/uninitialized join may fail to credit a subsequent call
  that would discharge the debt on the only path that owes it. Keeping two separate
  alternatives would avoid that rejection." What a value is, is kept for that value and
  cleared on a path when the path constructs: no on point 2.

**Inputs on which they differ.** Argument 1 is a `bool` or an object reference; the
labels `L` and `Q` name instructions.

- *Method 1*, for point 1:

      ldarg.1; brfalse L; ldarg.0; call B::.ctor; L: ldarg.0; call B::.ctor; ret

  Author 1 accepts it. For author 2 the `ret` is unverifiable.
- *Method 2*, for point 1, is the case that the note speaks of, a catch block around the
  call that makes the call again:

      .try { ldarg.0; call B::.ctor; leave E }
      catch object { pop; ldarg.0; call B::.ctor; leave E }
      E: ret

  Author 1 accepts it; for author 2 the `ret` is unverifiable. The reason is the same as
  in method 1: under the working choice of finding F-313 every instruction of the
  protected block causes an arrival at the handler, the `leave` among them, and at the
  `leave` `this` is constructed.
- *Method 3*, for point 2:

      ldarg.1; brfalse Q; ldarg.0; call B::.ctor; ldarg.0; br L;
      Q: ldnull; L: stloc.0; ldnull; throw

  At `L` the value is the constructed `this` on one path and null on the other, and the
  other path owes the call. For author 1 the `stloc.0` is unverifiable. Author 2 accepts
  the method.

**The options.** One answer on each point:

1. Yes on both. These are the answers of author 1's draft.
2. No on both. These are the answers of author 2's draft.
3. Yes on point 1 and no on point 2. This is the working choice.
4. No on point 1 and yes on point 2. Neither author's.

Each draft also differs from the library on other conditions, which Part 3 lists; the
table below takes those as the library has them.

**What each changes.**

| | Option 1 | Option 2 | Option 3 | Option 4 |
|---|---|---|---|---|
| Method 1: the call is made again after the meeting | accepted | unverifiable | accepted | unverifiable |
| Method 2: the catch block makes the call again | accepted | unverifiable | accepted | unverifiable |
| Method 3: the constructed `this` is stored after the meeting | unverifiable | accepted | accepted | unverifiable |
| A constructor that returns on a path with no call | rejected | rejected | rejected | rejected |
| What is kept for this question | the debt, and for each value whether it may be `this` | the debt, whether argument 0 is certainly the uninitialized `this`, and for each value whether it may be the uninitialized `this` | the debt, and for each value whether it may be the uninitialized `this` | what option 2 keeps, and for each value whether it may be `this`, constructed or not |

Two other findings bear on the question. Finding F-290 asks whether a constructor may be
called on an object that is already initialized, and its working choice allows it. Under
"yes" on point 1 that happens on the constructed path of methods 1 and 2. If F-290 were
ruled the other way, a rule would have to refuse the second call on that path and allow
it on the other, at one instruction. Part 3 has a method, arranged for the purpose, in
which the order of the visits would then decide. In methods 1 and 2 it would not: there
the path that owes the call reaches the second call before the other can. Finding F-313 asks which instructions of a protected block
cause an arrival at its handlers. Under its other reading, that only an instruction
which can raise an exception does, the `leave` of method 2 causes none, and both authors
accept method 2.

**The text each rests on.** "Yes" on point 1 rests on the second sentence: after the
meeting `this` is treated as uninitialized, which is true of the path that has made no
call, and nothing in the text makes a call that follows count for less than the first.
The note supports it too: it says that `this` is "still uninitialized" in the catch
block, and under "no" such a catch block can never complete the construction, however it
is written. "No" on point 1 rests on the first sentence being about each path: on the
path that had made the call, the later call is a second initialization, which Rule 22
forbids, though not as a rule of verification. "No" on point 2 rests on the third
sentence, which restricts "an uninitialized this": on no single path is the value of
method 3 one. "Yes" on point 2 rests on the second sentence read as one treatment for
the method: while the call is owed anywhere, whatever may be `this` is uninitialized.

**Recommendation.** Option 3 as the working choice. It lets the later call count in
methods 1 and 2, so that the catch block of the note can complete the construction, and
in method 3 it treats as uninitialized no value that is so on no path. It follows neither draft
as a whole: on each point it takes the reading of one author, and each author's own
draft is an option above.

**In the library meanwhile.** Option 3. By the maintainer's decision of 2026-12-23 there
is no ruling until the cases have been observed, and the working choice stands: a later
call counts (finding F-334), and a value is restricted only for what it is on one and
the same path (finding F-336). Observation request
[OR-050](../../observations/requests/OR-050.md) has cases on them.

### Question Z. Does the judgment follow where a managed pointer came from? (finding F-340)

**The question.** Three passages restrict what may be done with a managed pointer
according to where it came from: a pointer that is a byref parameter, a pointer into the
frame of the method, and the `this` of a method of a value type. To apply them a
judgment has to follow such a pointer through copies, local variables and fields.
Does this judgment do so?

**The text.**

- §I.12.4.1.5.2: "For code to be verifiable (see §I.8.8) byref parameters shall only be
  passed to other methods or referenced via the appropriate stind or ldind
  instructions." §I.12.4.1.5.3 adds that "verification imposes the same restrictions on
  the use of typed reference parameters as it does on byref parameters".
- §III.2.4, Correctness: "In addition, no managed pointers can be passed to the method
  being called if they point into the stack frame that is about to be removed." And
  Verifiability: "Verification requires that no managed pointers are passed to the method
  being called, since it does not track pointers into the current frame."
- The augments, §III.1.7.7.1, for a module that opts in: "Valid IL shall ensure that the
  `this` argument of an instance method on a value type does not escape the method
  unless at least one of the following conditions holds". And: "A pointer escapes if the
  pointer itself, or a pointer value derived from it (for example, by applying a field
  offset), is stored, returned, or otherwise propagated such that code executing outside
  the given scope can access it."

**What each draft says.**

- *Author 1* follows none of it, and records each of the three as a question with no
  clause: Partition III states no such condition of an instruction, and the escape rule
  is not a step of the verification algorithm.
- *Author 2* keeps three facts for each value on the stack (it points into this frame;
  it is, or derives from, the restricted `this`; it came from a byref or typed-reference
  parameter), and the same three for every argument, local variable and other cell. It
  states three conditions on them: a use of a byref parameter outside a list of
  instructions is unverifiable; a pointer into the frame passed after `tail.` is
  invalid; an escape of the restricted `this` is invalid. Its list is wider than the
  sentence of §I.12.4.1.5.2: beside calls and the indirect loads and stores it has the
  stores to local variables and arguments, `dup`, `pop`, and the instructions on fields
  and value types, which are the uses that findings F-111 and F-146 allow. For what an instruction does
  to memory and what a called method may keep, it takes a summary as given, and says of
  it: "An incomplete summary can miss an escape".

**Inputs on which they differ.**

- `static void M(int32& p)`: `ldarg.0`, `ldarg.0`, `ceq`, `pop`, `ret`. Author 1 states
  no condition. For author 2 the `ceq` is unverifiable.
- `static void M()`: `ldloca.s 0`, `tail. call void N(int32&)`, `ret`. Author 1 states
  no condition. For author 2 the call is invalid. The rule of `call` makes it
  unverifiable in either case.
- In a value type `V`, in a module that opts in, an instance method `A` to which neither
  exemption of the passage applies (it is not annotated, and the instance is not given
  to reside in unmanaged, stack-allocated or pinned storage): `ldarg.0`,
  `call instance void V::B()`, `ret`. Author 1 states no condition. For author 2 the
  call is invalid: `this` is passed to code outside the method.

**The options.**

1. The judgment follows no pointer. The three passages stay where the rules have them.
2. Author 2's design: the three facts, the summary of effects, and the three conditions.

Finding F-340 records two more readings, which author 2 names and does not take. Both
are forms of option 2, and each rejects something that option 1 accepts. In the first,
passing `this` to a method that does not keep the pointer is no escape, so the method
`A` above is valid. In the second, the pointers stored in one local variable or argument
on two paths that meet have to have come from the same place, or the method is
unverifiable. Only the choice between options 1 and 2 is put for decision; if it is
option 2, these two are the next questions.

**What each changes.**

| | Option 1 | Option 2 |
|---|---|---|
| Two loads of one byref parameter compared with `ceq` | accepted | unverifiable |
| A pointer to a local variable passed after `tail.` | unverifiable, by the rule of `call` (finding F-274) | invalid |
| A method of a value type that calls another on `this`, in a module that opts in, with neither exemption | accepted | invalid |
| What the judgment is given | the declaration of the method, and its instructions, each with its operand and the number of items it takes and puts | also, for each instruction, which results derive from which values, which cells it writes and what it exposes; the module's version and annotations; which parameters are byref |
| The findings of the rules on these passages | F-111, F-146 and F-274 stand; F-213 says that the condition is left out | the working choices of F-274 and F-213 change; F-111 and F-146 stand, and a condition is added on the uses that they do not name |

**The text each rests on.** Option 2 rests on the three passages as conditions that some
judgment has to state, since no single instruction can. Until this batch the rule of
`ret` recorded the escape rule and left it to a later judgment on a whole method
(finding F-213), and this batch is that judgment. Option 1 has less text behind it. For
the tail call, §III.2.4 says that verification "does not track pointers into the current
frame". For the other two the text gives no such ground. The escape rule is a condition
of valid IL, in a module that opts in. The sentence on byref parameters is a condition
of verifiable code, and the remark before it, that "The CIL does not (and cannot) enforce
this restriction, so the CIL generator shall enforce this restriction", is about the
lifetimes of addresses and does not say which uses verification checks.

**Recommendation.** Option 1 as the working choice, as a decision on what the library
states now, and not as a reading under which the three passages ask nothing. The
grounds are these. On the tail call and on the escape the rules have a finding whose
working choice is this side (F-274, F-213). On byref parameters the rules allow every
use that author 2 allows, and no rule restricts the others. And option 2's conditions
are only as good as a summary that nothing checks. Author 2's component also holds a
function over all cells, so that two components cannot be compared, which following a
method needs; a table of the method's own arguments and local variables would mend
that, so it is not a ground. Under option 1 the condition on escape stays unstated, and
finding F-213 now says so, with this reason. Author 2's design is recorded under F-340
as the other reading.

**In the library meanwhile.** Option 1. The maintainer decided on 2026-12-23 that this
is what the library states for now: the judgment tracks no origin of a managed pointer.
Findings F-213 and F-340 record that the tracking of origins, and with it the condition
on the escape of `this` of a value type, are left out. The decision is one of scope, and
is no ruling on what the three passages ask: F-340 stays open, to be looked at again
when the uses of a byref parameter that only author 2 restricts, such as `ceq` and
`brfalse`, have been observed.

### Question AA. Is `ldarg.0` in a static method "the result of ldarg.0"? (finding F-330)

**The question.** §III.3.19 allows a `call` of a virtual method that is not final only on
an instance that is the result of `ldarg.0`. A static method has no `this`; its argument
0 is its first parameter. Does a value loaded by `ldarg.0` there meet the condition? (To
which instances the condition applies is another matter, under finding F-269: the
library applies it to an object reference that is not a boxed value type.)

**The text.** §III.3.19, Verifiability: "When using the call opcode to call a non-final
virtual method on an instance other than a boxed value type, verification checks that
the instance reference to the method being called is the result of ldarg.s 0, ldarg 0 or
ldarg.0 and the caller’s body does not contain starg.s 0, starg 0 or ldarga.s 0, ldarga
0." Its rationale, informative: "This means that non-virtually calling a non-final
virtual method is only verifiable in the case where the subclass methods calls one of
its superclasses using the same this object reference, where “same” is easy to verify."

**What each draft says.** *Author 1*: no. The rationale speaks of "the same this object
reference", and a static method has none. *Author 2*: yes. The sentence names
instructions and says nothing of the method that holds them.

**Inputs on which they differ.** `static void M(object o)`: `ldarg.0`,
`call instance string System.Object::ToString()`, `pop`, `ret`. For author 1 the call is
unverifiable. Author 2 accepts it.

**The options.**

1. The letter of the sentence: `ldarg.0` in any method. This is author 2's reading.
2. Only in a method that has `this`. This is author 1's reading.

**What each changes.** Under option 1 a static method may call a virtual method without
virtual dispatch on its first parameter, which the rationale's purpose, that an override
"cannot be bypassed by code outside the class hierarchy", does not intend. Under option 2
the judgment reads a fact that it is given and does not use now, whether the method has
`this`. The rule of `call` already takes its fact in the words of the sentence.

**The text each rests on.** Option 1 rests on the sentence, which is normative. Option 2
rests on the rationale, which is informative and which also speaks of a subclass and its
superclass, a condition that neither draft reads into the sentence; finding F-269
records that reading as another one.

**Recommendation.** Option 1 as the working choice: the normative sentence is clear, and
a rationale explains a condition without adding one. The case is a good one to observe.

**In the library meanwhile.** Option 1. By the maintainer's decision of 2026-12-23 there
is no ruling until the case has been observed, and the working choice stands (finding
F-330). Observation request [OR-053](../../observations/requests/OR-053.md) has a case
on it.

### A note for the maintainer: three points on which both authors read otherwise than a rule

These are not differences between the drafts. On each, the two authors of this batch
agree with each other and not with the working choice of a rule that is already
published. The lead has not changed a published working choice because a later batch
disagrees with it: each stands until the maintainer rules, and each finding now records
that two further readers took the other side. The note went to the maintainer with the
questions on 2026-12-23, and the three working choices are unchanged.

1. **The constructor of `System.Object`** (finding F-212). Both authors exempt it: it
   has no base class, so it owes no call. The working choice of F-212 is "No exemption:
   the text states none." That finding was never put as a question: in the batch on the
   branches only one author raised it, and chose no exemption, and the other made none
   without a word. Four authors have now read the passage, two each way. This judgment
   follows F-212, so `entry` is not told whether the class is the root.
2. **The condition of §III.3.19 where the `this` of the call is a managed pointer**
   (finding F-269, which is under question N). Both authors apply the condition to it.
   The rule of `call` applies it to object references only.
3. **A constructor that calls itself on the uninitialized `this`** (finding F-279). The
   standard asks for "a different" constructor of the class. Both authors give such a
   call no credit, and this judgment follows them: no rule had taken a side on what
   settles the debt. Both also refuse the call itself, and there the rule of `call`
   differs: it lets the uninitialized `this` be the `this` pointer of a call of any
   constructor of the class or of its base class, the method itself included. A
   constructor that calls itself and returns is unverifiable either way, at the call for
   the authors and at the `ret` for the library.

## Part 2. The judgment states no condition

Each draft states conditions at an instruction: author 1 five, author 2 eight. The
reconciled trees state none. Some two dozen rules of instructions already test the
conditions on an uninitialized `this`, each as a clause with its finding, and they read
what they need as given facts. A second statement of the same conditions in this
judgment would give each of them two homes and two findings. So the judgment supplies,
and the rules judge: the four trees say what the component is at each place, and named
functions say what the component tells a rule.

| A condition of a draft | Stated by | Its home in the library |
|---|---|---|
| The `localsinit` flag is set | both | [`method-flow.localsInit`](../generated/judgments/method-flow.md#method-flow.localsInit) |
| No `ret` while the initializing call is owed | both | [`ret.constructed`](../generated/rules/ret.md#ret.constructed), which reads whether a constructor is pending |
| The uninitialized `this` is not an operand of an instruction that may not have it | both | a clause of each such rule, which reads whether the operand is one: for example [`stloc.sourceThis`](../generated/rules/stloc.md#stloc.sourceThis), [`dup.early`](../generated/rules/dup.md#dup.early), [`stfld.valueInitialized`](../generated/rules/stfld.md#stfld.valueInitialized) |
| It is not the object of `stfld` to a static field | author 2 | [`stfld.objInitialized`](../generated/rules/stfld.md#stfld.objInitialized) (F-159) |
| It is not an explicit argument of a call or of `newobj` | both | [`call.calls.initialized`](../generated/rules/call.md#call.calls.initialized), [`callvirt.calls.initialized`](../generated/rules/callvirt.md#callvirt.calls.initialized), [`newobj.initialized`](../generated/rules/newobj.md#newobj.initialized) |
| It is the `this` pointer only of a call of a constructor of the base class or of the own class | both | [`call.chain`](../generated/rules/call.md#call.chain), [`callvirt.notUninit`](../generated/rules/callvirt.md#callvirt.notUninit) |
| It is not the `this` pointer of a call of the constructor itself | both | no rule tests it: the note above, point 3 (F-279, F-332) |
| No `starg 0` while `this` is uninitialized | author 1 | [`starg.early`](../generated/rules/starg.md#starg.early) (F-108) |
| No `ldarga 0` while `this` is uninitialized | both | [`ldarga.early`](../generated/rules/ldarga.md#ldarga.early) (F-104) |
| A constructor is called only while the call is owed, and on what is certainly `this` | author 1 | no rule tests it (F-290); Part 3 |
| The instance of a `call` of a virtual method that is not final is the result of `ldarg.0`, in a body that does not store to argument 0 or take its address | both | [`call.argument0`](../generated/rules/call.md#call.argument0) (F-269) |
| A pointer from a byref or typed-reference parameter is put only to the uses of a list | author 2 | no rule tests it: question Z (F-340) |
| After `tail.`, no pointer into the frame is passed | author 2, as invalid | [`call.calls.tailPointers`](../generated/rules/call.md#call.calls.tailPointers) refuses every managed pointer, as unverifiable (F-274); question Z |
| The `this` of a method of a value type does not escape | author 2, as invalid | no rule tests it: question Z (F-213, F-340) |

What the rules read is supplied by named functions of the judgment, one for each fact:
whether argument 0 is an uninitialized `this`; whether the item at a given depth is one;
whether the `this` pointer of a call is one, and whether it is the result of `ldarg.0`;
whether an explicit argument is one; whether a constructor is pending; and whether the
body stores to argument 0 or takes its address. They are on
[the generated page](../generated/judgments/method-marks.md). A module written after the
reconciliation joins them to the rules
([`Codicil/Method/Joined.lean`](../../Codicil/Method/Joined.lean)): a method of real
instructions is followed with the rule of each instruction, which is given these facts
from what the judgment keeps. The whole methods among the examples of the judgment
itself are followed with a rule made up for the examples.

Fourteen families take an operand and read no such fact: the ordered comparisons that
branch, `switch`, `endfilter`, `newarr`, `initobj`, `ldobj` and `ldind`. Under the working
choices the types that those rules ask of their operands leave no room for an object
reference, and so for no uninitialized `this` (finding F-205 has another reading for
`bgt.un`, under which its rule would have to read the fact too). That was not checked
again rule by rule for this batch.

## Part 3. Differences that a finding of a rule already covers

On six conditions the two drafts differ, and a rule of the library already tests the
condition and records the question. No new question is put: each finding's record gains
the two readings. The library sides with author 1 on three and with author 2 on three.

| | Author 1 | Author 2 | The rule |
|---|---|---|---|
| `dup` and `pop` of the uninitialized `this` (F-117; no ruling until observed) | refused | allowed | refused |
| `starg 0` of another value before the initializing call (F-108) | refused | allowed; argument 0 is then no longer `this` | refused |
| A boxed generic parameter as the instance, for §III.3.19 (F-269) | bound by the condition | exempt | bound |
| A constructor called again, or on another object (F-290) | unverifiable | no condition | no condition |
| `stfld` to a static field through the uninitialized `this` (F-159) | allowed, without saying so | refused | refused |
| `ret` before the initializing call (F-211) | invalid | unverifiable | unverifiable |

Two consequences that neither author recorded are now in those findings.

- **Under author 1's reading of F-290 the order of arrivals can decide.** Its clause
  asks that `this` be uninitialized at a call of a constructor. Where paths meet, the
  flag can only be turned on. So the clause can fail at the first frame kept for an
  instruction and pass at the frame kept later. In

      ldarg.1; brfalse Q; ldarg.0; call B::.ctor; br L;
      Q: nop; L: ldarg.0; call B::.ctor; ret

  following is stopped at the second call if that call is visited before what the path
  through `Q` brings has reached it, and goes on to the end if it is visited after. It
  is the only condition
  in either draft that gets easier to meet as paths meet. Under the working choice of
  F-290 there is no such condition, and the reconciled judgment is proved to be
  monotone. The case bears on question W.
- **Under author 2's reading of F-108 a finally handler can replace argument 0
  unseen.** In

      .try { leave L } finally { ldnull; starg.s 0; endfinally }
      L: ldarg.0; call B::.ctor; ret

  the store is allowed, and by the working choice of finding F-318 the frame at `L` is
  the frame of the `leave`, in which argument 0 is still `this`. The method is accepted,
  though `ldarg.0` at `L` loads null and the object is never constructed. Under the
  working choice of F-108 the store is unverifiable.

## Part 4. Differences of scope and of form, with the resolution

| Difference | Resolution |
|---|---|
| **What is tracked of managed pointers** (scope). Author 2 keeps three origins for each value and each place of storage, through meetings and into handlers; author 1 keeps none. | Question Z. Nothing is kept (F-340). |
| **Inputs of their own** (scope). Author 1 takes one, whether the class is `System.Object`. Author 2 takes that, the module's version and annotations, which parameters are byref, a reading of the shared definitions, and for each instruction a summary of its effects. | None is carried: the first by finding F-212, the others with question Z. |
| **The component** (form). Author 1 keeps a flag for the path and a mark with three values for each item. Author 2 keeps the debt, what argument 0 holds, and for each item whether it is possibly and whether it is certainly the uninitialized `this`, and whether it is the result of `ldarg.0`. | The debt, and two flags for each item. What argument 0 holds is not kept: the rule of `starg` lets nothing replace an uninitialized `this` there (F-108). |
| **Whether two components can be compared** (form). Author 2's component holds a function over all places of storage, so it has no test of equality; author 1's has one. | The reconciled component has one, as following a method needs. |
| **What `throw` and `endfinally` clear from the stack** (not a difference of reading). Author 1 counts as operands only what the instruction uses; author 2 inspects every item that the instruction is given as taking. | The two counts that a judgment is given are defined by the stack that a rule passes on, and these instructions pass none on. [`Codicil/Method/Tracked.lean`](../../Codicil/Method/Tracked.lean) now says that the counts have no meaning there. The function of the tree still uses them, and for these instructions its result goes to no instruction, so they affect no frame. |
| **The condition of §III.3.19 as one clause or two** (form). | No clause: the condition is the rule's. |
| **How the effect of an instruction is presented** (form). Author 1 has a line for each part; author 2 one line with 54 sources. | A line for each part: the load of argument 0, the copy by `dup`, the initializing call. |
| **Which exception leaves `this` uninitialized** (form). Author 2 has a finding of its own; author 1 answers within its finding on handlers. Their answers agree. | Two findings, F-337 and F-338. |
| **The stack on entry to a filter or a handler** (form). The drafts agree on it and give different grounds. | It is the judgment on control flow's (findings F-315, F-316), which this judgment cites. |

## Part 5. Slips in the drafts, and what is not carried

- **Author 1's condition on constructor calls** is not carried (Part 3, F-290). Its
  sources do not state it: §III.3.19 says that `call` "can also be used" to call a
  constructor of the base class, which is a permission. Within the draft it also works
  against its own finding: after a meeting, it passes a call that on one path is a
  second construction, which the draft refuses in a straight line. And it refuses a
  constructor of `System.Object` that calls another constructor of `System.Object`,
  since there the draft starts with `this` initialized and the condition asks that it be
  uninitialized.
- **Author 1's notes say** that "the order of arrival does not change the result". That
  is proved of its tree `meeting`, and is not true of its four trees together, because of
  the same condition (Part 3).
- **Author 1's draft accepts `stfld` to a static field** through the uninitialized
  `this`, and nowhere mentions static fields (F-159).
- **Author 1 gives as one ground** for not following the `this` of a value type that
  "the judgment is not given the attribute". The brief says that a fact the judgment
  lacks is taken as a parameter, so that is no ground. Its other ground stands.
- **Author 2 cites the examples of §II.19.5 and §II.19.6** for the empty stack of a
  finally and a fault handler. The examples show no `pop`, and say nothing of the stack.
  That is an inference from them, not their statement, and the citation is not carried.
- **Author 2's allowance of `starg 0`** before the initializing call has the consequence
  shown in Part 3, which its notes do not foresee.
- **Two small slips in author 1's findings**: one says that the second and the third
  sentence of §III.1.8.1.4 are both about "the verification algorithm", and only the
  second names it; one gives §III.1.7.7 of the augments for a sentence that stands in
  §III.1.7.7.1. Neither is carried.
- No path of an author's working folder, and no file that an author made for its own
  use, is in the library.

## What was checked, and how

- **By the kernel.** Each of the four trees has each of its clauses once and no other;
  every clause has a source; every finding of the module is cited by some clause or says
  why none cites it; no clause is a condition (`noCondition`). Each named definition that
  is more than a lookup is written in two forms, which are proved to agree. Whether each clause cites every finding that it depends
  on is not something the kernel checks. That was for the reader below, who found one
  such citation missing.
- **Proved of what is kept**
  ([`Codicil/Method/Marks/Laws.lean`](../../Codicil/Method/Marks/Laws.lean)). The result
  of each tree is the named function on its last line. The combining is commutative and
  associative, and a component combined with itself is itself; so it meets the three
  conditions under which following a method settles (`carry_settles`). The clause of the
  judgment on control flow that combines two components never fails for it
  (`arrival_combine`). From the entry of a method on, the four operations keep it true
  that where no constructor is owed, no value is marked as an uninitialized `this`. And
  nothing gets
  easier as paths meet: for two components of one depth of which the second is what the
  first becomes by meeting others, an instruction and an entry to a handler keep that
  order, a fact that says "this is an uninitialized `this`" or "a constructor is owed"
  and holds of the first holds of the second, and "the result of `ldarg.0`" holds of the
  first if it holds of the second.
- **Quotations.** A script compared every quotation of five words or more in the two
  files that quote the standard with the text copies of the standard and of the augments
  document: 49 quotations, all found.
- **Whole methods.** Five methods of this page are among the examples
  ([`Codicil/Method/Marks/Examples.lean`](../../Codicil/Method/Marks/Examples.lean)):
  the three of question Y and the two of Part 3. Each is followed with the judgment on
  control flow and a rule made up for the examples, which refuses a `ret` while a
  constructor is owed, a `stloc` of an uninitialized `this`, and a `starg` to argument 0
  while it holds one, and nothing else. For the three of question Y and the first of
  Part 3 the examples prove *accepted in every order* in the sense of
  [`Codicil/Method/Whole.lean`](../../Codicil/Method/Whole.lean): some order of the
  visits ends with frames kept, and none is stopped. For the second of Part 3 they show
  that following is stopped at the store. That rule is not the rules of the
  instructions, and it has none of the conditions of either draft. So these examples
  show what the reconciled judgment keeps. They are not a verdict of the library on a
  method, and what this page says a draft does with a method was worked by hand. The
  methods of questions Z and AA are not among the examples: the made-up rule has no
  condition on pointers or on virtual calls. For AA an example gives the fact that the
  rule of `call` would read.
- **Whole methods, with the rules of the instructions.** The module that joins the judgment
  to the rules, written after the reconciliation, has methods of the same shapes that are
  followed with the rules themselves
  ([`Codicil/Method/Joined/Examples.lean`](../../Codicil/Method/Joined/Examples.lean)).
  Under the working choices, methods 1 and 2 of question Y are accepted in every order,
  method 3 has a certificate, and the method of question AA is accepted in every order.
  It has no method of question Z: no rule reads where a pointer came from.
- **Changes that the examples and theorems must notice.** The writer of the module made
  144 changes, one at a time, to the named functions, the trees and the carry. 143 are
  noticed by an example. The other exchanges the two components that meet, which no
  input can show, since the meeting is commutative. These changes are the writer's own
  and show that the examples can fail, not that the reading is right.
- **The differences themselves.** Two readers, AI models that took no part in writing
  either draft, each listed the differences of the two drafts with a method worked by
  hand for each. The lead checked every line of a draft and every passage that this page
  rests on against the drafts and the text copy.

## Independent reads

A reader of another model family, who took no part in writing the judgment, read the
four files of the module against one another and against the rules of the instructions:
the text of each clause, the function that it describes, the proposition beside it, the
words quoted, the findings, the laws and the examples; it followed ten of the whole
methods by hand.
It did not have the standard; the quotations were checked by the script above. Six
faults had been planted in its copy, to see whether a wrong function would be noticed:
a constructor whose call of itself counted, a mark met the wrong way, a filtered handler
entered with no item, the explicit arguments of a call counted wrongly, a clause that
named `callvirt`, and a finding with the wrong effect. All six were found. The planted
faults were never in the library.

**Apart from the planted faults, the read found no fault in a function of a tree.**
What it found, all folded:

- **A citation was missing.** The clause on the result of any other instruction gives
  neither mark to what `ldloc` or `isinst` puts. That is the working choice of F-331,
  which only the clause on `dup` cited.
- **One example of another reading was badly chosen.** F-333 named a method that the
  other reading accepts once its two paths have met, and that is stopped when the path
  which carries the other object is followed first, so that it is not accepted in every
  order. It now has the method of two paths that each construct `this`.
- **What "a constructor is owed" means was said too narrowly.** It can be owed although
  each path, taken alone, has called a constructor on `this`: the call counts on neither
  once the paths have met. The texts now say so.
- **One instruction named in F-340** was `brtrue`, which the library already makes
  invalid on a managed pointer (finding F-204). It is `brfalse` now.
- **One mnemonic did not exist**, `starg.0`, in a comment and in the lead's own texts.
- Four comments on examples said other than the example shows.

After those corrections, two more reads were made by readers of the same kind: one of
this page and the other pages that give an account of the judgment, and one of the
registry, the generator of the pages, the sentences that the findings of the rules
gained, and the corrections themselves. Four and five faults were planted, and all nine
were found. Neither read found a fault in a function, a theorem or a check of the
registry. What they found, all folded:

- **This page and finding F-290 named the wrong visit.** In the method of Part 3 it is
  the second call, and not the load before it, that has to be visited before what the
  other path brings has reached it.
- **The generated page said that an acceptance by a rule rests on this judgment's
  findings.** The library does not carry them to the rules yet. The page now says only
  that a reading of each would reject more.
- **The summary said that the rules test every condition of the drafts.** Part 2 itself
  lists four that no rule tests.
- **The agreements said that the uninitialized `this` may be used for one thing "and
  nothing else",** against Part 3 and against the initializing call itself.
- **Question Z showed one of the three other readings** that its finding records, did
  not say that its third method needs both exemptions to fail, and leaned on a sentence
  about the lifetimes of addresses that does not bear on the uses of a byref parameter.
  The question now names all three readings, and the recommendation says that it is a
  choice of what the library states, and not a reading under which the passages ask
  nothing.
- **The account of what was checked claimed more examples than there are,** and "every
  order" without saying what that means here. It now names the five methods.
- **Smaller things:** what is kept under each option of question Y; what "owed" means,
  said before the question and not after; to which instances the condition of question
  AA applies; two sentences on what is proved; and the description of a field that the
  rule of `ret` reads, which still had the old words.

The corrections that came of the last two reads have been read by the lead only. A read
by another reader shows what that reader looked at, and not that the reading of the
standard is right.

## What is argued and not proved

- That the combining of each author's own draft meets the three conditions of settling.
  It was worked out by hand when the drafts were compared; only the reconciled judgment's
  is proved.
- That with what this judgment keeps, neither point of question X of the batch
  `method-flow` is separated. Two things in the argument are proved of the functions:
  an entry to a handler keeps what is owed, and a `leave` does not change it. That no
  instruction within a filter can start a debt follows from the function for an
  instruction. The conclusion, that neither change of the arrivals changes a verdict, is
  argued by hand.
- That under the reading of finding F-318 by which an `endfinally` causes arrivals of
  its own, the method that the finding gives is refused. The library has no such
  arrival to run.
- That the fourteen families whose rules read no fact about `this` cannot be given an
  uninitialized `this` (Part 2).
- That the facts move the right way for the rules: the laws prove which way each fact
  moves as paths meet, and not that every rule which reads a fact refuses more when the
  fact moves that way. The module that joins the two, written since
  ([`Codicil/Method/Joined.lean`](../../Codicil/Method/Joined.lean)), does not prove it
  either.
- The answers of each draft on the methods of this page were worked by hand from the
  drafts. The drafts were built, and were not run on these methods.
