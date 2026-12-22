# Differences between the drafts of the batch `loads-stores`

> **TL;DR:** Two authors independently wrote the rules for twelve families of
> instructions that load and store arguments, local variables and constants, from the
> text of ECMA-335. Their rules agree on most inputs. They differ on what may be done
> with the `this` pointer of a constructor before the base constructor is called. They
> also both record, with different answers, a conflict in the standard about the type
> of `this` in a virtual method of a value type. Those two are questions for the
> maintainer. The rest are differences of scope and form, settled as set out below.
> Nineteen findings are recorded: eighteen new ones, and one that the lead's earlier
> rule for `stloc` had already raised.

This page records how the lead compared and reconciled the two drafts of the batch
`loads-stores` (step 4 of the project), by the procedure in
[`docs/process.md`](../process.md), section 3. The families are `ldarg`, `ldarga`,
`starg`, `ldloca`, `stloc`, `ldc.i4`, `ldc.i8`, `ldnull`, `ldstr`, `dup`, `pop` and
`nop`. The maintainer decides which readings to adopt.

## How to read this page

- **The drafts.** Each of two authors, **author 1** and **author 2**, worked in a
  sandbox with the standard, the augments document, the format page, the shared
  definitions on types and one worked rule, `ldloc`. Neither saw the other's draft.
  Before the drafts, the lead had written a rule for one of the twelve families,
  `stloc`, as a demonstration of the format. It is called **the third draft** here. It
  has no more weight than either author's draft, and the reconciled rule replaces it.
- **How the drafts were written.** Neither run reached the network. Author 1 departed
  from the working rules that its prompt then gave: it changed some files of its draft
  with shell commands, and it wrote one file in the sandbox's own temporary folder. Its
  notes reported the second and not the first. The maintainer decided that the draft
  stands. [`docs/process.md`](../process.md#how-an-author-is-confined) gives the
  account in full.
- **Kinds of difference.** A difference of *reading* is one where the two rules give
  different answers on some input. A difference of *verdict* is one where both reject
  the same input, one as invalid and the other as unverifiable. A difference of *scope*
  is one where one draft states something the other leaves to its input or leaves
  out. A difference of *form* changes no answer.
- **Findings.** Each question the text leaves open is a finding, with a number, the
  reading the library follows meanwhile (its *working choice*) and the other readings
  recorded for it. The findings of this batch are F-101 to F-114, F-116 to F-119 and F-021, on
  [the page of findings](../generated/by-finding.md).
- **Examples.** Where the page says that an example checks something, the example is in
  the Lean module named, and Lean's kernel evaluates it. An example shows what the rule
  computes. It does not show that the rule reads the standard correctly.

## Part 1. Questions for the maintainer

### Question A. What may be done with an uninitialized `this` (findings F-103, F-104, F-108, F-110, F-117)

**The question.** In a constructor, before the base constructor has been called, which
of the instructions of this batch may take the `this` pointer, or the argument slot
that holds it?

**The text.** §III.1.8.1.4, paragraph 2: "An object constructor shall not return
unless a constructor for the base class or a different construct for the object’s
class has been called on the newly constructed object. The verification algorithm
shall treat the this pointer as uninitialized unless the base class constructor has
been called. No operations can be performed on an uninitialized this except for
storing into and loading from the object’s fields."

**What each draft says.**

- Author 2 gives its rules two inputs that the state does not carry yet: whether
  argument 0 is the uninitialized `this`, and whether the value on top of the stack is.
  With them it makes these unverifiable: `ldarga` of argument 0 and `starg` to
  argument 0 while `this` is uninitialized; `starg` and `stloc` of the uninitialized
  value; `dup` and `pop` of it. It accepts `ldarg 0`, as the way the value reaches the
  stack. It records a finding for each of these questions.
- Author 1 accepts all of these. For `ldarg` and `ldarga` it says that the state
  cannot mark the value. For `starg`, `stloc`, `dup` and `pop` it says nothing.
- The third draft of `stloc` has no such condition.

**An input on which they differ.** `dup`, when the value on top of the stack is the
uninitialized `this`: unverifiable for author 2, accepted for author 1.

**The options, and what each changes.**

1. Every instruction that takes the value, or the argument slot that holds it, as an
   operand is an operation on it. The exceptions are the field accesses the sentence
   names, the load that puts the value on the stack, and the call of a constructor
   that the sentence before it presupposes. So `dup`, `pop`, `stloc` and `starg` of the
   value, `starg` to argument 0 and `ldarga` of argument 0 are unverifiable until the
   base constructor has been called.
2. Moving the reference is not an operation on the object. `dup`, `pop`, `stloc` and
   `starg` of the value are accepted, and the copy is uninitialized too. This accepts
   more than option 1. The state must then mark local variables and arguments as well
   as stack slots.
3. As option 1, except that `pop` is accepted: discarding the value does nothing to
   the object.

Options 2 and 3 are about the instructions that move the value. Two instructions act on
argument slot 0 instead: `ldarga` of argument 0 (F-104) and `starg` to argument 0
(F-108). Each has an accepting reading of its own: the instruction uses the slot, and
does nothing to the object. A ruling can accept or refuse these two separately.

**The text each rests on.** Option 1 rests on the width of "No operations … except". The
sentence is about the verification algorithm, so the failure is that the code is
unverifiable, not that it is invalid. Options 2 and 3 rest on this: the sentence
cannot be complete as written, because calling the base constructor is itself an
operation on an uninitialized `this`, and a constructor must do it. So "operations"
has some limit that the text does not state.

**Recommendation.** Option 1 as the working choice. The words of the sentence are
wide, and option 1 accepts the least of the three. Convention C-3
([`docs/conventions.md`](../conventions.md)) is not applied: it is for findings where
the text gives no ground to choose, and here the text does give ground. Observation
request [OR-019](../../observations/requests/OR-019.md) has cases that separate the
three options, and that separate the two kinds of instruction (those that move the
value, and those that act on argument slot 0).

**In the library meanwhile.** The rules of `ldarga`, `starg`, `stloc`, `dup` and `pop`
take the marks they need as parameters and state the conditions of option 1. `ldarg`
accepts the load (F-103). Each condition cites its finding, and each finding lists the
accepting reading. In each of these five modules (`Codicil/Families/Ldarga.lean`,
`Starg.lean`, `Stloc.lean`, `Dup.lean` and `Pop.lean`) examples run the rule on the same
instruction with the mark and without it: unverifiable with it, accepted without it.

### Question B. The type of `this` in a virtual method of a value type (finding F-102)

**The question.** Inside the body of a virtual method that a value type `V`
implements, is argument 0 a managed pointer to `V`, or a boxed `V`?

**The text.** Partition I and Partition II contradict each other.

- §I.8.6.1.5: the type of the `this` pointer is "inferred as &T, if T is a value type
  and the method definition is non-virtual (§I.8.9.7)" and "inferred as “boxed” T, if T
  is a value type and the method definition is virtual (this includes method
  definitions from an interface implemented by T) (§I.8.9.7)".
- §I.8.9.7, item 1: "Instance methods on value types receive a this pointer that is a
  managed pointer to the unboxed type whereas virtual methods (including those on
  interfaces implemented by the value type) receive an instance of the boxed type."
- §II.13.3: "instance and virtual methods of value types shall be coded to expect a
  managed pointer (see Partition I) to an unboxed instance of the value type. The CLI
  shall convert a boxed value type into a managed pointer to the unboxed value type
  when a boxed value type is passed as the this pointer to a virtual method whose
  implementation is provided by the unboxed value type."

A note in §I.8.6.1.5 does not agree with the sub-item it follows. It is about one method
body that satisfies both a method definition of the type and one of an interface. It
says that "the this pointer in the method signature for the type’s own method definition
is a managed pointer &T, while it is “boxed” T in the method signature associated with
the interface’s method definition".

**What each draft says.** Both record the conflict. Author 1 leaves the list of
argument types to the input of the rule and decides nothing. Author 2 chooses: inside
the body, argument 0 is a managed pointer to the unboxed value. On a given list of
argument types the two rules for `ldarg` give the same answer. The difference is in
what the list holds.

**The options.** (1) Inside the body, argument 0 is `V&`. (2) Inside the body, argument
0 is boxed `V`.

**What each changes,** for a value type `V`:

| | Option 1: argument 0 is `V&` | Option 2: argument 0 is boxed `V` |
|---|---|---|
| `ldarg.0` pushes | `V&` | boxed `V` |
| `ldarga.s 0` | invalid: it would give a managed pointer to a managed pointer (the working choice of finding F-105) | accepted |
| `ldarg.0`, then `stloc` to a local of type `V&` | accepted | the `stloc` is unverifiable |
| `ldarg.0`, then `stloc` to a local of type `object` | the `stloc` is unverifiable | accepted |

Examples check the first three rows, in `Codicil/Families/Ldarg.lean`, `Ldarga.lean` and
`Stloc.lean`. The last row is worked out by hand from the rules of
verifier-assignable-to.

So neither option accepts everything the other does.

**The text each rests on.** Option 1 rests on §II.13.3, which says what such a method
"shall be coded to expect", and that the CLI converts a boxed value before the method
sees it. The note that follows it calls the conversion "the same as unboxing the
instance". The description of `constrained.` in §III.2.1 agrees: for a value type that
implements the method, the managed pointer "is passed unmodified as the ‘this’ pointer
to a call of method implemented by thisType". Option 2 rests on §I.8.9.7, item 1, which
says that such methods "receive an instance of the boxed type", and on §I.8.6.1.5.

**Recommendation.** Option 1. §II.13.3 is the passage that speaks of the body of the
method, and it says what happens to the boxed value on the way in. The passages of
Partition I can be read as describing what a caller passes. They do not say so, and
the conflict is recorded as one. Observation request
[OR-020](../../observations/requests/OR-020.md) has the cases of the table.

**In the library meanwhile.** The rules take the list of argument types as input, so
no clause states either option. Finding F-102 records the conflict and says what the
list must hold under the working choice, which is option 1.

## A point on which both authors went against an earlier finding

This is not a new question. It is a disagreement between two working choices of the
library, and the maintainer should know of it.

The Correctness paragraph of `starg` (§III.3.61) says: "In addition to the stores
allowed by Verified CIL, Correct CIL also allows a native int to be stored as a byref
(&)". Both authors read the sentence as closing the set of correct stores (finding
F-109). A store is correct if the value is verifier-assignable-to the argument's type,
or if it is a `native int` stored to a byref. Any other store is invalid. A `native int`
stored to a byref is correct and unverifiable.

The lead's earlier finding F-001 reads the parallel sentences on calls the other way: an
argument of the wrong type makes a call unverifiable only. For `call` (§III.3.19) the
sentence is: "Unlike Verified CIL, Correct CIL also allows a native int to be passed as a
byref (&)". For `callvirt` (§III.4.2) it is: "In addition to the arguments types allowed
by Verified CIL, Correct CIL also allows a native int to be passed as a byref (&)". The
sentence for `call` opens in other words than the one for `starg`. The sentence for
`callvirt` opens in nearly the same words.

The library keeps both working choices for now. The rule for `starg` follows F-109,
because both authors read it so. F-001 stays as it is until the batch that writes
`call`. Finding F-109 says that the two should be ruled on together.

## Part 2. Differences of scope, with the resolution

| | Difference | Resolution |
|---|---|---|
| 1 | Author 2 tests that an argument index is at most 65535. Author 1 has no such test. | No clause. The sections on `ldarg`, `ldarga` and `starg` set no limit below what the encoding can hold, and a decoded operand cannot exceed it. The bound is a condition on the input ([`docs/shared-conditions.md`](../shared-conditions.md), section 2.3). |
| 2 | `ldstr`: author 1 takes one input, whether the operand is a valid string literal token. Author 2 tests the token's most significant byte, tests that its offset is not 0 (with a finding on §II.24.2.4), and looks the offset up. | One input, as author 1 has it. Author 2's question about offset 0 is kept as finding F-119, about what that input must hold. |
| 3 | A slot declared with a controlled-mutability pointer type. Author 1 tests the shared definition `managed`. Author 2 tests a predicate of its own. The two differ only on such a slot. Both authors say that one cannot be declared. | The shared definition. That a declared slot never has a type that can occur only on the stack (§III.1.8.1.2.3, the note after the rules) is a condition on the input. |
| 4 | The decision of verifier-assignable-to that `starg` and `stloc` need. Author 1 asks for it on every pair of types, author 2 only on the pair the rule looks up. | Author 2's. Each example then builds its decision from a proof about that one pair. |

On the slot of row 3 the drafts would give different answers (worked out by hand). `ldloca` of it is accepted
by author 1 and invalid for author 2. The store of a `native int` to it by `starg` is
invalid for author 1 and unverifiable for author 2. Neither input can come from a method
that the standard allows.

## Part 3. Differences of form

- **Where the findings are.** Author 1 put the batch's findings in one type, so that
  every clause that depends on one can cite it. Author 2 gave each family its own, as the
  brief said. It named a shared finding in the text of the other families' clauses
  without citing it. The library uses one type for the batch
  (`Codicil/Families/LoadsStores.lean`).
- **A clause for "always verifiable".** Author 1 records the sentence "is always
  verifiable", or the like, as a clause of its own. Author 2 cites the paragraph from the
  result. The library has the clause, for `ldc.i4`, `ldc.i8`, `ldnull`, `nop` and
  `ldstr`.
- **The forms of `ldc.i4`.** Author 1 lists `ldc.i4.M1`, the standard's second name for
  `ldc.i4.m1`. Author 2 mentions it in its notes. The library lists it.
- **How a record says who wrote it.** The two authors set different values. Every
  reconciled family says that it was reconciled from two drafts.

## Part 4. Questions the authors answered alike

Each is a finding, with the shared answer as its working choice, except the two items
marked as having none.

- **`starg`: does the Correctness paragraph close the set of correct stores?** (F-109.)
  Both authors say yes. The section above on an earlier finding gives the reading and
  what stands against it.
- **`stloc`: "shall match"** (F-021). The Description says the type of the value "shall
  match" the type of the local. The Correctness paragraph says nothing of types. Both
  authors, and the third draft: a mismatch is unverifiable only. The third draft had
  recorded this question as finding F-021, with a reading in which "match" is narrower
  than verifier-assignable-to. The reconciled finding keeps that number and that
  reading, and adds the readings the two authors gave. Observation request
  [OR-011](../../observations/requests/OR-011.md) is about the narrower reading.
- **A controlled-mutability managed pointer under `dup`, `pop`, `starg` or `stloc`**
  (F-116): invalid, by "All other operations (including stobj, stind.*, initobj, and
  mkrefany) are invalid" (§III.1.8.1.2.2). The third draft of `stloc` had no such
  condition, and gave unverifiable where both authors give invalid.
- **`ldarga` or `ldloca` of a slot whose type is a managed pointer** (F-105): invalid.
  Author 1 records it as a case the text leaves undefined, under convention C-2.
  Author 2 rests it on "A managed pointer cannot point to another managed pointer"
  (§III.1.1.5.2) and records no finding. The finding is kept and cites that sentence.
- **An index into the variable part of a vararg signature** (F-101): invalid. Author 1
  raised the question. Author 2 gives the same answer and records no finding.
- **An empty stack** under `dup`, `pop`, `starg` or `stloc`: invalid, with no finding.
- **`ldloca` without the localsinit flag**: unverifiable, as finding F-006 has it for
  `ldloc`. No finding is added: the rule for `ldloca` cites F-006.

## Part 5. Findings that one author raised and the other answered without one

The other draft gives the same answer as the working choice in every row but the last.
There author 1 leaves the matter to the input of its rule.

| Finding | Question | Raised by |
|---|---|---|
| F-103 | Does loading an uninitialized `this` already operate on it? | author 2 |
| F-106 | May the address of a slot of method-pointer type be taken? The informative table of §III.1.8.1.2.1 says "Not valid". | author 2 |
| F-107 | May the address of a slot of type typedref be taken? | author 2 |
| F-111 | Do the restrictions on byrefs and typed references forbid copying one within a frame? | author 2 |
| F-112 | Table III.9, which is informative, marks every box of its typed-reference row as invalid; `starg`'s Verifiability paragraph accepts a typed reference stored to a typed-reference argument. | author 1 |
| F-113 | Does a store round a floating-point value to the nominal size? No verdict depends on it. | author 2 |
| F-114 | Does the localsinit flag suffice for a local of value type, given §I.12.4.1, item 2? | author 2 |
| F-118 | What type does verification track for the result of `ldstr`? | author 1 |
| F-119 | Is offset 0 of the user string heap a string literal? | author 2 |

**On F-107** the lead's reconciliation added a passage that neither author cites. The
grammar of types in §II.7.1 says of a managed pointer that its "Type shall not be a
managed pointer type or typedref". §I.8.6.1.3 says the same in other words: "it is not
possible to specify a byref whose type is typed reference". The augments document removes
the paragraph of §I.8.6.1.3 that holds this sentence. The text it puts into §I.8.6.1.1
instead leaves the sentence out. It also says that "a managed pointer can point to a
byref-like type" (§I.8.6.1.2). It does not amend the grammar of §II.7.1. The working
choice is that the address may be taken.

Two findings of author 2 repeat findings the library already has, and are not
recorded again. One is F-006 of `ldloc`, which the rule for `ldloca` now cites. The
other is part of F-031.

## Part 6. Slips in the drafts

These are not readings. The reconciled text corrects them.

- Some of author 2's clause texts name findings that the clauses do not cite. The
  reconciled clauses cite each finding they depend on.
- Author 1 passes over the uninitialized `this` in `starg`, `stloc`, `dup` and `pop`
  without saying that anything is left out.
- Author 2 cites "ldc.i8 rows" of a table that has one row for `ldc.i8`.
- Author 2 cites the Description of `ldnull` (§III.3.45) for the type it pushes, the null
  type. The sentence cited says "a null reference (type O)". The Verifiability paragraph
  is the one that names the null type.

The comparison found no inexact quotation of the standard in either draft. Author 2
quotes very little: it cites by place.

## What the rules do not yet cite

The rules of this batch use the shared definitions on types. Those definitions rest on
findings of their own, and the readings of those findings can reach these rules:

| Rule | What it uses | Findings that bear on it |
|---|---|---|
| `starg`, `stloc` | verifier-assignable-to | F-011, F-030 to F-033 and F-036 to F-051 |
| `ldarg` | the intermediate type | F-011, F-032, F-037 and F-042 |
| `ldarga`, `ldloca` | the verification type | F-011, F-032 and F-037 |

**No clause of this batch cites any of these findings.** Some of them have a reading
whose effect on a verdict is not established: F-031, F-032, F-033, F-042, F-045, F-048
and F-050. A clause may not cite such a finding, and the library does not build if one
does. The clauses are also not yet given a way to cite the others.

So what an outcome of these rules is reported to rest on leaves these findings out. For
example, an accepted `starg` is reported to rest on F-111 and F-112. It rests on the
working choices of the shared definitions as well, and the report does not say so. The
open points on the page of each of these rules name the findings.

The maintainer's decisions on F-031 and F-032 say that their effect is to be worked out
when a rule first needs the finding ([`DIFFERENCES.md`](../../DIFFERENCES.md), the table
at its top). These rules are the first. **That work has not been done.**
