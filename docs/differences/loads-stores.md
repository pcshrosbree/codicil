# Differences between the drafts of the batch `loads-stores`

> **TL;DR:** Two authors independently wrote the rules for twelve families of
> instructions that load and store arguments, local variables and constants, from the
> text of ECMA-335. Their rules agree on most inputs. They differ on what may be done
> with the `this` pointer of a constructor before the base constructor is called. They
> also both record a conflict in the standard about the type of `this` in a virtual
> method of a value type. One author chooses an answer, and the other leaves it open.
> Those two questions were put to the maintainer, who decided on 2026-12-21 to rule on
> neither yet. The working choices stand until the cases of two observation requests have
> been observed. The rest are differences of scope and
> form, settled as set out below. Nineteen findings are recorded: eighteen new ones,
> and one that the lead's earlier rule for `stloc` had already raised. The rules also cite
> fifteen earlier findings, on the shared definitions of types that they use. The last
> section says which, and why the others are not cited. It also gives a third decision of
> the maintainer, on managed pointers to unmanaged pointer types.

This page records how the lead compared and reconciled the two drafts of the batch
`loads-stores` (step 4 of the project), by the procedure in
[`docs/process.md`](../process.md), section 3. The families are `ldarg`, `ldarga`,
`starg`, `ldloca`, `stloc`, `ldc.i4`, `ldc.i8`, `ldnull`, `ldstr`, `dup`, `pop` and
`nop`. The maintainer decides which readings to adopt.

## How to read this page

- **The drafts.** Each of two authors, **author 1** and **author 2**, worked in a
  sandbox with the standard, the augments document (the .NET runtime project's addendum
  to ECMA-335), the format page, the shared definitions on types and one worked rule,
  `ldloc`. Neither saw the other's draft.
  Before the drafts, the lead had written a rule for one of the twelve families,
  `stloc`, as a demonstration of the format. It is called **the third draft** here. It
  has no more weight than either author's draft, and the reconciled rule replaces it.
- **How the drafts were written.** Neither run reached the network. Author 1 departed
  from the working rules that its prompt then gave: it changed some files of its draft
  with shell commands, and it wrote one file in the sandbox's own temporary folder. Its
  notes reported the temporary file and not the shell commands. The maintainer decided that the draft
  stands. [`docs/process.md`](../process.md#how-an-author-is-confined) gives the
  account in full.
- **Kinds of difference.** A difference of *reading* is one where the two rules give
  different answers on some input. A difference of *verdict* is one where both reject
  the same input, one as invalid and the other as unverifiable. A difference of *scope*
  is one where one draft states something that the other assumes of its input, or leaves
  out. A difference of *form* changes no answer.
- **Clauses.** A rule is made of named conditions. Each is called a *clause*, and cites
  the text or the finding it rests on.
- **Findings.** Each question the text leaves open is a finding, with a number, the
  reading the library follows meanwhile (its *working choice*) and the other readings
  recorded for it. The new findings of this batch are F-101 to F-114 and F-116 to F-119.
  The one raised earlier is F-021. All are on
  [the page of findings](../generated/by-finding.md).
- **Examples.** Where the page says that an example checks something, the example is in
  the Lean module named, and Lean's kernel evaluates it. An example shows what the rule
  computes. It does not show that the rule reads the standard correctly.

## Part 1. Questions for the maintainer

### Question A. What may be done with an uninitialized `this` (findings F-103, F-104, F-108, F-110, F-117)

**The question.** In a constructor, before the base constructor has been called, which
of the instructions of this batch may use the `this` pointer, and which may use the
argument slot that holds it?

**The text.** §III.1.8.1.4, paragraph 2: "An object constructor shall not return
unless a constructor for the base class or a different construct for the object’s
class has been called on the newly constructed object. The verification algorithm
shall treat the this pointer as uninitialized unless the base class constructor has
been called. No operations can be performed on an uninitialized this except for
storing into and loading from the object’s fields."

**What each draft says.**

- Author 2 gives its rules two inputs that the state does not carry yet: whether
  argument 0 is the uninitialized `this`, and whether the value on top of the stack is.
  While argument 0 is the uninitialized `this`, `ldarga` of argument 0 and `starg` to
  argument 0 are unverifiable. While the value on top of the stack is, `starg`, `stloc`,
  `dup` and `pop` of that value are unverifiable. Author 2 accepts `ldarg 0`, as the way
  the value reaches the stack. It records a finding for each of these questions.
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
   `starg` of the value are accepted, and any copy made is uninitialized too. This accepts
   more than option 1. The state must then mark local variables and arguments as well
   as stack slots.
3. As option 1, except that `pop` is accepted: discarding the value does nothing to
   the object.

Options 2 and 3 are about the instructions that move the value. Two instructions act on
argument slot 0 instead: `ldarga` of argument 0 (F-104) and `starg` to argument 0
(F-108). Each has an accepting reading of its own: the instruction uses the slot, and
does nothing to the object. The maintainer can accept or refuse these two separately.

**A stricter reading, which no option takes.** Finding F-103 records one more reading:
the load by `ldarg.0` is itself an operation on the uninitialized `this`, and is
forbidden. No constructor could then call a constructor on its object at all, since the
load is how the reference reaches the stack. The standard's own example of an instance
constructor (§II.10.5.1) begins "ldarg.0 // load this pointer" and then "call instance
void [mscorlib]System.Object::.ctor()". So all three options accept the load. Under the
stricter reading, every constructor in OR-019 would be rejected at its first `ldarg.0`,
the controls included.

**The text each rests on.** Option 1 takes "No operations … except" at its full width, so
that it covers an instruction that only moves the reference. The
sentence is about the verification algorithm, so the failure is that the code is
unverifiable, not that it is invalid. Options 2 and 3 rest on this: the sentence
cannot be complete as written. Calling a constructor on the object is itself an
operation on an uninitialized `this`, and the first sentence of the paragraph requires
such a call before the constructor returns: of "a constructor for the base class", or of
what the standard prints as "a different construct for the object’s class", which is read
here as another constructor of the same class. So "operations" has some limit that the
text does not state.

**Recommendation.** Option 1 as the working choice. The words of the sentence are
wide, and option 1 accepts the least of the three. Convention C-3
([`docs/conventions.md`](../conventions.md)) is for findings where the text gives no
ground to choose. It is not applied, because here the text does give ground. Observation
request [OR-019](../../observations/requests/OR-019.md) has cases that separate the
three options. They also separate the instructions that move the value from those that
act on argument slot 0.

**In the library meanwhile.** The rules of `ldarga`, `starg`, `stloc`, `dup` and `pop`
take the marks they need as parameters and state the conditions of option 1. `ldarg`
accepts the load (F-103). Each condition cites its finding, and each finding lists the
accepting reading. In each of these five modules (`Codicil/Families/Ldarga.lean`,
`Starg.lean`, `Stloc.lean`, `Dup.lean` and `Pop.lean`) examples run the rule on the same
instruction with the mark and without it: unverifiable with it, accepted without it.

**Decision (2026-12-21).** No ruling. The working choice, option 1, stands until the cases
of request OR-019 have been observed. The request is approved as written.

### Question B. The type of `this` in a virtual method of a value type (finding F-102)

**The question.** Inside the body of a virtual method that a value type `V`
implements, is argument 0 a managed pointer to `V`, or a boxed `V`?

**The text.** The passages contradict each other, and Partition I has passages on both
sides.

Two passages give a boxed `V`:

- §I.8.6.1.5: the type of the `this` pointer is "inferred as &T, if T is a value type
  and the method definition is non-virtual (§I.8.9.7)" and "inferred as “boxed” T, if T
  is a value type and the method definition is virtual (this includes method
  definitions from an interface implemented by T) (§I.8.9.7)".
- §I.8.9.7, item 1, second paragraph: "Instance methods on value types receive a this
  pointer that is a managed pointer to the unboxed type whereas virtual methods
  (including those on interfaces implemented by the value type) receive an instance of
  the boxed type."

Three give a managed pointer to `V`:

- §II.13.3: "instance and virtual methods of value types shall be coded to expect a
  managed pointer (see Partition I) to an unboxed instance of the value type. The CLI
  shall convert a boxed value type into a managed pointer to the unboxed value type
  when a boxed value type is passed as the this pointer to a virtual method whose
  implementation is provided by the unboxed value type."
- §II.13.3, Table II.2, "Type of this given the CIL instruction and the declaring type
  of instance method": where the declaring type is a value type, "Boxed or Unboxed", the
  table gives "managed pointer to value type" for `call` and for `callvirt` alike.
- §I.12.1.6.2.4, in Partition I, which is informative: "Non-static methods (i.e., instance and virtual
  methods) are supported on value types, but they are given special treatment", and
  "the this pointer on a non-static method of a value type is a byref parameter of the
  value type rather than an ordinary by-value parameter".

One passage tells the two cases apart by how the method is called, and not by whether it
is virtual. It is the first paragraph of §I.8.9.7, item 1: "When a non-static method
(i.e., an instance or virtual method) is called on the value type, its this pointer is a
managed reference to the instance, whereas when the method is called on the associated
boxed type, the this pointer is an object reference."

A note in §I.8.6.1.5 does not agree with the sub-item it follows. It is about one method
body that satisfies both a method definition of the type and one of an interface. It
says that "the this pointer in the method signature for the type’s own method definition
is a managed pointer &T, while it is “boxed” T in the method signature associated with
the interface’s method definition".

**What each draft says.** Both record the conflict. Author 1 takes the list of
argument types as an input of the rule, and does not say what it holds for argument 0.
Author 2 chooses: inside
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
verifier-assignable-to. That is the relation that says when verification allows a value
of one type where another type is expected (§III.1.8.1.2.3).

So neither option accepts everything the other does.

**The text each rests on.** Option 1 rests on §II.13.3, which says what such a method
"shall be coded to expect", and that the CLI converts a boxed value before the method
sees it. The note that follows it calls the conversion "the same as unboxing the
instance". The description of `constrained.` in §III.2.1 agrees: for a value type that
implements the method, the managed pointer "is passed unmodified as the ‘this’ pointer
to a call of method implemented by thisType". Table II.2 and the informative §I.12.1.6.2.4 say the same,
and the second of them is in Partition I, so the conflict is not only between the two
partitions. Option 2 rests on the second paragraph of §I.8.9.7, item 1, which says that
such methods "receive an instance of the boxed type", and on §I.8.6.1.5.

**Recommendation.** Option 1. §II.13.3 is the passage that speaks of the body of the
method, and it says what happens to the boxed value on the way in. The two passages
behind option 2 can be read as describing what a caller passes: the first paragraph of
§I.8.9.7, item 1, speaks of the object reference as what `this` is "when the method is
called on the associated boxed type". But they do not say that this is all they describe,
so F-102 records a conflict. Observation request
[OR-020](../../observations/requests/OR-020.md) has the cases of the table.

**In the library meanwhile.** The rules take the list of argument types as input, so
no clause states either option. Finding F-102 records the conflict and says what the
list must hold under the working choice, which is option 1.

**Decision (2026-12-21).** No ruling. The working choice, option 1, stands until the cases
of request OR-020 have been observed. The request is approved as written.

## A point on which both authors went against an earlier finding

This is not a new question. It is a disagreement between two working choices of the
library, one on stores (F-109) and one on calls (F-001). The maintainer should know of it.

The Correctness paragraph of `starg` (§III.3.61) says: "In addition to the stores
allowed by Verified CIL, Correct CIL also allows a native int to be stored as a byref
(&)". Both authors read the sentence as completing the list of correct stores, so that no
others are correct (finding F-109). A store is correct if the value is verifier-assignable-to the argument's type,
or if it is a `native int` stored to a byref. Any other store is invalid. A `native int`
stored to a byref is correct and unverifiable.

The lead's earlier finding F-001 reads the parallel sentences on calls the other way: an
argument of the wrong type makes a call unverifiable only. For `call` (§III.3.19) the
sentence is: "Unlike Verified CIL, Correct CIL also allows a native int to be passed as a
byref (&)". For `callvirt` (§III.4.2) it is: "In addition to the arguments types allowed
by Verified CIL, Correct CIL also allows a native int to be passed as a byref (&)". The
sentence for `callvirt` opens in nearly the same words as the one for `starg`. The
sentence for `call` opens in different words.

The library kept both working choices when this page was written. The rule for `starg` follows
F-109, because both authors read it so. F-001 stayed as it was until the batch that writes
`call`. Finding F-109 says that the two should be ruled on together.

**Since then (2026-12-22),** that batch has been reconciled, and the working choice of F-001 has
changed. It is now the same reading as that of F-109: a wrong argument makes a call invalid, with
the same exception for a `native int`. Whether the two are to stay so is question R of
[the batch `calls-prefixes`](calls-prefixes.md). The maintainer decided on 2026-12-22 to hold F-109 and
F-001 open jointly until the cases of request [OR-040](../../observations/requests/OR-040.md) have been
observed.

## Part 2. Differences of scope, with the resolution

| | Difference | Resolution |
|---|---|---|
| 1 | Author 2 tests that an argument index is at most 65535. Author 1 has no such test. | No clause. The sections on `ldarg`, `ldarga` and `starg` set no limit below what the encoding can hold, and a decoded operand cannot exceed it. The bound is a condition on the input ([`docs/shared-conditions.md`](../shared-conditions.md), section 2.3). |
| 2 | `ldstr`: author 1 takes one input, whether the operand is a valid string literal token. Author 2 tests the token's most significant byte, tests that its offset is not 0 (with a finding on §II.24.2.4), and looks the offset up. | One input, as author 1 has it. Author 2's question about offset 0 is kept as finding F-119: whether that input should count a token with offset 0 as valid. |
| 3 | A slot declared with a controlled-mutability pointer type. Author 1 tests the shared definition `managed`. Author 2 tests a predicate of its own. The two differ only on such a slot. Both authors say that one cannot be declared. | The shared definition. That a declared slot never has a type that can occur only on the stack (§III.1.8.1.2.3, the note after the rules) is a condition on the input. |
| 4 | `starg` and `stloc` need a decision: is the value's type verifier-assignable-to the type of the slot? Author 1 asks for a decision on every pair of types. Author 2 asks for it only on the pair the rule looks up. | Author 2's. Each example then builds its decision from a proof about that one pair. |

If a slot like that of row 3 could exist, the drafts would give different answers on it
(worked out by hand). `ldloca` of the slot is accepted by author 1 and invalid for author
2. The store of a `native int` to the slot by `starg` is invalid for author 1 and
unverifiable for author 2. Neither input can come from a method
that the standard allows.

## Part 3. Differences of form

- **Where the findings are.** Author 1 put the batch's findings in one type, so that
  every clause that depends on one can cite it. Author 2 gave each family a type of its
  own, as the brief said. Where several families shared a finding, the clauses of the
  other families named it in their text and did not formally cite it. The library uses one type for the batch
  (`Codicil/Families/LoadsStores.lean`).
- **A clause for "always verifiable".** Author 1 records the sentence "is always
  verifiable", or the like, as a clause of its own. Author 2 cites the paragraph in the
  rule's result instead. The library has the clause, for `ldc.i4`, `ldc.i8`, `ldnull`, `nop` and
  `ldstr`.
- **The forms of `ldc.i4`.** Author 1 lists `ldc.i4.M1`, the standard's second name for
  `ldc.i4.m1`. Author 2 mentions it in its notes. The library lists it.
- **How each family records who wrote it.** The two authors set different values. Every
  reconciled family says that it was reconciled from two drafts.

## Part 4. Questions the authors answered alike

Each of the first five is a finding, with the shared answer as its working choice. The
last two have no finding of their own.

- **`starg`: does the Correctness paragraph complete the list of correct stores?** (F-109.)
  Both authors say yes. The section above on an earlier finding gives the reading and
  what stands against it.
- **`stloc`: "shall match"** (F-021). The Description says the type of the value "shall
  match" the type of the local. The Correctness paragraph says nothing of types. Both
  authors, and the third draft, make a mismatch unverifiable and not invalid. The third draft had
  recorded this question as finding F-021, with a reading in which "match" is narrower
  than verifier-assignable-to. The reconciled finding keeps that number and that
  reading, and adds the readings the two authors gave. Observation request
  [OR-011](../../observations/requests/OR-011.md) is about the narrower reading.
- **A controlled-mutability managed pointer under `dup`, `pop`, `starg` or `stloc`**
  (F-116): invalid, by "All other operations (including stobj, stind.*, initobj, and
  mkrefany) are invalid" (§III.1.8.1.2.2). The third draft of `stloc` had no such
  condition. Its types did not tell such a pointer from another managed pointer, and none
  of its examples had one. Applied to the types of the shared definitions, the third
  draft's rule gives unverifiable where both authors give invalid: such a pointer "is not
  verifier-assignable-to (§III.1.8.1.2.3) ordinary managed pointers" (§III.1.8.1.2.2).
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

In every row but the last, the draft that raised no finding gives the same answer as the
working choice. In the last row, F-119, author 1 leaves the matter to the input of its
rule. F-101 and F-105, in Part 4, were also recorded by one author only.

| Finding | Question | Raised by |
|---|---|---|
| F-103 | Does loading an uninitialized `this` already operate on it? | author 2 |
| F-106 | May the address of a slot of method-pointer type be taken? The informative table of §III.1.8.1.2.1 says "Not valid". | author 2 |
| F-107 | May the address of a slot of type typedref be taken? | author 2 |
| F-111 | Do the restrictions on byrefs and typed references forbid copying one within a frame? | author 2 |
| F-112 | May `starg` store a typed reference to a typed-reference argument? Its Verifiability paragraph accepts the store. Table III.9, which is informative, marks every box of its typed-reference row as invalid. | author 1 |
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
choice is that the address may be taken. Its ground is the amended text: a managed
pointer to a byref-like type is permitted, and a typed reference is one.

Two findings of author 2 repeat findings the library already has, and are not
recorded again. One is F-006 of `ldloc`, which the rule for `ldloca` now cites. The
other is already recorded as part of F-031.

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
quotes very little. It mostly names the section or paragraph without quoting it.

## The findings of the shared definitions that these rules cite

The rules of this batch use the shared definitions on types. Those definitions rest on
findings of their own. When the rules were first reconciled, no clause cited those
findings, and the effect of some of their readings on these rules had not been worked out.
This section records that work.

**When a clause cites such a finding.** A clause cites it when some reading of the finding
changes what the clause does, on an input that a valid program can supply or on one whose
validity the sources do not settle. [`docs/rule-format.md`](../rule-format.md), section 6,
gives the rule in full.

**What cites what.**

| Clause | Findings of the shared definitions that it cites |
|---|---|
| `starg.correct`, `starg.verifiable`, `stloc.verifiable`: verifier-assignable-to | F-011, F-030, F-031, F-036, F-037, F-038, F-040, F-041, F-043, F-044, F-045, F-046, F-047, F-049 and F-051 |
| `ldarg.result`: the intermediate type. `ldarga.result` and `ldloca.result`: the verification type | F-011 and F-037 |

The other seven families read no program and no reading of the definitions, so none of
these findings bears on them.

An outcome now reports these findings among those it rests on. An accepted `starg` rests on
F-111 and F-112, as before, and on the seven of the fifteen that have a reading which
rejects something the working choice accepts: F-011, F-037, F-044, F-045, F-047, F-049 and
F-051.

**What is not cited, and why.** The text of each finding gives the reason in full, and
says what is argued and not proved.

| Finding | Why no clause of the loads and stores cites it |
|---|---|
| F-028, F-029, F-034, F-035 | They are about the merge of stack states, which no rule of an instruction uses. The judgment on a whole method cites F-028, F-034 and F-035 since 2026-12-23. |
| F-032, F-039 | For these rules their readings change only how controlled-mutability pointers are related, alone or inside a method signature. No argument or local variable has a type with such a pointer in it. The rules for the calls cite F-032 since 2026-12-22, and the judgment on a whole method cites F-039 since 2026-12-23: where paths meet, a managed pointer can meet a controlled-mutability one. |
| F-033 | Its readings need the boxed form of a class or of a typed reference on the stack. No instruction pushes one. |
| F-042 | Its other reading changes the name of the type that `ldarg` pushes for a floating-point argument, F or `float64`. The two are verifier-assignable-to the same types, so no verdict changes. |
| F-048 | Its other reading removes the identity of a transient type from the relations of §I.8.7, and rule 1 of verifier-assignable-to restores it. The other judgments it removes are on method signatures with a transient type in them, which no argument or local variable has. |
| F-050 | Its other reading has an effect only if a declaration of the class library makes a built-in type an enumeration. No admitted text has such a declaration. |
| F-052 | No load or store tests delegate-assignable-to, the relation it is about. When these rules were written the library did not define it. The rule of `newobj`, written since, defines it, and its clause `signature` cites the finding. |
| F-053 | The library does not define the relation it is about. |

**F-031 and F-032.** The maintainer's decisions on these two asked for their effect to be
worked out when a rule first needs them ([`DIFFERENCES.md`](../../DIFFERENCES.md), the
table at its top). These rules are the first.

- *F-031* asks whether a boxed generic parameter is assignable-to its constraints. Where
  each constraint is its own verification type, as a class is, the other reading accepts no
  further store. That is argued in the finding, and not proved in the library. Where a
  constraint is not, the reading accepts more. Take a parameter `X` constrained to
  `unsigned int32`, and a store of boxed `X` to a slot of that type. The slot has the
  verification type `int32`. The working choice rejects the store, because rule 8 of
  verifier-assignable-to gives boxed `X` only `unsigned int32` itself. The other reading
  accepts it, because `unsigned int32` is assignable-to `int32`. The sources do not settle
  whether a program may declare such a constraint. §II.9.11 says that a parameter "can be
  constrained by one or more types", and a note there says that "There are no other
  restrictions on generic parameter constraints". But it goes on to speak only of a base
  class and of interfaces. So the effect is recorded as "accepts more", and the clauses cite
  the finding.
- *F-032* asks whether the rules for managed pointers apply to a controlled-mutability
  pointer. Neither other reading changes a load or a store, for the reason in the table.
  An example in `Codicil/Families/Stloc.lean` stores such a pointer under the working choice
  and under one of the other readings, and the same clauses fail.

**F-011: a consequence of the working choice.** Under the working choice an unmanaged
pointer type has the verification type `native int`. The finding used to record one other
reading, and only that it rejects more. When the effect on these rules was worked out, a
second other reading was added. A question about the working choice was also found, and was
put to the maintainer as a third question (question C).

Take a method with local variable 0 of type `int32*` and local variable 1 of type
`int32*&`, and the instructions `ldloca 0` and `stloc 1`. `ldloca` pushes "a managed pointer
to the verification type (§I.8.7) of the local variable" (§III.3.44), which is `native int&`
under the working choice. But by the letter of §I.8.7 `int32*&` is its own verification type:
rule 2 of the verification type reduces the element of a managed pointer only if it has one
of the reduced types that the rule lists, and `int32*` has not. The working choice then stood
at that, and made the store unverifiable, while it accepted the store of the same address to
a local variable of type `native int&`. Each other reading gave the opposite pair of answers. The
question was whether the translation of §I.12.1.1.1 ("these types are translated into type
native unsigned int for use by the VES") reaches the element of a managed pointer.

**Decision (2026-12-21).** No ruling on F-011, which stays open for observation. Its working
choice is extended: a managed pointer to an unmanaged pointer type has the verification type
`native int&`. The unmanaged pointer type is translated into native unsigned int, whose
verification type is `native int` by rule 1. Rule 2 gives `native int&` for a managed pointer
whose element has the reduced type `native int`. The reduced type of an unmanaged pointer
type is not changed, so an array of unmanaged pointers is not affected. The table is now:

| Reading of F-011 | `ldloca 0` pushes | then `stloc` to an `int32*&` | then `stloc` to a `native int&` |
|---|---|---|---|
| The working choice: `native int` is the verification type of an unmanaged pointer type, and `native int&` that of a managed pointer to one | `native int&` | accepted | accepted |
| `native int` is its intermediate type only | `int32*&` | accepted | unverifiable |
| An unmanaged pointer type is a type of its own on the stack | `int32*&` | accepted | unverifiable |

Examples in `Codicil/Families/Ldloca.lean` and `Stloc.lean` check each entry, and examples in
`Ldarga.lean` and `Starg.lean` check the same for arguments, where the rejected stores are
invalid (F-109). The former working choice, under which `int32*&` was left as it is, is no
longer a reading of the library: it made the first store unverifiable and accepted the
second. Observation request [OR-021](../../observations/requests/OR-021.md) has the cases.

A consequence of the decision is that `int32*&` and `int64*&` have the same verification
type. So under the working choice a managed pointer to one unmanaged pointer type may be
stored where a managed pointer to another is expected. The two unmanaged pointer types
themselves were already related in this way under the working choice. Under each other
reading that store is rejected.

Each other reading now rejects some stores that the working choice accepts. This is said
of a program in which no type is declared to implement, as an interface, an unmanaged
pointer type or a managed pointer to one. The library's type of programs admits such a
declaration, and no interface is such a type. In such a program each other reading accepts no
store that the working choice rejects, with one exception. The exception needs a generic
parameter constrained to an unmanaged pointer type, or to a managed pointer to one; not
every such constraint gives one. An example: take a parameter `X` whose only constraint is
`int32*`, and a store of boxed `X` to a slot of type `int32*`. Each other reading accepts it,
by rule 8 of
verifier-assignable-to. The working choice rejects it, because the slot has the verification
type `native int` (`boxed_param_unmanaged_constraint` in `Codicil/Types/Laws.lean`). Whether a
program may declare such a constraint is not settled, as for F-031 above. For a program that
declares no such constraint, and no such type as an interface, the library proves that
whatever is verifier-assignable-to a type under one of the other readings is so under the
working choice (`verifier_working_of_other`). That theorem compares one value and one slot
under two readings, and a load may push a different type under each. So the library also
proves that the working choice does not tell apart what the three readings make a load push,
nor the addresses they give for a slot whose type is not a managed pointer type
(`pushed_alike`). The rules for `ldarga` and `ldloca` push the address of no other slot.

The reading in the last row also rejects the store of a `native int` to a slot of type
`int32*`, which the working choice and the reading in the row above it accept.
