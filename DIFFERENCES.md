# Differences between the drafts of the shared definitions

> **TL;DR:** Two authors, each unable to see the other, drafted the shared definitions
> from the standard's text: the types and the three type relations with the merge of
> stack states, and the exception-handling rules. They agree on most of the ground.
> They differ in reading at ten places, set out below as questions for the maintainer,
> with one proposed convention.
> The largest: the standard never defines "the closest common supertype" used when two
> stack states merge. Under one author's reading the law that the merge is a least
> upper bound is a theorem; under the other's it is false, with a proved
> counterexample. Nothing here is settled until the maintainer rules.

This page is the record of step 3. It is written by the lead, who reconciles the
drafts. It follows the procedure in [`docs/process.md`](docs/process.md), section 3.

## How to read this page

- **The drafts.** There were two batches. `definitions-1` covers the types, the
  relations *compatible-with*, *assignable-to* and *verifier-assignable-to*, the merge
  of stack states, and the laws asked of them. `definitions-2` covers the exception
  table, its regions, and the restrictions on control flow. Each batch was drafted by
  two authors, called **author 1** and **author 2** here. Each worked in a sandbox
  with the standard, the augments document, the format notes and one worked rule, and
  nothing else: no network, no other file, no history. All four drafts build, and a
  scan found no construct the project forbids.
- **The third draft.** Where the lead had already written something on the same
  ground, in the worked rules or their findings, it is compared in the same way. It
  has no more weight than either draft.
- **Kinds of difference.** A difference of *reading*: the two definitions give
  different answers on some input. A difference of *scope*: one draft covers what the
  other leaves out. A difference of *form*: the same content in another shape. Only
  differences of reading are questions for the maintainer. For the others the page
  gives the resolution the lead proposes.
- **Examples.** Each question gives an input on which the readings differ. Where the
  answer of a draft on that input is proved in the draft, the page says "proved".
  Otherwise it was worked out by hand from the draft's definitions, and says so.
- **A working choice** is the reading the library uses until the maintainer rules. It
  is not a decision. Each question below is a *finding* in the library, with both
  readings recorded and the working choice named; the question gives its number, and
  [the index by finding](docs/generated/by-finding.md) gives its text.
- **The reconciled text** is in `Codicil/Types/` and `Codicil/Exceptions/`. It states
  the working choice and each other reading as separately named definitions, so that a
  ruling changes which one is used. [The definitions
  page](docs/generated/definitions.md) lists every definition with the passages it
  rests on. No rule uses these definitions yet.
- **A convention, proposed.** Questions 2 and 10 are ones where the lead finds no
  ground in the text for preferring a reading. For such questions the lead proposes a
  third working convention, set out after question 10. It is not in force; the
  maintainer decides.
- **How the authors were confined.** Both authors of both batches ran in a sandbox
  that enforces the four conditions of the process page. The advisor audited the
  record of each run. For author 1's two runs the text of the sandbox's start-up test
  was not saved; the transcripts and request logs of those runs were audited in full.

Section references are to ECMA-335, 6th edition.

## Part 1. Questions for the maintainer

### Batch `definitions-1`: types, relations and the merge

#### Question 1. What is "the closest common supertype"?

**The text.** §III.1.8.1.3, merge rule 3: "Otherwise, if S and T are both object
types, then let V be the closest common supertype of S and T then U=V." The standard
does not define "closest common supertype", or "supertype". §I.8.9.9: "The graph of
the inherits-relation shall form a singly rooted tree with System.Object at the base".
§I.8.9.11: "Object types form a single inheritance tree; interface types do not."

**Author 1.** V is a least upper bound of S and T under verifier-assignable-to: both
are verifier-assignable-to V, and V is verifier-assignable-to every other type they
are both verifier-assignable-to. If no such type exists, the merge fails.

**Author 2.** V is the first class on the chain of base classes of S that is also on
the chain of T. Interfaces are never the result.

**The third draft** names the phrase and does not define it.

**Inputs that separate them.**

| Input | Author 1 | Author 2 |
|---|---|---|
| Classes `Left` and `Right` extend `System.Object`; both implement the interface `Shared` | `Shared` (by hand) | `System.Object` (proved) |
| Classes `C1` and `C2` extend `B`; both implement `I`, which `B` does not | the merge fails: `B` and `I` are both common supertypes and neither is below the other (by hand) | `B` (by hand) |
| Vectors `D1[]` and `D2[]`, where `D1` and `D2` extend `B` and implement no interface | `B[]` (by hand) | `System.Array` (by hand) |

**What it does to the law.** The maintainer asked for a proof that the merge is a
least upper bound. Both authors state the law the same way: whenever the merge
succeeds, its result is a least upper bound under verifier-assignable-to, for types
and, slot by slot, for stacks.

- Under author 1's reading the law is a theorem. In the case of rule 3 it holds
  because the reading defines V as a least upper bound.
- Under author 2's reading the law is false, and author 2 proves it: `Left` and
  `Right` merge to `System.Object`, and `Shared` is a smaller upper bound.
- Under both readings the law holds whenever rule 1 or rule 2 of the merge applies,
  that is, when one of the two types is verifier-assignable-to the other
  (`comparable_least`).

**Options.**

1. *Author 2's reading: the nearest common base class.* The merge of two object types
   always succeeds and has one result. The law fails; the library records it as a
   failed law with its counterexample. A value merged from `Left` and `Right` can no
   longer be used as a `Shared`.
2. *Author 1's reading: the least upper bound, or failure.* The law holds. Two object
   types may fail to merge (second row). Rule 3 then has a failing case that its
   wording does not mention.
3. *Any minimal common supertype*, where there are several. Both authors list it;
   neither takes it. The merge is then not a function.

**Recommendation.** Option 1. Rule 3 applies when "S and T are both object types",
says "let V be the closest common supertype", which presupposes that there is one, and
only one, and has no failing case; failure is rule 4. Among object types, which form a
singly rooted tree, the nearest common base class always exists and is unique. A least
upper bound need not exist. Under option 2 the law holds in the case of rule 3 by the
wording of the reading, not as a consequence of the merge.

Against option 1: it reads "supertype" as "class from which the type inherits", while
rules 1 and 2 just above it use verifier-assignable-to, which also relates a type to
its interfaces and one array type to another. Under option 1 the vectors of the third
row merge to `System.Array` although `B[]` is a smaller type that both are
verifier-assignable-to. Neither reading is forced by the text. The two authors split,
and the advisor, reading the passages independently, finds the text ambiguous.

**Working choice until ruled.** Option 1 (finding F-028), with the failed law recorded
(finding F-034). In the library, `Merge` uses `Closest` and `MergeLeast` uses
`LeastClosest`. The first row of the table is proved under both readings
(`Siblings.merged`, `Siblings.mergedLeast`). The second row is not proved. Of the
third, the library proves that the two chains of base classes meet at `System.Array`
and that `B[]` is a smaller upper bound (`Vectors.closest_is_array`,
`Vectors.array_not_least`). Observation request OR-015 is about this question.

#### Question 2. Is a boxed generic parameter an object type for merge rule 3?

**The text.** §I.8.2.4, of value types: "A boxed type is an object type and a boxed
value is an object." §I.8.9, in a note: "Array types, explicitly defined object types,
and boxed types are object types." §III.1.8.1.1: "This notion of boxed type is extended
to generic parameters." Against: §I.8.9.9 makes every object type inherit from
`System.Object`, and the standard gives a generic parameter no base class and a boxed
generic parameter only its declared constraints (§III.1.8.1.2.3, rule 8).

**Author 1.** Yes: every boxed type is an object type. **Author 2.** No: only boxes
of value types are.

**An input that separates them** (by hand). A generic parameter `X` constrained to an
interface `I`, and a class `D` that implements `I`. Merging boxed `X` with `D`: author
1 gives `I`; under author 2 the merge fails.

**Options.** (1) Not an object type: the merge of a boxed generic parameter with
anything it is not already related to fails. (2) An object type: the result depends
on question 1. Under option 1 of question 1 the standard gives a boxed generic
parameter no base class, so the example fails to merge under either answer here.

**Recommendation.** Option 1, under the convention proposed after question 10: the
text gives no decisive answer.

**Working choice until ruled.** Option 1 (finding F-029), marked in the finding as
resting on a convention that is not yet approved. The example is not proved in the
library.

#### Question 3. Does rule 6 of compatible-with cover vectors?

**The text.** §I.8.7.1: "5. T is a zero-based rank-1 array V[], and U is a zero-based
rank-1 array W[], and V is array-element-compatible-with W. 6. T is an array with rank
r and element type V, and U is an array with the same rank r and element type W, and V
is array-element-compatible-with W." §I.8.9.1 says that a vector "is distinct from a
single-dimensional array of the same element type that has a non-zero" lower bound.

**Author 1.** Rule 6 is about arrays that are not vectors. **Author 2.** Rule 6
covers every array, so a vector and a general array of rank 1 are compatible-with each
other when their element types are.

**An input that separates them** (by hand). `int32[]` against a general array of
rank 1 of `int32`: compatible-with in both directions under author 2, in neither under
author 1. Under author 2, through rule 7, a general array of rank 1 is also
compatible-with `IList<int32>`.

**Options.** (1) Rule 6 excludes vectors. (2) Rule 6 includes them.

**Recommendation.** Option 1. Under option 2, rule 5 says nothing that rule 6 does not
already say, and the standard treats a vector and a general array of rank 1 as
different types: Table I.2 in §I.8.9.1 calls `int32[]` a "vector of int32" and
`int32[1...5]` an "array, rank 1, of int32", the same split as rules 5 and 6.

**Working choice until ruled.** Option 1 (finding F-030). The library proves that
under it no rule at all relates a vector to a general array, in a program that
declares no general array as a base type or an interface
(`vector_not_compatible_general`).

#### Question 4. Is a boxed generic parameter assignable-to its constraints, or only verifier-assignable-to them?

**The text.** §III.1.8.1.1: "To accommodate generics, the type compatibility relation
is extended to deal with: … boxed generic parameters: a boxed generic parameter is
assignable-to (§I.8.7.3)the constraint types declared on the generic parameter."
§III.1.8.1.2.3, rule 8 of verifier-assignable-to, says the same of
verifier-assignable-to.

**Author 1.** Only rule 8 applies; assignable-to is not extended. Author 1 recorded no
finding. **Author 2.** The sentence adds a rule to assignable-to.

**An input that separates them** (by hand). `X` constrained to a class `C`: boxed `X`
is assignable-to `C` under author 2 and not under author 1. Both make it
verifier-assignable-to `C`.

**Options.** (1) Add the rule to assignable-to, as the sentence says. (2) Keep it in
verifier-assignable-to only.

**For option 1.** The sentence is normative and names assignable-to and its section.

**For option 2.** §I.8.7.3 defines assignable-to on location types ("A location type T
is assignable-to a location type U"), and a boxed type occurs only on the stack. If
assignable-to already held, rule 8 of verifier-assignable-to would add nothing to its
rule 3 ("T is assignable-to U according to the rules in §I.8.7.3"). The first half of
the same sentence, "a generic parameter is only assignable-to (§I.8.7.3) itself",
restates what §I.8.7.3 already gives and adds no rule.

**What each changes.** Verifier-assignable-to is the same under both, because it
includes assignable-to. No rule written so far tests assignable-to on a boxed type, so
the effect on a verdict is not established.

**Recommendation.** Option 2. It leaves §I.8.7.3 a relation on location types and
gives rule 8 work to do. The sentence in §III.1.8.1.1 is then read as announcing rule
8.

**Working choice until ruled.** Option 2 (finding F-031; proved of the example by
`boxed_param_not_assignable`).

#### Question 5. Do the rules of §I.8.7 for managed pointers apply to controlled-mutability managed pointers?

**The text.** §I.8.7, verification type, rule 2: "If T is a managed pointer type S&
and the reduced type of S is: …". §I.8.7.2: "T and U are both managed pointer types
and T is pointer-element-compatible-with U." §III.1.8.1.2.2: "Unlike ordinary managed
pointer types, a controlled-mutability managed pointer is not verifier-assignable-to
(§III.1.8.1.2.3) ordinary managed pointers". The note under §III.1.8.1.2.3 lists
controlled-mutability managed pointer types among the "types that can occur only on
the stack".

**Author 1.** No. A controlled-mutability pointer keeps its own verification type,
and for §I.8.7.2 it is not a managed pointer type. **Author 2.** Yes for the
verification type, which is reduced as for an ordinary pointer. For §I.8.7.2 author 2
also counts it as a managed pointer type, and then no rule relates it to anything, not
even to itself; author 2 recorded no finding on that half.

**Inputs that separate them.** A controlled-mutability pointer to `unsigned int32`
against one to `int32`: assignable-to under author 2, not under author 1 (proved in
author 1's draft). A controlled-mutability pointer against itself under the relation
for locations: holds under author 1, does not under author 2.

**What each changes.** Verifier-assignable-to gives the same answers under both, by
its own rules 4 and 5. Both authors record the effect on a verdict as not established.

**Options.** (1) The rules of §I.8.7 for managed pointers do not apply to
controlled-mutability pointers; only the rules of §III.1.8.1.2.3 that name them do.
(2) They apply as to ordinary managed pointers.

**Recommendation.** Option 1. §III.1.8.1.2.2 sets these pointers apart from "ordinary
managed pointer types", they are not location types, and the rules that are meant
for them name them. If §I.8.7.2 counted them as managed pointer types and related
them by pointer-element-compatible-with, a controlled-mutability pointer to `int32`
would be compatible-with an ordinary `int32&`, which §III.1.8.1.2.2 denies.

**Working choice until ruled.** Option 1 (finding F-032). Under it the relation for
locations is reflexive on every type (`location_refl`); under option 2 it is not
(`location_not_refl_controlledAsOrdinary`).

#### Question 6. What is the boxed form of a type that is not a value type?

**The text.** §III.1.8.1.2.3: "6. T is boxed V and U is the immediate base class of
V." §I.8.2.4: "For every value type, the CTS defines a corresponding reference type
called the boxed type." §III.4.1, the `box` instruction, Description: "If typeTok is a
reference type, the box instruction does returns val unchanged as obj." Its
Verifiability paragraph: "When typeTok represents a non-nullable value type or a
generic parameter, the resulting type is “boxed” typeTok; when typeTok is Nullable<T>,
the resulting type is “boxed” T. When typeTok is a reference type, the resulting type
is typeTok."

**Author 1.** Rule 6 takes the base class of whatever V is: for a class `C` that
extends `B`, boxed `C` is verifier-assignable-to `B`. **Author 2.** Every boxed type
other than a boxed enumeration or generic parameter has `System.ValueType` as its
base: boxed `C` is verifier-assignable-to `System.ValueType` and not to `B`. Both
authors say that a boxed reference type is outside what their draft is meant for.

**The third draft.** The worked rule for `constrained.` tests whether boxed thisType
is verifier-assignable-to the class the method belongs to, and takes "boxed" as given
(finding F-013).

**Options.** (1) There is no boxed form of a reference type: boxing a reference type
gives that type. (2) Author 1's answer. (3) Author 2's answer.

**Recommendation.** Option 1, on the text of §III.4.1. The advisor found the passage;
neither author nor the lead had cited it. It also explains §III.2.1's "a boxed
thisType" when thisType is a reference type: the result of boxing it is thisType
itself.

**Working choice until ruled.** Option 1 (finding F-033): the library defines the
boxed form of value types and generic parameters only (`Boxable`), and the two
authors' answers are recorded as other readings.

#### Question 7. Is an unmanaged pointer on the stack a `native int`?

Here the two authors agree with each other and differ from the third draft.

**The text.** §I.8.7 gives no rule for unmanaged pointer types: by "Otherwise, the
verification type is itself" such a type is its own verification type. §I.12.1.1.1:
"The metadata allows unmanaged pointers to be represented in a strongly typed manner,
but these types are translated into type native unsigned int for use by the VES."
Three more passages say the same. §III.1.1 lists among the types of the evaluation
stack "Pointer types (native unsigned int and &)". §III.1.1.5.1 says that marking
locations that contain unmanaged pointers as unsigned integers "is, in fact, how they
are treated by the CLI", and that unmanaged pointers "can be used in any way that an
integer can be used". §I.12.3.2.1 gives the types the evaluation stack holds, and
names no unmanaged pointer type; the "transient pointer" it mentions is deleted by the
augments document.

**Authors 1 and 2.** An unmanaged pointer type is a type of its own on the stack, and
is not assignable-to `native int`. Neither recorded a finding. **The third draft**
(finding F-011): an unmanaged pointer on the stack has type `native int`.

**Options.** (1) `native int`, by §I.12.1.1.1. (2) A type of its own, by the letter of
§I.8.7.

**What each changes.** Under option 2 a value loaded from a local or an argument
whose signature type is an unmanaged pointer is not a `native int`: arithmetic on it
(`add`) and indirection through it (`ldind`) are then invalid, and not merely
unverifiable, against §III.1.1.5.1.

**Within option 1** the standard does not say where the translation happens. If the
verification type of an unmanaged pointer type is already `native int`, then two
different unmanaged pointer types, and `native int`, are verifier-assignable-to one
another. If only the intermediate type is, they are not. The reconciled text takes
the first and records the second as another reading.

**Recommendation.** Option 1: four passages say in terms what the stack holds. Both
authors read §I.8.7 alone, which is what their brief pointed them to.

**Working choice until ruled.** Option 1, as F-011 has it. The three answers are the
readings `Reading.working`, `Reading.unmanagedNativeAtIntermediate` and
`Reading.unmanagedAsOwnType` in the library.

### Batch `definitions-2`: exception handling

In each of questions 8 to 10 a numbered rule of Partition I is satisfied and a
sentence in the description of an instruction in Partition III forbids more.
§I.12.4.2.8.2 says of an instruction that satisfies its rules: "(Obviously, the
instruction shall still follow all other validity rules.)" The three questions do not
stand alike, and each has its own recommendation.

#### Question 8. May a `leave` stay within a filter, a finally handler or a fault handler?

**The text.** §I.12.4.2.8.2.8, source rule 1: "If the source is within a filter,
fault handler, or finally handler, the target shall be within the same filter, fault
handler, or finally handler." §III.3.34: "Control cannot be transferred out of a
filter block except through the use of a throw instruction or executing the final
endfilter instruction. In particular, it is not valid to execute a ret or leave
instruction within a filter block." §III.3.35 says the same, in the same order, of a
finally or fault block.

**Author 1.** Allowed when the target is within the same block. **Author 2.** Not
allowed anywhere in such a block. **The third draft** (finding F-020): allowed.

**An input that separates them.** A protected block over address 0 with a finally
handler over addresses 1 to 3, and a `leave` at 1 whose target is 2. Author 1 accepts
(checked by an example in its draft); author 2 rejects (by hand; its draft checks the
same for a filter).

**Options.** (1) Allowed in all three kinds of block, as source rule 1 has it.
(2) Invalid in all three. (3) Allowed in a finally or fault handler, invalid in a
filter.

**What tells against option 2.** §I.12.4.2.7 allows an exception entry to be nested
within a finally or fault handler; only a filter may not enclose one. A protected
block cannot be exited by falling through, by a branch or by `ret`. So the only
instruction that can exit, without throwing, a protected block nested within a
finally handler is a `leave` whose source is also within that finally handler and
whose target is within it too. Under option 2 no such `leave` is valid, and source
rule 1 never applies to anything. The Partition III sentences open with "In
particular," after a sentence about control being transferred out of the block, which
allows them to be read as being about leaving the block. A filter can enclose no
protected block (§III.3.34: "It is not valid to embed a try block within a filter
block"), so this argument does not reach filters; hence option 3.

**Recommendation.** Option 1. The advisor found the argument from nesting; neither
author made it. This is finding F-020, on which the maintainer has so far made no
ruling. Observation request OR-001 is about it, and now has the nested case.

**Working choice until ruled.** Option 1, as F-020 stands: `LeaveAllowed` in the
library, with option 2 as `LeaveAllowedWithIII`. The input above and the nested case
are checked under both (`q8_partitionI`, `q8_withIII`, `q8_nested_partitionI`,
`q8_nested_withIII`).

#### Question 9. May a `rethrow` stand in a handler that is nested within a catch handler?

**The text.** §I.12.4.2.8.2.2: "Shall be enclosed in a catch handler", with the note
"The catch handler need not be the innermost enclosing exception-handling block. For
example, the rethrow may be within a finally that is within a catch." §III.4.24,
Correctness: "Correct CIL uses this instruction only within the body of a catch
handler (not of any exception handlers embedded within that catch handler)." §I.4.2
makes notes informative.

**Author 1.** Allowed: any enclosing catch handler suffices. **Author 2.** Not
allowed: the innermost handler around the `rethrow` must be the catch handler. **The
third draft** has no rule for `rethrow`.

**An input that separates them.** A catch handler over addresses 9 to 11 that
contains a protected block at 9 with a finally handler at 10, and a `rethrow` at 10.
Author 1 accepts (checked in its draft); author 2 rejects (checked in its draft).

**Options.** (1) Allowed, as the note says. (2) Invalid, as §III.4.24 says.

**Recommendation.** Option 2. The rule of Partition I says only "Shall be enclosed in
a catch handler", which option 2 keeps. What option 2 sets aside is a note, and the
sentence it follows is normative. A `rethrow` in a protected block nested within the
catch handler stays allowed under both. The note shows that the standard's authors
did not agree with themselves, so the question is still the maintainer's.

**Working choice until ruled.** Option 2 (finding F-060): `RethrowAllowed` in the
library, with option 1 as `RethrowAllowedPartitionI`; the input above is checked under
both (`q9_working`, `q9_partitionI`). Observation request OR-013 is about this
question.

#### Question 10. May a `rethrow` stand in a filter that lies within a catch handler?

**The text.** The passages of question 9, and §III.3.34: "Control cannot be
transferred out of a filter block except through the use of a throw instruction or
executing the final endfilter instruction", and later, "If an exception is thrown
inside the filter block, it is intercepted and a value of exception_continue_search is
returned." §II.19: "No two handlers (fault, filter, catch, or finally) can have the
same starting address".

**Author 1.** Allowed, and no finding: the catch handler encloses the filter.
**Author 2.** Not allowed, and a finding.

**An input that separates them.** A catch handler over addresses 1 to 5; in it a
protected block at 1 with a filter over 2 and 3 and its handler over 4 and 5; a
`rethrow` at 2.

**Two things are unclear.** Whether a filter is one of the "exception handlers
embedded within that catch handler" of §III.4.24: §II.19 counts a filter among the
handlers, and §I.12.4.2.7 keeps a filter apart from a handler region. And whether
`rethrow` is among the ways out of a filter that §III.3.34 allows: it is not the
`throw` instruction, but it throws an exception inside the filter.

**Options.** (1) Allowed. (2) Invalid.

**Recommendation.** Option 2, under the convention proposed below: the text gives no
decisive answer.

**Working choice until ruled.** Option 2 (finding F-061), marked in the finding as
resting on a convention that is not yet approved. The input above is checked under
both (`q10_working`, `q10_noEmbedded`). Observation request OR-014 is about this
question.

### A convention proposed: where the text gives no ground

The project's two working conventions, C-1 and C-2, each cover a class of findings
([`docs/conventions.md`](docs/conventions.md)). That page lists two classes with no
convention: two places conflict or one place can be read in two ways; and an undefined
term. Questions 2 and 10 are of those classes, and in neither does the lead find
ground in the text for preferring a reading.

**The question.** When a finding of those classes has readings between which the text
gives no ground to choose, which is the working choice?

**Options.** (1) *Convention C-3:* the reading that accepts less. (2) No convention:
the lead names a working choice for each such finding and says that it is arbitrary.
(3) The reading that accepts more.

**What each changes.** Under option 1 nothing is accepted on a reading that may be
wrong, and code that the other reading would accept is rejected until the maintainer
rules. Under option 3 the reverse. Under option 2 each case is argued alone.

**The text each rests on.** Option 1 rests on the passages C-2 rests on. §III.1.8:
"Correct CIL is CIL that executes on all conforming implementations of the CLI"; code
that only one of two readings accepts cannot be said to. §I.8.8: "Verification is
necessarily conservative". Neither passage speaks of a choice between readings, so
this is an extension of them, not an application. Options 2 and 3 rest on no text.

**Recommendation.** Option 1, as a working convention like the other two: in force
until ruled on, each application a finding that stays open.

## Part 2. Differences of scope, with the resolution proposed

The maintainer may overrule any of these. None changes an answer on an input that both
drafts cover.

| Batch | What one draft has and the other lacks | Proposed |
|---|---|---|
| 1 | Author 2 records, for a function pointer type, the number of generic parameters, where a variable argument list starts, and how `this` is declared; author 1 records only managed against unmanaged, following the augments document's "the only important bit is whether the calling convention is managed or unmanaged" | Take author 2's fuller record. Both authors raised the question of what the augments' sentence covers, since rule 2 for method signatures in §I.8.7.1 asks that calling conventions "match exactly"; it stays a finding. |
| 1 | Author 1 also refutes the converse law: two types can have a least upper bound and still not merge (two interfaces that both require a third) | Recorded as a second failed law (finding F-035), refuted under both readings of question 1 (`merge_not_complete`). |
| 1 | Author 2 states what happens when there is no stored state: the new state is stored | Take it; §III.1.8.1.3 says so. |
| 1 | Author 2 gives an executable form of the relations: a checker of certificates, proved to accept exactly the pairs in the relation. Author 1 gives none. Neither gives a procedure that decides the relations. | Take author 2's checker as the second form. The lack of a decision procedure is a matter for step 4: the worked rules take one as given. |
| 1 | Author 1 checks that a generic type is used with as many arguments as it declares | Taken as a separate definition (`ArityOk`); no other definition uses it yet. |
| 2 | Author 2 states the requirement of §II.19.5 and §II.19.6 on how a finally or fault handler ends, as a predicate over two facts supplied to it. Author 1 records the question and writes no predicate. Both allow a handler that ends by `throw`. | Take author 2's predicate, under the finding both raised. |
| 2 | Author 2 makes "there can only be one endfilter for any single filter block" (§III.3.34) a condition on the table; author 1 reaches it through the rule for `endfilter` | State it as a condition on the table. |
| 2 | Author 1 transcribes the file format of an exception clause (§II.25.4.6) and asks what an unknown flag value means | Leave the encoding out of the shared definitions: the charter gives the checker decoded input. Keep author 1's transcription for the conditions on the input. |

## Part 3. Differences of form

Where the drafts say the same thing in different shapes, the reconciled text takes one
author's shape for each module and says which. Two points are worth the maintainer's
eye.

- **Executable forms in `definitions-2`.** The charter asks that a definition be
  written twice and the two proved to agree. Author 2's second form of each predicate
  is Lean's own decision of the first, so the two cannot differ and the proof of
  agreement is immediate. Author 1 wrote each second form separately. The reconciled
  text takes author 1's.
- **Types in `definitions-1`.** Author 1 computes the instantiation of a generic
  type from its declaration, as §I.8.7 words it; author 2 takes instantiated results
  as input. Author 2's arrays cannot have rank 0; author 1's can. The reconciled text
  starts from author 2's shape, because author 2's draft has the executable form of
  the relations; rank 0 cannot be written. The instantiation of a generic type's base
  class and interfaces is then input, taken as already applied, and the library does
  not check it.

## Part 4. The laws

| Law | Author 1 | Author 2 |
|---|---|---|
| compatible-with (signature types): reflexive, transitive | by its rules 1 and 2 | the same |
| compatible-with (location types): reflexive | proved | proved except for controlled-mutability pointers, where it fails in author 2's definitions (question 5) |
| compatible-with (location types): transitive | proved | proved |
| assignable-to: reflexive, transitive | by its rules 1 and 2 | the same |
| verifier-assignable-to: reflexive | proved | proved |
| verifier-assignable-to: transitive | proved | proved |
| a successful merge gives a least upper bound | proved | refuted by a counterexample (question 1) |
| every pair with a least upper bound merges | refuted by a counterexample | not stated |

In the reconciled text, under the working choices: each of the first six rows is
proved, the relation for locations on every type; the seventh is refuted (finding
F-034) and proved under author 1's reading of question 1; the eighth is refuted under
both readings (finding F-035). Verifier-assignable-to is not antisymmetric: `int32`
and `native int` are each verifier-assignable-to the other (`int32_native_both`). So
a least upper bound, where there is one, need not be the only one.

Three of the laws hold because the standard's own rules 1 and 2 state reflexivity and
transitivity. Those "proofs" say only that the definition has those rules.

No law was asked of `definitions-2`. Author 1 states, and does not prove, that three
of its readings give the same answers on every well-formed exception table. The lead's
finding F-005 argues the same of "disjoint", also without proof.

## Part 5. Questions both authors raised and answered alike

Each is a finding with the working choice the two authors share: F-036 to F-044 in
batch 1, and among F-062 to F-079 in batch 2. Questions that only one author raised,
and on which the other's draft took the same side without a finding, are findings
too: F-046 to F-050 in batch 1, and F-063, F-067, F-071 and F-078 in batch 2. So is
"immediate base class" in rule 6 of verifier-assignable-to, which both raised
(F-045). They are listed
so that the maintainer can see what was read the same way twice. Batch 1: which types
are reference types, and where the null type may go; "itself" in rule 2 of the reduced
type, for an enumeration over `bool` or `char`; that each relation is the least
relation closed under its rules; "pointer-element-assignable-to", which the standard
uses and does not define, read as pointer-element-compatible-with; the "V" in rule 8
of verifier-assignable-to, read as U; that a boxed generic parameter with no
constraint is not verifier-assignable-to `System.Object`; that "S := T" in the merge
is verifier-assignable-to, although the text cites §III.1.8.1.2.2 (the lead's F-008,
read the same way by all three); the type `F` on the stack; equal numbers of
parameters in the rule for method signatures. Batch 2: one handler for each entry,
with several entries allowed to share a protected block; regions are half-open, a
region within another may share its ends, and a region may end where the code ends;
empty protected blocks and handlers are not allowed; a failure of a condition on the
table is invalid, not unverifiable; the rule on the order of entries binds a protected
block nested in another; handler starts must differ and filter starts are not
compared, although §II.19 says "No two handlers (fault, filter, catch, or finally) can
have the same starting address", which names a filter among the handlers; a branch may
enter a protected block at its first instruction, as Partition I allows, although the
descriptions of the branch instructions in Partition III say that control transfers
into such blocks "cannot be performed by this" instruction; a filtered handler is not
a catch handler for `rethrow`; "disjoint" means disjoint from the block that holds the
source (the lead's F-005 has the same working choice); every handler on a shared
protected block is associated with it; no stack condition on a branch to the start of
a protected block; a handler may end by `throw`.

Both authors also copied the rules for method signatures in §I.8.7.1 as printed: "P
is assignable-to Q" for each parameter and "Q is assignable-to P" for the return type.
The direction is the standard's own, and the reconciled text keeps it.

## Part 6. Doubts that a draft settled without a finding

- Batch 2, both authors: `rethrow` outside a catch handler and `jmp` out of a
  protected block are marked invalid. The texts say that the exception thrown is
  "undefined" (§III.4.24) and that "results are undefined" (§III.3.37). The reconciled
  text records a finding.
- Batch 2, author 1: §III.3.46 says that `leave` "can be used to exit a try, filter,
  or catch block". Author 1 forbids leaving a filter and does not mention the phrase.
  Author 2 and the lead (F-010) record the conflict; all three take the same side.
- Batch 2, neither author: the Verifiability paragraph of `leave` says only "See
  §III.1.8 for details" (the lead's F-004). Both authors make a failed rule invalid.
- Batch 1, author 1: question 4. Batch 1, author 2: the second half of question 5.
  Batch 1, both authors: question 7.

## Part 7. Slips in the drafts

These are not readings. The reconciled text corrects them.

- Batch 1, author 1 cites §III.1.8.1 for two paragraphs that are in §III.1.8.1.1.
- Batch 2, author 2 cites sentence 2 of §II.19, paragraph 1, for what sentence 3 says.
- Batch 1, author 2's finding on the merge says that the notation "U := T" is specified for the
  rest of Partition III; the text says it is "sometimes used".
