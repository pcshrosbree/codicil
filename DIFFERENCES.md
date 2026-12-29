# Differences between the drafts of the shared definitions

> **TL;DR:** Two authors independently drafted the shared definitions for CIL types,
> the merge of stack states and exception handling, from the text of ECMA-335.
> Comparing the drafts with each other, and with what the lead had already written,
> raised eleven questions about the standard. They are set out below as they were put
> to the maintainer, with one proposed convention, and with the maintainer's decision
> on each. Two questions are ruled, and the convention is adopted. Nine questions stay
> open: for each the library uses a provisional answer, called its working choice. The
> biggest open question is what type a stack slot gets when two object types merge.
> Under one reading the library proves that every successful merge gives a least upper
> bound. Under the other it proves a counterexample.

This page records how the lead compared and reconciled the drafts of the shared
definitions (step 3 of the project), by the procedure in
[`docs/process.md`](docs/process.md), section 3. The maintainer decides
which readings to adopt.

## Later batches

This page is about the shared definitions (step 3). Each batch of rules after them has a
page of its own under `docs/differences/`.

| Batch | Page | Questions for the maintainer | State |
|---|---|---|---|
| `relations-decide` | [the two procedures that decide the relations on types](docs/differences/relations-decide.md) | None | Reconciled |
| `loads-stores` | [the rules for twelve families of loads and stores](docs/differences/loads-stores.md) | A: what may be done with an uninitialized `this` (F-103, F-104, F-108, F-110, F-117). B: the type of `this` in a virtual method of a value type (F-102). | Reconciled. Decided on 2026-12-21. A and B: no ruling; the working choices stand until the cases of requests OR-019 and OR-020, both approved as written, have been observed. A third question, C, on the working choice of F-011: a managed pointer to an unmanaged pointer type has the verification type `native int&`. F-011 stays open for observation (request OR-021). |
| `numeric` | [the rules for nine families of arithmetic, comparison and conversion instructions](docs/differences/numeric.md) | D: a method pointer as an operand (F-121). E: whether the box of Table III.4 for two object references admits `cgt.un` (F-134). | Reconciled. Decided on 2026-12-22. D: no ruling; the working choice stands until the cases of requests OR-023 and OR-036 have been observed. E: **ruled, on the text (R-003): option 1.** The box admits `cgt.un`. Requests OR-022 and OR-023 are approved as written. |
| `objects` | [the rules for thirteen families of instructions on objects, fields, arrays and addresses](docs/differences/objects.md) | G: a load, a store or an initialization wider than the location (F-144, F-027). H: a store to an init-only field (F-161). J: `newobj` of a constructor of an abstract class (F-165). K: a delegate made by `ldftn` for a virtual method (F-167). | Reconciled. Decided on 2026-12-22. G, H, J and K: no ruling; the working choices stand until the cases of requests OR-024, OR-025, OR-026 and OR-027, in that order, have been observed. Requests OR-024 to OR-033 are approved as written. |
| `branches` | [the rules for twenty families of branches and other transfers of control](docs/differences/branches.md) | L: the operand of `brtrue` (F-204). | Reconciled. Decided on 2026-12-22. L: no ruling; the working choice stands until the cases of request OR-034 have been observed. Requests OR-034 to OR-037 are approved as written. |
| `calls-prefixes` | [the rules for `call` and `callvirt`, and the rule on the list of prefixes](docs/differences/calls-prefixes.md) | N: the type of `this` for a method of a value type (F-268, F-269). Q: a call of an array's `Address` method (F-023). R: the verdict of an argument or a `this` of the wrong type (F-001, with F-109). | Reconciled. Decided on 2026-12-22. N, Q and R: no ruling; the working choices stand until the cases of requests OR-038 (N), OR-039 with OR-010 (Q) and OR-040 (R, for F-001 and F-109 jointly) have been observed. Requests OR-038 to OR-041 are approved as written. |
| `ldloc` | [the rule for `ldloc`](docs/differences/ldloc.md) | S: whether a load is verifiable without the localsinit flag where the local variable has been assigned (F-006). | Reconciled. Decided on 2026-12-24. S: no ruling; the working choice, that the flag is needed, stands until the case of request OR-003 has been observed. |
| `method-flow` | [what the standard asks of a whole method about the flow of control and the stack](docs/differences/method-flow.md) | T: whether the conditions that read no state bind code that control never reaches (F-310). U: whether it is invalid for two slots of different kinds to meet (F-324). V: what the token of a catch handler may name, and what the handler receives (F-308, F-314). W: which methods are verifiable where the order in which a method is followed decides the outcome (F-328). X: two arrivals that the stack alone cannot tell apart (F-313, F-318). | Reconciled. Decided on 2026-12-23. T to X: no ruling; the working choices stand until their cases have been observed. Requests OR-043 (T), OR-044 (U), OR-045 (V) and OR-046 (W) have the cases. OR-048 is on question X: it has cases for other readings of its two findings, and says that no method is known that separates its two arrivals from the working choice. The page also sets out a consequence on which both authors agree: no method with a tiny header is verifiable (F-309). |
| `method-marks` | [what a verifier keeps along the paths of a method about `this`](docs/differences/method-marks.md) | Y: where a path on which `this` is constructed meets one on which it is not, whether a later call of a constructor counts, and whether a value is restricted for what the other path owes (F-334, F-336). Z: whether the judgment follows where a managed pointer came from (F-340). AA: whether `ldarg.0` in a static method is "the result of ldarg.0" (F-330). | Reconciled. Decided on 2026-12-23. Y and AA: no ruling; the working choices stand until their cases have been observed. Z: the library tracks no origin of a managed pointer for now, as a decision of scope and not a ruling on the text; F-340 stays open for observation. The page also has a note on three points where both authors read otherwise than a working choice of a rule that is already published (F-212, F-269, F-279); those working choices are unchanged. Requests OR-050 (Y), OR-052 (Z), OR-053 (AA, and F-269), OR-055 (F-279) and OR-056 (F-212) have the cases. |

## The maintainer's decisions

The maintainer decided on 2026-12-20. A decision that chooses a reading is a *ruling*
and is recorded in [`RULINGS.md`](RULINGS.md). The maintainer rules at once where the
text decides. Where the text is ambiguous or in conflict, the finding stays open under
its working choice until its cases have been observed.

| Question | Finding | Decision |
|---|---|---|
| 1 | F-028 | No ruling. The working choice stands until the cases of request OR-015 have been observed. |
| 2 | F-029 | No ruling. The working choice stands. The question waits on question 1. |
| 3 | F-030 | **Ruled, on the text (R-001): option 1.** Rule 6 does not cover vectors. Request OR-017 is written all the same: a ruling on the text does not end observation. |
| 4 | F-031 | No ruling. The working choice stands. Its effect is to be worked out when a rule first needs the finding. |
| 5 | F-032 | No ruling. The working choice stands. Its effect is to be worked out when a rule first needs the finding. |
| 6 | F-033 | **Ruled, on the text (R-002): option 1.** A reference type has no boxed form. Under the same ruling a typed reference has none either, and the definitions were changed. |
| 7 | F-011 | No ruling. The working choice stands. Its effect on arithmetic has been worked out, and request OR-016 has a case that adds an integer to an unmanaged pointer. |
| 8 | F-020 | No ruling. The working choice stands until the cases of request OR-001 have been observed. |
| 9 | F-060 | No ruling. The working choice stands until the cases of request OR-013 have been observed. The maintainer noted that the normative sentence favours option 2, and holds the ruling because the request is ready and nothing waits on it. |
| 10 | F-061 | No ruling. The working choice stands until the case of request OR-014 has been observed. |
| 11 | F-044 | No ruling. The working choice stands. A request is to be written once a method that separates the readings can be written with instructions that have rules. One can: request OR-018. |
| Convention C-3 | F-061 | **Adopted** as a working convention. It applies only where the advisor has read the passages independently and agrees that the text gives no ground. Each application names C-3 and stays open for a ruling of its own. |
| The wording of C-2 | F-065 | The second sentence of C-2 now covers a shared definition as well as a clause ([`docs/conventions.md`](docs/conventions.md)). |
| Parts 2 and 3 | | Accepted as proposed, with two additions, which are made below. |

The maintainer also asked three further questions, about rules of the standard and of
the augments document as they are printed. They are answered in Part 5, and are
findings F-051 to F-053.

Part 1 is kept as it was put to the maintainer. A paragraph headed "Decision" at the
end of each question gives the outcome, and says what has changed in the library since.
A result of an observation that differs from a ruling is recorded as a divergence; it
does not change the ruling by itself.

## How to read this page

- **The drafts.** There were two batches. `definitions-1` covers the types, the
  relations *compatible-with*, *assignable-to* and *verifier-assignable-to*, the merge
  of stack states, and the laws asked of them. `definitions-2` covers the exception
  table, its regions, and the restrictions on control flow. Each batch was drafted by
  two authors, called **author 1** and **author 2** here. Each worked in a sandbox
  with the standard, the augments document (the .NET runtime's addendum to ECMA-335),
  the format notes and one worked rule, and
  nothing else: no network, no other file, no history. All four drafts build, and a
  scan found no construct the project forbids.
- **The third draft.** The page uses this name for what the lead had already written
  on the same ground, in the worked rules or their findings. It is not a third
  independent draft. It is compared in the same way, and has no more weight than
  either draft.
- **Kinds of difference.** A difference of *reading*: the two definitions give
  different answers on some input. A difference of *scope*: one draft covers what the
  other leaves out. A difference of *form*: the same content in another shape. Only
  differences of reading are questions for the maintainer. For the others the page
  gives the resolution the lead proposes.
- **Examples.** Most questions give an input on which the readings differ. Where a
  draft's answer on it carries a label, "proved" means proved in that author's draft,
  "checked" means checked there by an evaluated example, and "by hand" means that the
  lead worked it out from the draft's definitions. The paragraph on the working choice
  says separately what the reconciled library proves or checks.
- **A working choice** is the reading the library uses until the maintainer rules. It
  is not a decision. A *finding* is the library's record of a question about the
  standard: it lists the readings and names the working choice. Each question below
  gives its finding number, and [the index by finding](docs/generated/by-finding.md)
  gives its text.
- **The reconciled text** is in `Codicil/Types/` and `Codicil/Exceptions/`. It gives
  the working choice and most of the other readings their own named definitions, so
  that a ruling for one of those readings selects a definition that is already
  written. Where a reading is recorded only in the text
  of its finding, the question says so. [The definitions
  page](docs/generated/definitions.md) lists each recorded definition with the passages it
  rests on. When this page was written, no rule used these definitions. The rules for
  the loads and stores now use those on types. The effect on those rules of the readings
  in questions 4, 5 and 6 has since been worked out, and so has that of a second
  reading in question 7. The questions below are kept as they were put. The last section
  of [`docs/differences/loads-stores.md`](docs/differences/loads-stores.md) gives the
  results.
- **A convention, proposed.** In questions 2 and 10 the lead finds no ground in the
  text for preferring a reading. After question 10 the lead proposes a third working
  convention for such cases, where one reading accepts more than the other: take the
  reading that accepts less. Question 10 follows it meanwhile. Question 2 would come
  under it only if question 1 were not ruled for its working choice. The convention
  was not in force when the questions were put; the maintainer has since adopted it.
- **Observation requests** (OR-001 and so on, in
  [`observations/`](observations/README.md)) each give small methods on which a
  finding's readings give different verdicts. Observers, who take no part in writing
  the rules, are to run them on implementations later. Where a question has one, the
  page names it.
- **How the authors were confined.** Both authors of both batches ran in a sandbox
  that enforces the four conditions of the process page. The project's advisor, who
  also read the disputed passages independently, audited the record of each run. For
  author 1's two runs the text of the sandbox's start-up test was not saved; the
  transcripts and request logs of those runs were audited in full.
- **Reviews.** After the reconciled text was written, independent reviews by a model
  of another family, and readability rounds, were folded into this page and into the
  library. They overturned one argument of this page (question 5), corrected three
  claims (question 7), showed that question 2 does not yet meet the condition of the
  proposed convention, and moved one difference from Part 2 to Part 1 (question 11).
  Each of those questions says so.

Section references are to ECMA-335, 6th edition.

## Part 1. Questions for the maintainer

### Batch `definitions-1`: types, relations and the merge (questions 1 to 7 and 11)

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
| Classes `C1` and `C2` extend `B`; both implement `I`, which `B` does not | the merge fails: `B` and `I` are both common supertypes and neither is verifier-assignable-to the other (by hand) | `B` (by hand) |
| Vectors `D1[]` and `D2[]`, where `D1` and `D2` extend `B` and implement no interface | `B[]` (by hand) | `System.Array` (by hand) |

**What it does to the law.** The maintainer asked for a proof that the merge is a
least upper bound. Both authors state the law the same way: whenever the merge
succeeds, its result is a least upper bound under verifier-assignable-to, for types
and, slot by slot, for stacks.

- Under author 1's reading the law is a theorem. In the case of rule 3 it holds
  because the reading defines V as a least upper bound.
- Author 2 proves that the law fails under author 2's reading: `Left` and `Right`
  merge to `System.Object`, and `Shared` is a smaller upper bound.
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
3. *Any minimal common supertype:* a common supertype with no smaller common
   supertype. Where there are several, the same two types have several merges. Both
   authors list this reading; neither takes it. The library records it in the
   finding's text only.

**Recommendation.** Option 1. Rule 3 applies when "S and T are both object types".
Its words "let V be the closest common supertype" presuppose that there is one, and
only one. Rule 3 gives no failing case; failure is rule 4. Among object types, which
form a singly rooted tree, the nearest common base class always exists and is unique.
A least upper bound need not exist. Under option 2 the reading itself makes the result
of rule 3 a least upper bound whenever that rule succeeds, so the law says nothing
there about the merge.

Against option 1: it reads "supertype" as "class from which the type inherits", while
rules 1 and 2 just above it use verifier-assignable-to, which also relates a type to
its interfaces and one array type to another. Under option 1 the vectors of the third
row merge to `System.Array` although `B[]` is a smaller type that both are
verifier-assignable-to. Neither reading is forced by the text. The two authors split,
and the advisor, reading the passages independently, finds the text ambiguous.

**Working choice until ruled.** Option 1 (finding F-028), with the failed law recorded
(finding F-034). In the library, `Merge` uses `Closest` and `MergeLeast` uses
`LeastClosest`. The first row of the table is proved under both readings
(`Siblings.merged`, `Siblings.mergedLeast`). The second row is not proved in the
library. For the third row, the library proves that the two chains of base classes
meet at `System.Array` and that `B[]` is a smaller upper bound
(`Vectors.closest_is_array`, `Vectors.array_not_least`). Observation request OR-015 is about this question.

**Decision (2026-12-20).** No ruling. The working choice stands until the cases of request OR-015 have been observed.

#### Question 2. Is a boxed generic parameter an object type for merge rule 3?

**The text.** §I.8.2.4, of value types: "A boxed type is an object type and a boxed
value is an object." §I.8.9, in a note: "Array types, explicitly defined object types,
and boxed types are object types." §III.1.8.1.1: "This notion of boxed type is extended
to generic parameters." Against: §I.8.9.9 makes every object type inherit from
`System.Object`, while the definitions of §I.8.7 give a generic parameter no direct
base class, and rule 8 of verifier-assignable-to relates a boxed generic parameter
only to the constraints "declared on" it. §II.9.11 says of constraints that "if none
is specified, the CLI defaults to inheriting from System.Object"; whether that default
counts as a declared constraint is finding F-041, which both authors answered "no"
without citing the sentence.

**Author 1.** Yes: every boxed type is an object type. **Author 2.** No: only boxes
of value types are.

**An input that separates them under author 1's reading of question 1** (by hand). A
generic parameter `X` constrained to an interface `I`, and a class `D` that implements
`I`. Take question 1 as author 1 reads it. If boxed `X` is an object type, merging it
with `D` gives `I`. If it is not, the merge fails.

**Options.** (1) Not an object type: rule 3 does not apply, so a boxed generic
parameter merges only with a type that rule 1 or rule 2 of the merge already relates
it to. (2) An object type: the result depends
on question 1. If the merge uses the nearest common base class (question 1, option 1),
the example fails to merge under either answer here, because the standard gives a
boxed generic parameter no base class.

**Recommendation.** Option 1. The text gives no decisive answer. Under the working
choice of question 1 the two options give the same merges, by the argument just
given, so nothing turns on the choice at present. If question 1 is ruled for the least
upper bound, or for any minimal common supertype (its options 2 and 3), option 1 here
is the reading that accepts less: under either, the example merges to `I` only if
boxed `X` is an object type. The convention proposed after question 10 would then
cover it. An earlier version of this page rested the
choice on that convention outright; the independent review pointed out that the
convention's own condition is not met while the two options accept the same.

**Working choice until ruled.** Option 1 (finding F-029). The example is not proved in
the library, and neither is the statement that the two options give the same merges
under the working choice of question 1. Option 2 here changes a merge only if
question 1 is also answered with its option 2 or its option 3. The finding therefore
records the effect of this question alone as not established.

**Decision (2026-12-20).** No ruling. The working choice stands, and the question
waits on question 1. Convention C-3 is now adopted, and still does not apply here while
the two options accept the same code.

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
author 1. Under author 2's reading, rule 7 then also makes a general array of rank 1
of `int32` compatible-with `IList<int32>`.

**Options.** (1) Rule 6 excludes vectors. (2) Rule 6 includes them.

**Recommendation.** Option 1. Under option 2, rule 5 says nothing that rule 6 does not
already say, and the standard treats a vector and a general array of rank 1 as
different types: Table I.2 in §I.8.9.1 calls `int32[]` a "vector of int32" and
`int32[1...5]` an "array, rank 1, of int32", the same split as rules 5 and 6.

**Working choice until ruled.** Option 1 (finding F-030). For a program that declares
no general array as a base type or an interface, the library proves that under this
option a vector is never compatible-with a general array
(`vector_not_compatible_general`).

**Decision (2026-12-20).** Ruled, on the text: option 1 (ruling R-001). Rule 6 does
not cover vectors. A request is written all the same (OR-017).

#### Question 4. Is a boxed generic parameter assignable-to its constraints, or only verifier-assignable-to them?

**The text.** §III.1.8.1.1: "To accommodate generics, the type compatibility relation
is extended to deal with: … boxed generic parameters: a boxed generic parameter is
assignable-to (§I.8.7.3)the constraint types declared on the generic parameter."
Rule 8 of verifier-assignable-to (§III.1.8.1.2.3) says the same of that relation. Two
more passages use assignable-to of a type that occurs only on the stack. §III.3.45
says that `ldnull` "produces a value of the null type (§III.1.8.1.2) that is
assignable-to (§I.8.7.3)any other reference type". Rule 9 of verifier-assignable-to
says the same of that relation. §II.9.11 says that generic
parameters can be instantiated only with generic arguments that are "assignable-to
(§I.8.7.3) (when boxed) each of the declared constraints". That sentence is about
the generic arguments an instantiation supplies; it is not confined to a boxed
generic parameter.
The augments document amends that paragraph of §II.9.11 and keeps "assignable-to".

**Author 1.** Only rule 8 applies; assignable-to is not extended. Author 1 recorded no
finding. **Author 2.** The sentence of §III.1.8.1.1 adds a rule to assignable-to.

**An input that separates them** (by hand). `X` constrained to a class `C`: boxed `X`
is assignable-to `C` under author 2 and not under author 1. Both make it
verifier-assignable-to `C`.

**Options.** (1) Add the rule to assignable-to, as the sentence says. (2) Keep it in
verifier-assignable-to only.

**For option 1.** The sentence is normative and names assignable-to and its section,
and so do the sentences of §III.3.45 and §II.9.11.

**For option 2.** §I.8.7.3 defines assignable-to on location types ("A location type T
is assignable-to a location type U"), and a boxed type occurs only on the stack. If
assignable-to already held, rule 8 of verifier-assignable-to would add nothing to its
rule 3 ("T is assignable-to U according to the rules in §I.8.7.3"). In
§III.1.8.1.1 the bullet before the one on boxed generic parameters, "a generic
parameter is only assignable-to (§I.8.7.3) itself", restates what §I.8.7.3 already
gives and adds no rule. The sentence of §III.3.45
stands to rule 9 in the same way: if it added a rule for the null type to
assignable-to, rule 9 would add nothing to rule 3. Option 1 as the library states it
(`BoxedConstraintRule`) adds only the rule for a boxed generic parameter.

**What each changes.** On the example both readings make boxed `X`
verifier-assignable-to its constraint, through rule 8. The library has no proof that
the two readings agree on verifier-assignable-to for every input: the rule for method
signatures compares parameters by assignable-to, so a change to assignable-to can
reach verifier-assignable-to through method signature types. No rule written so far
tests assignable-to on a boxed type, so the effect on a verdict is not established.

**Recommendation.** Option 2. It leaves §I.8.7.3 a relation on location types and
gives rules 8 and 9 work to do. The sentences of §III.1.8.1.1 and §III.3.45 are then
read as saying in prose what those two rules state. The words of §II.9.11 are read as
meaning verifier-assignable-to, since a boxed type of any kind occurs only on the
stack. The case for option 1 is stronger than the first draft of this page allowed:
three normative sentences use the word. A ruling here should cover the null type and
the sentence of §II.9.11 too.

**Working choice until ruled.** Option 2 (finding F-031). The library proves that
boxed `X` is not assignable-to `C` in the example, and is verifier-assignable-to it
(`boxed_param_not_assignable`, for a constraint that is its own verification type).

**Decision (2026-12-20).** No ruling. The working choice stands. The effect of the
other reading is to be worked out when a rule first needs the finding.

Since then, the rules for the loads and stores have become the first to use these
definitions, and the effect on them has been worked out. The other reading changes a
store only where a generic parameter is constrained to a type that is not its own
verification type. Finding F-031 and the last section of
[`docs/differences/loads-stores.md`](docs/differences/loads-stores.md) give the case.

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
also counts it as a managed pointer type. But author 2's rule for two managed pointers
is written for ordinary ones only, so no rule of §I.8.7.2 relates a
controlled-mutability pointer to anything, not even to itself. Author 2 recorded no finding on that half.

**Inputs that separate them.** Author 2 makes a controlled-mutability pointer to
`unsigned int32` assignable-to one to `int32`; author 1's draft proves that under its
reading it is not. Under author 1 the relation compatible-with on location types
relates a controlled-mutability pointer to itself; under author 2 it does not.

**What each changes.** On these inputs verifier-assignable-to gives the same answers
under both, by its own rules 4 and 5; that it does everywhere is not proved, for the
reason given under question 4. Both authors record the effect on a verdict as not
established.

**Options.** (1) The rules of §I.8.7 for managed pointers do not apply to
controlled-mutability pointers; only the rules of §III.1.8.1.2.3 that name them do.
(2) Author 2's draft: the verification type is reduced, and the pointer counts as a
managed pointer type that no rule of §I.8.7.2 relates. (3) The rules apply to both
kinds of managed pointer, each kind kept apart: two controlled-mutability pointers are
compatible-with each other when their verification types are identical, and never with
an ordinary pointer. Neither author took option 3, and the library records it in the
finding's text only.

**Recommendation.** Option 1. §III.1.8.1.2.2 sets these pointers apart from "ordinary
managed pointer types", they are not location types, and the rules that are meant
for them name them. Option 3 is as consistent with the passages as option 1, and
differs from it on the first input above. Option 2 loses reflexivity because of how
author 2 wrote the rule; the reading itself does not require that. An earlier version of this page argued that counting
these pointers as managed pointer types would make one compatible-with an ordinary
pointer; the independent review showed that argument to be wrong, since the two kinds
never have identical verification types.

**Working choice until ruled.** Option 1 (finding F-032). Under it compatible-with on
location types is reflexive on every type (`location_refl`); under option 2 it is not
(`location_not_refl_controlledAsOrdinary`).

**Decision (2026-12-20).** No ruling. The working choice stands. The effect of the
other readings is to be worked out when a rule first needs the finding.

Since then, the effect on the rules for the loads and stores has been worked out.
Neither other reading changes a load or a store: finding F-032, and the last section of
[`docs/differences/loads-stores.md`](docs/differences/loads-stores.md). On 2026-12-22 the effect on
all the rules of the library was worked out. Both other readings change the type that a call pushes
after `readonly.`, and the clause on that type now cites the finding
([`docs/differences/calls-prefixes.md`](docs/differences/calls-prefixes.md), Part 7).

#### Question 6. What is the boxed form of a reference type?

**The text.** §III.1.8.1.2.3: "6. T is boxed V and U is the immediate base class of
V." §I.8.2.4: "For every value type, the CTS defines a corresponding reference type
called the boxed type." §III.4.1, the `box` instruction, Description: "If typeTok is a
reference type, the box instruction does returns val unchanged as obj." Its
Verifiability paragraph: "When typeTok represents a non-nullable value type or a
generic parameter, the resulting type is “boxed” typeTok; when typeTok is Nullable<T>,
the resulting type is “boxed” T. When typeTok is a reference type, the resulting type
is typeTok."

Both authors say that a boxed reference type is outside what their draft is meant
for. These are the answers their definitions give if applied to one. **Author 1.**
Rule 6 takes the base class of whatever V is: for a class `C` that extends `B`, boxed
`C` is verifier-assignable-to `B`. **Author 2.** Every boxed type other than a boxed
enumeration or generic parameter has `System.ValueType` as its base: boxed `C` is
verifier-assignable-to `System.ValueType` and not to `B`.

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
boxed form of value types and generic parameters only (`HasBoxedForm`), and the two
authors' answers are recorded in the finding's text only. Their effect on a verdict is
not established. No instruction produces the boxed form of a class, so the effect
depends on how a rule forms "a boxed thisType" (finding F-013). The finding also records that
§I.8.2.4 excludes typed references from the types `box` applies to, while the
definitions give a typed reference a boxed form.

**Decision (2026-12-20).** Ruled, on the text: option 1 (ruling R-002). A reference
type has no boxed form; boxing it gives the type itself (§III.4.1). The ruling also
settles the typed reference: §I.8.2.4 lists among the boxable types "A value type
(including instantiations of generic value types) excluding typed references", and
§I.8.6.1.3 says of the typed reference type that "It shall not be boxed", words the
augments document keeps where it moves the sentence. The
definitions were changed so that a typed reference has no boxed form (`BoxableValue`;
`typedref_no_boxed_form`). The reading under which it has one is kept in the finding as
another reading.

#### Question 7. Is an unmanaged pointer on the stack a `native int`?

Here the two authors agree with each other and differ from the third draft. The
passages below speak of `native unsigned int`; its verification type is `native int`
(§I.8.7, verification type, rule 1), so on the stack a verifier tracks a `native
unsigned int` as `native int`.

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
whose signature type is an unmanaged pointer is not a `native int` to the verifier.
What an instruction then makes of it is a further choice, which the standard leaves
open. For `ldind`, the other reading recorded in F-011 has the instruction accept such
an address as correct CIL, since its description names "an unmanaged pointer" beside
`native int`.

For arithmetic, §III.1.1.5 defines adding an integer to a pointer, of either kind, and
says "None of these operations is allowed in verifiable code". §III.1.8 names "the
pointer arithmetic versions of add" among the uses that are not verifiable. The
operand table of `add` does not decide between the options: §III.1.5 says that its
types are "the type as tracked by the CLI rather than the more detailed types used by
tools such as CIL verification". Under option 2 a rule can tell an unmanaged pointer
from an integer, and so can make arithmetic on one unverifiable, as §III.1.1.5 says.
Under option 1 it cannot. The verifier sees only a `native int`, and for `native
int` plus `int32` the table gives a verifiable result. This counts against option 1. F-011 records the effect
of its other reading as a change of verdict only, which fits `ldind`; for arithmetic
the effect is not established.

**Within option 1** the standard does not say where the translation happens: at the
verification type, or only at the intermediate type. The library states both. On an
unmanaged pointer type and `native int` the two placements give the same answers:
under both, each is verifier-assignable-to the other, and so is any unmanaged pointer
type to any other (`unmanaged_native_both`). Under the second placement this follows
from rule 3 of assignable-to, which relates two types with the same intermediate type.
The placements differ in the verification type of an unmanaged pointer type: `native
int` under the first, the type itself under the second. A value loaded from a local or
an argument has the intermediate type of the declared type (§III.3.38 and §III.3.43,
Verifiability), which is `native int` under both. The placements differ where an
instruction uses the verification type itself. §III.3.44 says that `ldloca` gives "a
managed pointer to the verification type (§I.8.7) of the local variable". For a local
declared as an unmanaged pointer to `int32`, that is a managed pointer to `native int`
under the first placement and a managed pointer to the unmanaged pointer type under
the second (by hand; the library has no rule for `ldloca` yet). The reconciled text
takes the first and records the second as another reading.

Earlier versions of this page made three claims here that the reviews showed to be
wrong: that under option 2 these instructions are invalid; that the two placements
differ on whether an unmanaged pointer type and `native int` are verifier-assignable-to
each other; and that the placements differ in the type the stack state records for a
loaded value.

**Recommendation.** Option 1: four passages say in terms what the stack holds. Both
authors read §I.8.7 alone, which is what their brief pointed them to. Against option 1
is its consequence for pointer arithmetic, given above.

**Working choice until ruled.** Option 1, as F-011 has it. The three answers are the
readings `Reading.working`, `Reading.unmanagedNativeAtIntermediate` and
`Reading.unmanagedAsOwnType` in the library.

**Decision (2026-12-20).** No ruling. The working choice stands. The maintainer asked
for the effect on arithmetic to be worked out, since `add` has a rule, and for a
request with a case that adds an integer to an unmanaged pointer. The effect is now
recorded in F-011. Under the working choice a value loaded from a location of unmanaged
pointer type is a `native int`, and adding an `int32` to it is verifiable. Under the
other reading the value keeps its pointer type (`unmanaged_loaded_as`), and the
addition is the arithmetic on a pointer that §III.1.1.5 excludes from verifiable code.
So the other reading makes unverifiable an `add` that the working choice accepts. No
rule for `add` under the other reading is written. Request OR-016 has the case.

Since then, the effect on the rules for the loads and stores has been worked out, and
finding F-011 records a second other reading. As the working choice then stood, each other
reading accepted a store that it rejected, and rejected one that it accepted. On 2026-12-21
the maintainer extended the working choice, without ruling on the finding: a managed pointer
to an unmanaged pointer type, such as `int32*&`, has the verification type `native int&`. The
last section of [`docs/differences/loads-stores.md`](docs/differences/loads-stores.md) gives
the reason and the effect.

The rules for `ldloca` and for `add` and `sub` have also been written since. `add` and `sub`
state the condition that option 2 calls for, in their clause `addresses`, under finding
F-123. Examples run `add` on what a load gives under each of the three readings:
[`docs/differences/numeric.md`](docs/differences/numeric.md).

#### Question 11. Which parts of a calling convention must match between two method signatures?

This question is numbered 11 because an earlier version of this page listed it in
Part 2, as a difference of scope. The independent review pointed out that it changes
an answer, so it belongs here.

**The text.** §I.8.7, on determining a type from a signature: "iv) Any calling
convention is considered part of the type." The augments document, under "Function
Pointer Type Identity", changes that to "Whether the calling convention is managed or
unmanaged is considered part of the type", and introduces the change with: "The
unmanaged calling convention of the function pointer type no longer contributes to the
type identity. For the purposes of type identity, the only important bit is whether
the calling convention is managed or unmanaged." §I.8.7.1, method-signature
compatible-with, rule 2: "The calling conventions of T and U shall match exactly,
ignoring the distinction between static and instance methods". §I.8.6.1.5 lists what a
method signature is composed of: "a calling convention", "the number of generic
parameters, if the method is generic", the parameters and the result; and says that
with the vararg constraint "the calling convention shall be one that supports variable
argument lists".

**Author 1.** A method signature type records of its calling convention only whether
it is managed, so nothing else of it is compared. **Author 2.** It also records the
number of generic parameters and where a variable argument list starts, and both are
compared. Both authors raised the question.

**An input that separates them** (by hand). Two method signature types, both managed,
with the same two parameters and the same result. One has the vararg calling
convention, with its variable argument list starting after the second parameter
(`varargAfter` is `some 2` in the library). The other has a fixed argument list
(`varargAfter` is `none`). The two differ in the convention alone; no optional
argument need be written. Under author 1 they are the same type, and so
compatible-with each other. Under author 2 they are not compatible-with each other.

**Options.** (1) Three things are compared: whether the convention is managed, the
number of generic parameters, and where the variable argument list starts. Which
unmanaged convention it is, is not compared. (2) Only whether the convention is
managed is compared. (3) The whole convention is compared, as rule 2 says, the
unmanaged conventions included. Under none of the three is the way a signature carries
`this` compared as part of the convention: rule 2 ignores "the distinction between
static and instance methods", and rule 1 deals with `this` (finding F-046).

**Recommendation.** Option 1. The augments document's own first sentence limits its
change to "The unmanaged calling convention"; a variable argument list is a property
of a managed convention too, and the number of generic parameters is a separate part
of a signature in §I.8.6.1.5. Against it: the second sentence, "the only important bit
is whether the calling convention is managed or unmanaged", read alone, is option 2.

**Working choice until ruled.** Option 1 (finding F-044): `ConventionKey` in the
library. Options 2 and 3 are recorded in the finding's text only.

**Decision (2026-12-20).** No ruling. The working choice stands. A request is to be
written once a method that separates the readings can be written with instructions that
have rules. Such a method can be written already: `ldloc` and `stloc` have rules, and a
store of a method pointer of one type to a local of another compares the two types.
Request OR-018 has two cases. Each method ends in `ret`, which has no rule yet; the
instructions that compare the two types have rules. The second case also depends on
whether a file can express a method pointer type with an unmanaged calling convention,
which the standard's assembly syntax and its signature encoding answer differently;
the request says so.

### Batch `definitions-2`: exception handling

In each of questions 8 to 10 the example meets the numbered rule of Partition I, and
the question is whether a sentence in the description of an instruction in
Partition III adds a restriction that rejects it.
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
finally or fault block. The Correctness paragraph of each says: "Correct CIL
guarantees the control transfer restrictions specified above."

**Author 1.** Allowed when the target is within the same block. **Author 2.** Not
allowed anywhere in such a block. **The third draft** (finding F-020): allowed.

**An input that separates them.** A protected block over address 0 with a finally
handler over addresses 1 to 3, and a `leave` at 1 whose target is 2. Author 1 accepts
(checked by an example in its draft); author 2 rejects (by hand; its draft checks the
same for a filter).

**Options.** (1) Allowed in all three kinds of block when the target stays within the
same block, as source rule 1 has it, and the other rules for `leave` are met.
(2) Invalid in all three. (3) Allowed in a finally or fault handler, invalid in a
filter. The library defines options 1 and 2; option 3 is recorded here only.

**Against option 2.** §I.12.4.2.7 allows an exception entry to be nested within a
finally or fault handler; only a filter may not enclose one. A protected block cannot
be exited by falling through, by a branch or by `ret`. So a protected block nested
within a finally handler can be exited, without throwing, only by a `leave`. The
source of that `leave` is within the finally handler, so by source rule 1 its target
is within it too. Under option 2 no such `leave` is valid, and no `leave` is left for source
rule 1 to allow. This is evidence, not proof: the standard does not say that a
protected block nested within a finally handler must be able to complete without an
exception. Also, the Partition III sentences open with "In particular," after a
sentence about control being transferred out of the block, which allows them to be
read as being about leaving the block.

**For option 2.** The sentences say "within", and the Correctness paragraphs make them
conditions of correct CIL.

**For option 3.** A filter can enclose no protected block (§III.3.34: "It is not valid
to embed a try block within a filter block"). So the argument from nesting supports a
`leave` within a finally or fault handler and does not reach filters.

Finding F-010 records a separate conflict about `leave` and filters: §III.3.46 says
that `leave` "can be used to exit a try, filter, or catch block". It is about
leaving a filter, and supports none of the three options here.

**Recommendation.** Option 1. The advisor found the argument from nesting; neither
author made it. This is finding F-020, on which the maintainer has so far made no
ruling. Observation request OR-001 is about it, and now has the nested case.

**Working choice until ruled.** Option 1, as F-020 stands: `LeaveAllowed` in the
library, with option 2 as `LeaveAllowedWithIII`. The input above and the nested case
are checked under both (`q8_partitionI`, `q8_withIII`, `q8_nested_partitionI`,
`q8_nested_withIII`).

**Decision (2026-12-20).** No ruling. The working choice stands until the cases of request OR-001 have been observed.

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

**Options.** (1) Allowed, as the note says. (2) Invalid, as §III.4.24 says. (3)
Invalid also in a protected block nested within the catch handler: the innermost block
of any kind around the `rethrow` must be the catch handler. Author 2 recorded option 3
as another reading; the library records it in the finding's text only.

**Recommendation.** Option 2. The rule of Partition I says only "Shall be enclosed in
a catch handler", which option 2 keeps. The example of a `rethrow` in a nested finally
handler is in a note, which is informative; option 2 follows the normative sentence of
§III.4.24. Options 1 and 2 both allow a `rethrow` in a protected block nested within
the catch handler; option 3 does not. The note and §III.4.24 give different answers,
so the question is still the maintainer's.

**Working choice until ruled.** Option 2 (finding F-060): `RethrowAllowed` in the
library, with option 1 as `RethrowAllowedPartitionI`; the input above is checked under
both (`q9_working`, `q9_partitionI`). Observation request OR-013 is about this
question.

**Decision (2026-12-20).** No ruling. The working choice stands until the cases of
request OR-013 have been observed. The maintainer noted that the normative sentence
favours option 2, and holds the ruling because the request is ready and nothing waits
on it.

#### Question 10. May a `rethrow` stand in a filter that lies within a catch handler?

**The text.** The passages of question 9, and §III.3.34: "Control cannot be
transferred out of a filter block except through the use of a throw instruction or
executing the final endfilter instruction", and later, "If an exception is thrown
inside the filter block, it is intercepted and a value of exception_continue_search is
returned." §II.19: "No two handlers (fault, filter, catch, or finally) can have the
same starting address".

**Author 1** allows it, and records no finding: the catch handler encloses the
filter. **Author 2** does not allow it, and records a finding.

**An input that separates them.** A catch handler over addresses 1 to 5; in it a
protected block at 1 with a filter over 2 and 3 and its handler over 4 and 5; a
`rethrow` at 2. Author 1 accepts it and author 2 rejects it (both by hand).

**Two things are unclear.** The first is whether a filter is one of the "exception
handlers embedded within that catch handler" of §III.4.24. §II.19 counts a filter
among the handlers, and §I.12.4.2.7 keeps a filter apart from a handler region. The
second is whether `rethrow` is among the ways out of a filter that §III.3.34 allows.
It is not the `throw` instruction, but it throws an exception inside the filter.

**Options.** (1) Allowed. (2) Invalid.

**Recommendation.** Option 2, under the convention proposed below: the text gives no
decisive answer.

**Working choice until ruled.** Option 2 (finding F-061), marked in the finding as
resting on a convention that is not yet approved. The input above is checked under
both (`q10_working`, `q10_noEmbedded`). Observation request OR-014 is about this
question.

**Decision (2026-12-20).** No ruling. The working choice stands until the case of
request OR-014 has been observed. It now rests on convention C-3, which the maintainer
adopted; the advisor had read the passages independently and agrees that the text
gives no ground.

### A convention proposed: where the text gives no ground

The project's two working conventions, C-1 and C-2, each cover a class of findings
([`docs/conventions.md`](docs/conventions.md)). That page lists four classes of finding
with no convention. Two matter here. In one, two places conflict or one place can be read in two ways.
In the other, the standard leaves a term undefined. Questions 2 and 10 are of those
classes, and in neither does the lead find ground in the text for preferring a
reading. In question 10 one reading accepts more than the other. In question 2 that
is so only if question 1 is not ruled for its working choice.

**The question.** When a finding of those classes has readings between which the text
gives no ground to choose, which is the working choice?

**Options.** (1) *Convention C-3:* where one reading accepts everything the other
accepts and more, the working choice is the one that accepts less. The convention does
not apply where each reading accepts something the other rejects, as in question 1, or
where both readings reject the same code and differ only in how they class the
rejection. (2) No convention:
the lead names a working choice for each such finding and says that it is arbitrary.
(3) The reading that accepts more.

**What each changes.** Where it applies, option 1 rejects the disputed code until the
maintainer rules, and option 3 accepts it. Under option 2 each case is
argued alone.

**The text each rests on.** Option 1 rests on the passages C-2 rests on. §III.1.8:
"Correct CIL is CIL that executes on all conforming implementations of the CLI"; code
that only one of two readings accepts cannot be said to execute on all of them. §I.8.8: "Verification is
necessarily conservative". Neither passage speaks of a choice between readings, so
this is an extension of them, not an application. Options 2 and 3 rest on no text.

**Recommendation.** Adopt option 1 as convention C-3. Like the other two it would be
a working convention: each finding that applies it stays open until the maintainer
rules on that finding.

**Decision (2026-12-20).** Option 1: C-3 is adopted as a working convention. The
maintainer added two conditions. It applies only where the advisor has read the
passages independently and agrees that the text gives no ground. Each application
names C-3 and stays open for a ruling of its own. [`docs/conventions.md`](docs/conventions.md)
now states it with the other two. Its one application so far is F-061 (question 10).

## Part 2. Differences of scope, with the resolution proposed

The maintainer accepted the resolutions of Parts 2 and 3 as proposed, with two
additions. Both are made: one in the row on the executable form of the relations
below, the other under "Types in `definitions-1`" in Part 3.

The maintainer may overrule any of these. None changes an answer on an input that both
drafts cover. The difference over calling conventions was first listed here. It does
change an answer, and is now question 11.

| Batch | What one draft has and the other lacks | Proposed |
|---|---|---|
| 1 | Author 1 also refutes the converse law: two types can have a least upper bound and still not merge (two interfaces that both require a third) | Recorded as a second failed law (finding F-035), refuted under both readings of question 1 (`merge_not_complete`). |
| 1 | Author 2 states what happens when there is no stored state: the new state is stored | Take it; §III.1.8.1.3 says so. |
| 1 | Author 2 gives an executable form of the relations: a checker that takes a certificate, with a proof that a pair is in a relation exactly when some certificate for it passes the checker. Author 1 gives none. Neither gives a procedure that decides the relations. | Take author 2's checker as the second form. The worked rules assume a procedure that decides the relations; neither draft supplies one, and it is a matter for step 4. *Added on the maintainer's decision:* the rules and the command-line driver both need that procedure. It is to be written in the first batch of step 4, `relations-decide`, before any batch of rules ([`docs/process.md`](docs/process.md), section 7). |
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
  has Lean derive a yes-or-no check from the first, so the two cannot differ and the
  proof of agreement is immediate. Author 1 wrote each second form separately. The reconciled
  text takes author 1's.
- **Types in `definitions-1`.** Author 1 computes the instantiation of a generic
  type from its declaration, as §I.8.7 words it; author 2 takes instantiated results
  as input. Author 2's arrays cannot have rank 0; author 1's can. The reconciled text
  starts from author 2's shape, because author 2's draft has the executable form of
  the relations; rank 0 cannot be written. The base class and the interfaces of a
  generic type are then supplied with the generic arguments already substituted, and
  the library does not check the substitution. *Added on the maintainer's decision:*
  this is now listed with the conditions on the input
  ([`docs/shared-conditions.md`](docs/shared-conditions.md), section 2.3).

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

Under the working choices, the library proves the laws of reflexivity and
transitivity in the first six rows; for compatible-with on location types the proof
of reflexivity covers every type. It refutes the law that a successful merge gives a
least upper bound (finding F-034), and proves that law under author 1's reading of
question 1. It refutes, under both readings, the law that every pair with a least
upper bound merges (finding F-035). Verifier-assignable-to is not antisymmetric: `int32`
and `native int` are each verifier-assignable-to the other (`int32_native_both`). So
a least upper bound, where there is one, need not be the only one.

For three of the relations (compatible-with on signature types, assignable-to and
verifier-assignable-to) the standard's own rules 1 and 2 state reflexivity and
transitivity, and the proofs do little more than apply those rules. Compatible-with
on location types has no such rules; its two laws are proved from its definition.

The maintainer asked for no law of the exception-handling definitions
(`definitions-2`). Author 1 states, and does not prove, that three
of its readings give the same answers on every well-formed exception table. The lead's
finding F-005 argues the same of "disjoint", also without proof.

## Part 5. Questions the authors answered alike

These are readings the two drafts share. The lists below give the questions both
authors raised, each with the finding that records it. The library also records
questions that one author raised and the other's draft answered the same way without a
finding of its own: F-047 to F-050 in batch 1, and F-063, F-066, F-067, F-071, F-075,
F-076 and F-078 in batch 2. Each of those findings says which author raised it. For
F-075, on "innermost enclosing", author 2 took the same reading under its finding on
shared ends (F-066). F-046 is different: author 2 raised it, and author 1's draft
cannot express the case (a signature whose `this` is an explicit variable), so it
gives no answer.

**Batch 1: types, relations and the merge**

- which types are reference types, and where the null type may go (F-036);
- "itself" in rule 2 of the reduced type, for an enumeration over `bool` or `char`
  (F-037);
- that each relation is the least relation closed under its rules (F-038);
- "pointer-element-assignable-to", which the standard uses and does not define, read
  as pointer-element-compatible-with (F-039);
- the "V" in rule 8 of verifier-assignable-to, read as U (F-040);
- that a boxed generic parameter with no constraint is not verifier-assignable-to
  `System.Object` (F-041; neither author cited the default of §II.9.11, and the
  finding now does);
- that "S := T" in the merge is verifier-assignable-to, although the text cites
  §III.1.8.1.2.2 (the lead's F-008, read the same way by all three);
- the type `F` on the stack (F-042);
- equal numbers of parameters in the rule for method signatures (F-043);
- "immediate base class" in rule 6 of verifier-assignable-to (F-045). Here the two
  authors' definitions differ, and give the same answers for every declaration that
  §I.8.9.10 allows.

**Batch 2: exception handling**

- one handler for each entry, with several entries allowed to share a protected block
  (F-062);
- a region may end where the code ends (F-064);
- empty protected blocks and handlers are not allowed (F-065);
- a failure of a condition on the table is invalid, not unverifiable (F-068);
- the rule on the order of entries binds a protected block nested in another (F-069);
- handler starts must differ and filter starts are not compared, although §II.19 says
  "No two handlers (fault, filter, catch, or finally) can have the same starting
  address", which names a filter among the handlers (F-070);
- no stack condition on a branch to the start of a protected block (F-072);
- a branch may enter a protected block at its first instruction, as Partition I
  allows, although the descriptions of the branch instructions in Partition III say
  that control transfers into such blocks "cannot be performed by this" instruction
  (F-073);
- a filtered handler is not a catch handler for `rethrow` (F-074);
- every handler on a shared protected block is associated with it (F-077);
- a handler may end by `throw` (F-079);
- "disjoint" means disjoint from the block that holds the source (the lead's F-005 has
  the same working choice).

One reading that an earlier version of this page listed here was raised by author 2
alone: a region includes its start and excludes its end, and a region within another
may share its start or its end (F-066). Author 1's text reads it the same way.

Both authors also copied the rules for method signatures in §I.8.7.1 as printed: "P
is assignable-to Q" for each parameter and "Q is assignable-to P" for the return type.
The direction is the standard's own, and the reconciled text keeps it.

After deciding the questions, the maintainer asked three more, about rules of the
standard and of the augments document as they are printed, each to be checked against
the sources before anything was recorded. All three are borne out by the text, and
each is now a finding. The library defines two of the three relations: the one for
method signatures, and, since the rule of `newobj` was written, the one for delegates.
Both stay as printed until the maintainer rules.

- **F-051.** §II.14.5 makes T the method and U the pointer type in the rules of
  method-signature compatible-with. As printed, rules 3 and 4 then relate a method to a
  pointer type that takes an argument, and gives a result, that the method's own
  signature does not allow: a method that takes a string and returns an object is
  method-signature compatible-with a pointer type that takes an object and returns a
  string. A `calli` checked against the pointer type alone, as its Verifiability
  paragraph checks it, would pass the method an object. Its Correctness paragraph asks
  separately that the signatures be identical, and the finding records that conflict
  too. The finding also records that the rules use assignable-to, which relates types
  of different widths. That matters wherever no conversion to the method's own types
  is made: the standard describes conversions at a call, and does not say on which side
  of the call they happen (§I.12.1.2).
- **F-052.** Rules 3 and 4 of delegate-assignable-to (§II.14.6.1) have the same
  directions, with the target method as T and the delegate as D, and the same
  consequence. When this was written the library did not define that relation. It
  does now, as printed, for the rule of `newobj` (`DelegateAssignable` in
  `Codicil/Families/Newobj.lean`), whose clause `signature` cites the finding.
- **F-053.** The augments document's rule 3 for covariant returns, as printed, rejects
  the document's own example (an override that returns `string` where the overridden
  method returns `object`) and accepts the reverse. The library does not define that
  relation.

## Part 6. Readings that at least one draft took without recording a finding

- Batch 2, both authors: `rethrow` outside a catch handler and `jmp` out of a
  protected block are marked invalid. The texts say that the exception thrown is
  "undefined" (§III.4.24) and that "results are undefined" (§III.3.37). The reconciled
  text records a finding.
- Batch 2, author 1: §III.3.46 says that `leave` "can be used to exit a try, filter,
  or catch block". Author 1 forbids leaving a filter and does not mention the phrase.
  Author 2 and the lead (F-010) record the conflict; all three forbid a `leave` that
  exits a filter.
- Batch 2, both authors: neither recorded a finding on the Verifiability paragraph of
  `leave`, which says only "See §III.1.8 for details" (the lead's F-004). Both make a
  failed rule invalid.
- Batch 1, author 1: question 4. Batch 1, author 2: the second half of question 5.
  Batch 1, both authors: question 7.

## Part 7. Slips in the drafts

These are not readings. The reconciled text corrects them.

- Batch 1, author 1 cites §III.1.8.1 for two paragraphs that are in §III.1.8.1.1.
- Batch 2, author 2 cites sentence 2 of §II.19, paragraph 1, for what sentence 3 says.
- Batch 1, author 2's finding on the merge says that the notation "U := T" is specified for the
  rest of Partition III; the text says it is "sometimes used".
