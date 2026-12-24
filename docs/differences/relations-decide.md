# Differences between the drafts of the batch `relations-decide`

> **TL;DR:** Two authors independently wrote a procedure that answers whether one type
> is compatible-with, assignable-to or verifier-assignable-to another. The drafts do
> not disagree about the standard, and neither author recorded a finding. Both
> procedures are proved sound, for every program, against the relations as the shared
> definitions state them. They search differently, and each answers cases on which
> the other gives up. The library keeps both and adds one combined answer, which can
> still be "undecided". Neither procedure is complete for every program. Neither author
> found a condition that the standard puts on a program's declarations and that would
> make one complete. There is no question for the maintainer. The combined answer now also asks
> tests that the lead added later, which show more pairs of types not to be related. They
> have a section of their own below, and are not the work of the two authors.

This page records how the lead compared and reconciled the two drafts of the batch
`relations-decide` (step 4 of the project), by the procedure in
[`docs/process.md`](../process.md), section 3.

## What the batch asked

The rules of transitivity of compatible-with (§I.8.7.1, rule 2), assignable-to (§I.8.7.3,
rule 2) and verifier-assignable-to (§III.1.8.1.2.3, rule 2) each say "There exists some
V". Here V is an intermediate type between the two that are related, and nothing in the
text bounds V. The shared definitions state the relations as a set of derivations
(`Holds`, in `Codicil/Types/Relations.lean`). A *judgment* says that a relation holds
between two given types. The definitions come with a checker of certificates: given a
derivation written out in full, it computes the judgment the derivation proves. It does
not search for a derivation. A rule that tests a relation takes the answer as an input,
and the command-line driver needs the answer too. So a procedure that answers is needed.
The brief asked for one, with a proof of how far it agrees with `Holds`. If the
relations cannot be decided for every program, it asked for the condition on a program
under which the procedure is complete.

**How the drafts were written.** Each author worked in a sandbox and did not see the
other's draft. Neither run reached the network. Author 1 departed from the working rules
that its prompt then gave. It wrote and edited files of its draft with shell commands and
scripts, about forty times. It left a folder of test files beside its draft. Some of the files
used a construct the library does not allow, and the check of its working copy failed on
that folder. Its notes reported some of this and not all of it. The maintainer
decided that the draft stands, without the test files.
[`docs/process.md`](../process.md#how-an-author-is-confined) gives the account in full.

## The two procedures

| | A search of a computed universe (drafted by author 1) | A search from the goal (drafted by author 2) |
|---|---|---|
| Module | `Codicil/Types/Decide/Universe/` | `Codicil/Types/Decide/Local/` |
| How it searches | It first computes a finite list of types from the judgment. It starts with the types of the judgment and adds their parts, base classes, interfaces, boxed forms and the like, until nothing new is added. Then it looks for a derivation whose intermediate types are all in the list. The caller gives a limit on the computation, called the fuel. | It works back from the judgment. As intermediate types it tries the base class and interfaces of the type it has reached. For a boxed type it tries those of the boxed value, or the constraints of a generic parameter. It goes to a depth it computes from the judgment. |
| Answers | `holds`; `noDerivation` (none within the list); `outOfFuel`; `noUniverse` (the list did not close within the fuel) | `test`: true or false. False can mean that the relation does not hold, or only that the search ended without finding a derivation. `answer`: yes, no, or no answer. |
| Sound | `judge_sound`: `holds` is right, for every program, reading and fuel | `sound` and `answer_sound`: a yes is right, for every program and reading. `answer_false`: so is a no from `answer`. |
| A "no" a caller can trust | `noDerivation` says only that there is no derivation within the list. It means "does not hold" only where the list is known to suffice. | `answer = some false`. It is given where a finite set of types shows that no derivation exists, and for judgments on pointer elements. |
| Proved complete when | with enough fuel, when the list closes (`UniverseCloses`) and holds the intermediate types of some derivation, if there is one (`Suffices`) | its own answers compose as the three rules of transitivity ask, for every three types (`Adequate`): where it answers yes to what such a rule requires, it answers yes to what the rule concludes. This is also proved necessary. |
| Can the condition be checked by computation? | For `UniverseCloses`, yes, at a given fuel. For `Suffices`, on a fragment: the first type is "flat" (not an array or a method signature type, and without generic arguments), and every flat type in the list has only non-generic classes and interfaces as its base class and interfaces. The fragment covers compatible-with, compatible-with on location types and assignable-to. It does not cover verifier-assignable-to. | For one judgment at a time (`conclusive`). The finite check behind a "no" covers pairs of named types, under the working reading (the one the library follows while its findings are open). |

## The differences

Every difference is one of scope (one procedure answers an input the other gives up
on) or of form. None is a difference of reading. The two procedures cannot give opposite
definite answers, since both are proved sound.

1. **Telling "no" from "gave up".** Author 1's `noDerivation` is not a negative unless
   the list suffices. It can be the answer for a judgment that holds: `Exotic` and
   `Invalid`, by author 1, and `Miss`, by author 2, are programs with such a judgment.
   Author 2's `test` returns false for all three. Author 2's `answer` gives no answer
   there, and so keeps "no" and "gave up" apart.
2. **A long chain of base classes.** Author 2's depth depends on the judgment only. For
   compatible-with between two named classes that are not generic it is 18. In a program of 19
   classes, each extending the next, with the last extending `System.Object`
   (`Decide.Examples.ladder`), its `test` misses that the first is compatible-with
   `System.Object`. The second class is one step nearer, and for it `test` finds the
   derivation. Author 1's
   procedure answers `holds` for the first class (`Decide.Examples.ladder_judge`).
3. **`IList<T>` as an intermediate type.** Author 2's search does not try it. A vector
   `int32[]` is compatible-with `IEnumerable<int32>` in a program that declares
   `IList<T>` to implement `IEnumerable<T>`. Author 1's procedure finds it. Author 2's
   does not, unless it is given `IList<int32>` to try.
4. **An intermediate type of assignable-to.** For rule 2 of that relation, author 2's
   search tries an intermediate type only if the caller gives one. The example that shows
   it is a program in which every class extends `int32`. The Lean type `Program` allows
   that. A valid program does not declare it: `int32` is a value type, and "All value
   types shall be sealed" (§II.10.1.4).
5. **An endless hierarchy.** Author 1 computes its list before it searches. Where the
   list never closes it answers `noUniverse`, even for a judgment that one rule
   decides. Author 2 searches from the goal and answers.
6. **The condition for completeness** has a different shape in each (the table above).
   Author 1's is about one judgment. Author 2's is about a whole program under one
   reading. `UniverseCloses` can be confirmed by evaluation where it holds. Neither
   `Suffices` nor `Adequate` has a check that covers every case. Neither author
   attributes its condition to the standard.
7. **The counterexamples to completeness** are of two kinds in both drafts. In the first
   (`Exotic`, `Invalid`, `Miss`), the derivation goes through a generic instantiation that
   is reached only by a step of variance. Neither the judgment nor the candidate
   intermediate types mention that instantiation. In the second, the hierarchy has no end (`Endless`,
   `Chain`). Each author's counterexamples were given to the other's procedure.

**How these claims are checked.** The examples are in `Codicil/Types/Decide.lean`. Lean's
kernel checks them by evaluation, except for the claims below, which are proved as
theorems. The numbers are those of the list above.

- In claim 2, author 1's procedure answers `holds`. `ladder_judge` states it at fuel 21.
  The list of types is evaluated. That the search climbs the chain is proved by induction,
  because evaluating that search goes past Lean's default limit on the depth of recursion.
- In claim 2, the program does not meet author 2's condition, although its chain of
  base classes is finite and has no cycle (`ladder_not_adequate`).
- The judgments of claim 1 hold. For `Exotic` and `Invalid`, author 1's procedure does not
  answer `holds` at any fuel.
- In claim 5, `noUniverse` is the answer at every fuel
  (`Universe.Endless.judge_never_holds`).

## The resolution: both, and one combined answer

`Codicil/Types/Decide.lean` defines `decide`, with three answers. It joins the two
authors' procedures. Since the reconciliation, tests that are not theirs stand between the
two.

- It asks the search from the goal first (author 2). If that says yes, `decide` answers
  `holds`. If it says no, `decide` answers `doesNotHold`.
- **Added later, and by neither author:** if that gives no answer, and the judgment is one of
  verifier-assignable-to, it asks three tests. If one of them shows that the judgment does not
  hold, `decide` answers `doesNotHold`. The next section describes them.
- If there is still no answer, it asks the search of a universe (author 1), with the fuel
  given. If that answers `holds`, so does `decide`. If it answers `noDerivation`, and a check
  that can be computed (`flatChecked`) shows that the list suffices, `decide` answers
  `doesNotHold`. Everything else is `undecided`.

`decide_holds` and `decide_doesNotHold` prove the first two answers right for every
program, reading, fuel and judgment. `undecided` does not mean "no": the judgment may
hold, and may not. `decide` and `flatChecked` were written at reconciliation, to join the two drafts,
and their record says so. They add no reading of the standard: what they state follows
from the theorems of the two drafts and of the tests.

The answer as it was at the reconciliation, without the tests, is kept as `decideWithout`.
Two theorems say what the tests change. For every judgment that is not one of
verifier-assignable-to, `decide` is `decideWithout` (`decide_other`). For every judgment, the two
are equal, or `decideWithout` answers `undecided` and `decide` answers `doesNotHold`
(`decide_or`).

The rules for instructions do not call `decide`. A rule that tests a relation takes
the decision as an input.

**What `decide` does not settle.** Of the two authors' procedures, neither gives a "no" for
verifier-assignable-to between types that are not named: the check that the list suffices does
not cover that relation, and the other procedure's finite check covers named types only. So at
the reconciliation the pair `int32` and `int64` was `undecided` for that relation, however much
fuel was given. In a program that declares nothing of its own, and with fuel 10, `decideWithout`
answers so, where the search of the universe answers `noDerivation`. The tests settle that pair,
and `decide` answers `doesNotHold`, as it does for compatible-with, for compatible-with on
location types and for assignable-to.

Other pairs are still `undecided`, at any fuel. Two instances of an interface with a
covariant parameter are an example, where the argument of the first is not compatible with that of
the second and the program declares no other way from the first to the second. A rule that tests verifier-assignable-to takes a decision of it as an input, and a
decision is a proof or a refutation: it has no third answer. So whoever supplies the
decision from `decide` can meet `undecided` on such types, and must then find the decision
another way or leave the instruction unsettled.

## Added after the reconciliation: tests that show two types not to be related

The lead added six tests for verifier-assignable-to after the batch. **They are not the work of
the two authors**, and neither author saw them. They read no passage of the standard: each is a
theorem about the relations as the shared definitions state them. The two authors' procedures
are as they were. Only `decide`, which joins them, has changed.

The tests rest on one theorem (`Apart.region_all`): a set of types that no rule of the
relations leaves has everything that its members are related to. So a set that has the first
type, lacks the second and is left by no rule shows that the two are not related.

**Three tests need nothing of the program,** and `decide` asks them, between its two searches
([`Codicil/Types/Decide/Apart/Tests.lean`](../../Codicil/Types/Decide/Apart/Tests.lean)). Each is
asked only where it is proved right:

| Test | From | Under |
|---|---|---|
| `inert_not` | a type that only its representation relates to another, such as a numeric type | every reading |
| `list_not` | a type whose base classes, interfaces and constraints lead to a finite list of named and boxed types, none of them an interface or delegate type with a covariant or contravariant parameter | every reading |
| `pointer_not` | a managed pointer | the working reading only |

**Three more need conditions on the program** (`chain_not`, `null_not`, `array_iff`), and `decide`
does not ask them. A program is given by functions, so a procedure cannot see whether it meets
the conditions; one who knows its tables can show it. The conditions (`Apart.Rows`) are three:
every type that a class or delegate extends is a class, delegate or interface type; every type
that a type implements is an interface type; and no constraint of a generic parameter is an
array or the null type. For each condition the module proves an example: a program that breaks
it, and a judgment that holds there and that a test would refute. Whether the standard asks the
conditions of a program is not said.

Two procedures in [`Codicil/Types/Decide/Apart.lean`](../../Codicil/Types/Decide/Apart.lean) are
for verifier-assignable-to under the working choices:

- `verifierApart` asks the first three tests. It was written before `decide` asked them. It is now
  equal to `verifier`, which is `decide` for this relation (`verifierApart_eq`).
- `verifierMore` asks all six. Its answer `holds` is proved right for every program, and its
  answer `doesNotHold` for a program that meets the three conditions. It answers what `verifier`
  answers, or `doesNotHold` (`verifierMore_or`). On a program that meets the conditions, the two
  can differ only where `verifier` answers `undecided`. On another, `verifierMore` can answer
  `doesNotHold` for a judgment that holds, and that `verifier` finds.

Neither is complete.
[`Codicil/Types/Decide/Apart/Examples.lean`](../../Codicil/Types/Decide/Apart/Examples.lean)
has pairs that both leave `undecided`: two instances of an interface with a covariant
parameter, and an array with an interface.

The command-line driver asks one of these two for the merge where the paths of a method meet
([`docs/driver.md`](../driver.md), section 13).

## What the batch found about the standard

A finding is a recorded question that the text of the standard leaves open. Neither author
found a place where the text of §I.8.7.1 to §I.8.7.3 or §III.1.8.1.2.3
leaves a rule of `Holds` unsettled beyond the findings already recorded. The shared
definitions give a program by functions. For the relations stated over such a program,
each author found that its own procedure is not complete without a condition, and proved
counterexamples. Author 2 also proved a limit on
any procedure: no exact test can depend on finitely many of a program's declarations only
(`Local.Chain.no_finite_observation`). The program that shows it has a chain of base
classes without end. The theorem is about a test that reads a program through finitely
many of its declarations. It does not state a general model of computation.

The passages of the standard that come nearest to such a condition are these.

- §I.8.9.9: "The graph of the inherits-relation shall form a singly rooted tree with
  System.Object at the base; i.e., all object types eventually inherit from the type
  System.Object."
- §II.9.1: "When generic parameters are ignored, there shall be no cycles in the
  inheritance/interface hierarchy."
- §II.9.2: "Each type definition shall generate a finite instantiation closure."

They do not imply author 2's condition. The chain of 19 classes above is finite, has no
cycle and no generic type, and ends at `System.Object`; it does not meet that condition
(`ladder_not_adequate`).

For author 1's conditions the question is open. The shared definitions give a program's
base classes and interfaces as functions, not as declarations. So it could not be stated,
let alone proved, that these passages imply them. The question is listed with the conditions
on the input ([`docs/shared-conditions.md`](../shared-conditions.md), section 2.3).

## Slips in the drafts

- Author 1: an example labelled as rule 2 of assignable-to was derived through rule
  5. It is replaced by one that needs an intermediate type. Two cross-references and
  one label were wrong. A comment said that checking the fragment establishes
  every condition. It does not establish `GoalsClose`, which remains a hypothesis of the
  theorem that the search ends with a negative answer.
- Author 1's examples set a limit of Lean's kernel higher than its default. None needs
  that, and the setting is removed.
- Eight theorems of author 1's search carried an assumption they did not use. It is
  removed, which makes them more general. No other statement of either author changed.
