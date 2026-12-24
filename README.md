<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/readme/codicil-readme-banner-1280x640-dark.png">
    <img src="assets/readme/codicil-readme-banner-1280x640.png" alt="Codicil: a formal reading of CIL verification. Open source. ECMA-335 and Lean 4." width="1280">
  </picture>
</p>

<p align="center">
  <a href="https://github.com/pcshrosbree/codicil/actions/workflows/ci.yml"><img src="https://github.com/pcshrosbree/codicil/actions/workflows/ci.yml/badge.svg?branch=main" alt="CI status of the main branch"></a>
</p>

# codicil

A formal reading of CIL verification under ECMA-335, written and proved in Lean 4.
Every rule cites the standard clause by clause; where the standard is silent or
ambiguous, that is recorded as a finding. It is being built as a reference to test
verifiers against.

This is early work: nothing here is yet a reference for any instruction. See
[Status](#status-work-in-progress).

## Why this exists

More and more code is written by AI agents, and more of it than anyone can read. Tests
show that code does what its author thought to test. Review shows that it looked right
to a reader. Neither states what the code is supposed to do in a form a machine can
check.

A formal specification does. It states the requirement precisely enough that a program
can be checked against it, whoever or whatever wrote the program.

CIL verification is a good place to start. It is the standard's test of whether a
piece of intermediate code is type-safe and memory-safe. A tool that generates or
rewrites CIL needs it to check its own output. And it is stated only in prose, tables
and a sketch of an algorithm, which implementations read differently. Codicil writes
that statement down so that it can be checked.

Codicil is itself written by AI agents, under a human maintainer who makes every
ruling. That is why it is built the way it is. Every proof is checked by Lean's kernel.
Every clause cites the text it rests on, or the recorded finding where the text runs
out. Each batch of the specification will be written twice, independently, with every
disagreement between the two recorded. The worked rules that show the format are the
exception: each had one author, and says so. You are not asked to trust the authors.
You are asked to read a rule beside the passage it cites and say where it is wrong.

## What it is

ECMA-335 uses prose, tables and a sketch of an algorithm to say which CIL programs are
*verifiable*. Codicil sets out to write one reading of that text down formally, in
the parts below. The [status table](#status-work-in-progress) says which of them exist
so far.

- **Rules**, one for each instruction or family of instructions: its conditions, each
  called a clause, and its result.
- **An executable checker** that computes what the rules say, and reports every
  clause that fails.
- **Proofs** that the rules and the checker agree exactly.
- **A source for every clause**, held as data beside the rule: the partition, section
  and paragraph of the standard, or a heading of the augments document (the .NET
  runtime project's addendum to ECMA-335; see [`SOURCES.md`](SOURCES.md)).
- **Findings**, wherever the standard is silent, ambiguous or in conflict with itself.

A rejected instruction is either **invalid** (not correct CIL) or **unverifiable**
(correct CIL outside the verifiable subset). The two verdicts are never merged.

The reading is made only from the sources that [`SOURCES.md`](SOURCES.md) admits as
authority: the standard, the augments document and the maintainer's rulings (recorded
decisions on open questions). The source code of CIL verifiers and CLR implementations
is deliberately not consulted, so that the specification can later be compared with
them. See the [charter](CHARTER.md).

## Status: work in progress

This is early work. **Nothing here is yet a reference for any instruction.** What
exists is the charter, a format for rules first shown on a few worked rules, a checker for
rules in that format, with a proof that it computes what a rule means, and the shared
definitions. Reconciling them raised eleven questions; the maintainer has ruled on two,
and nine stay open under working choices. Of the rules for the first slice of
instructions, all six batches are written and reconciled: two procedures that answer
the type relations, and the rules for twelve families of loads and stores, for nine
families of numeric instructions, for thirteen families of instructions on objects,
fields, arrays and addresses, for twenty families of branches and other transfers of
control, and for the two families of calls, with one rule on the list of prefixes. The loads and stores raised two more questions. The
maintainer has ruled on neither: the working choices stand until the cases of two
observation requests have been observed. The numeric instructions raised two others, the
instructions on objects and addresses four, the branches one, and the calls three. The maintainer
decided on those ten on 2026-12-22. One is ruled. The other nine stay open under working choices
until their cases have been observed.

| Part | State |
|---|---|
| Milestone reached | **None yet.** Three are planned: [`docs/process.md`](docs/process.md), section 7 |
| Charter and list of sources | Written: [`CHARTER.md`](CHARTER.md), [`SOURCES.md`](SOURCES.md) |
| Rule format | Design **approved**, with changes required before the rules of the first slice (the first group of instructions to be covered) are written. The changes have been made, one of them only in part, and the maintainer **approved** them on 2026-12-20. The decisions are in [`docs/rule-format.md`](docs/rule-format.md), section 14. The three conditions that the maintainer set for writing those rules are met, and all six batches are written: [`docs/process.md`](docs/process.md), section 7 |
| What any rule means (when it accepts, which of its conditions fail, its verdict) and the checker that computes it, each defined once for all rules | **Proved** once, for all rules: the checker agrees exactly with the rules |
| Rule for `ldloc`, in a batch of its own | **Written and reconciled** from the drafts of two authors who did not see each other's. It replaces the last of the worked rules that first showed the format, each of which had one author. One question of reading stays open under its working choice, by the maintainer's decision of 2026-12-24, until the case of an observation request has been observed ([`docs/differences/ldloc.md`](docs/differences/ldloc.md)). |
| Conventions: a working rule for a whole class of findings | Three **adopted as working conventions**, in force; they are not rulings: [`docs/conventions.md`](docs/conventions.md) |
| Rulings: the maintainer's recorded decisions on open questions | **Three**, each following the text of the standard: [`RULINGS.md`](RULINGS.md) |
| Comparison with implementations | **Not yet made.** Once the rules concerned are committed, they will be compared with implementations in a separate step, by observing what the implementations do; see the [charter](CHARTER.md), section 3. The requests for observations are in [`observations/`](observations/README.md); forty-two have been written, and none has been observed. |
| Examples that run the checker on the rules | **Tested** only. Passing examples show that the checker is consistent with what their author expected. They are not evidence that a rule reads the standard correctly. |
| Command-line driver, which gives the checker one instruction, or the solver a whole method, from outside, as a JSON file | **Tested**, not proved: its answers are computed by interpreted code, which Lean's kernel does not check. Its passing tests show that the driver is consistent with what their author expected, and nothing more. It takes a single instruction or a whole method. A method is followed in one order of the visits, so that the answer is `certified`, `rejected`, `undecided` or `not finished`, and never `accepted`; a method with an instruction whose name the driver does not know is `outside the slice`. Where paths meet as the method is followed, a comparison of types that the library's procedure does not settle stops the following, and the answer is `undecided`. Some comparisons are not settled; two instances of an interface with a covariant parameter, neither assignable to the other, are an example. See [Checking a case of your own](#checking-a-case-of-your-own). |
| Shared definitions: verification types, the three type relations, the merge of stack states, the exception-handling rules | **Written; two of eleven questions ruled on.** Two authors drafted them without seeing each other's draft, and the drafts were reconciled: `Codicil/Types/` and `Codicil/Exceptions/`, listed with their sources in [`docs/generated/definitions.md`](docs/generated/definitions.md). Reconciling them raised eleven questions of reading, set out in [`DIFFERENCES.md`](DIFFERENCES.md) with the maintainer's decision on each. Two are ruled. For the other nine the library uses a working choice and states the other readings beside it. Four of those are to be ruled on, once their cases have been observed, before the first milestone. A fifth, on unmanaged pointers (F-011), also stays open for observation. The rules for the loads and stores, for the numeric instructions, for the instructions on objects and addresses and for the calls use the definitions on types. The rules for the branches and the other transfers of control use those on exception handling, and most of them use those on types as well. The rules for the calls also use those on exception handling, for a call after `tail.`. |
| Laws of the type relations (reflexivity, transitivity) and of the merge (that it is a least upper bound) | Reflexivity and transitivity: **proved** for each of the three relations. That a merge gives a least upper bound: **refuted** under the working choice for "the closest common supertype", by a proved counterexample, and **proved** under the other reading; see [`DIFFERENCES.md`](DIFFERENCES.md), question 1. |
| Laws of the merge as a method is followed: what a stack state that arrives at an instruction does to the one stored there, and what the order of arrival can decide | One stack state is *below* another when the two have the same depth and each slot of the first is verifier-assignable-to the same slot of the second. That the merge gives back the stored state exactly when the arriving one is below it: **proved**. That both states are below the merged one: **proved** for a program in which no class or delegate is declared to extend a managed pointer, and **refuted** without that condition, by a proved counterexample whose declarations no valid file can contain. That the order in which states arrive decides nothing: **refuted**, by proved counterexamples in an ordinary program (classes that extend `System.Object`, and one interface). With three arrivals the order can decide whether the merge succeeds, and, where both orders succeed, which state is stored. A case in which it cannot is **proved**: where every slot of the three states holds a class type whose base classes are class types up to `System.Object`, in a program in which everything a type is declared to implement is an interface type, if the merges succeed in one order they succeed with the last two arrivals exchanged, and each of the two resulting states is below the other. That condition on what is declared to be implemented is needed as well (**proved**). The other orders of three arrivals are not treated. The laws are proved from the reconciled definitions and add no reading of the standard: [`Codicil/Method/Stored.lean`](Codicil/Method/Stored.lean), [`Codicil/Method/Orders.lean`](Codicil/Method/Orders.lean). |
| Rules for the first slice of instructions | **All six batches written and reconciled**, as the next row says. |
| Those six batches: twelve families of loads and stores (`ldarg`, `ldarga`, `starg`, `ldloca`, `stloc`, `ldc.i4`, `ldc.i8`, `ldnull`, `ldstr`, `dup`, `pop`, `nop`), nine families of numeric instructions (`add`, `sub`, `mul`, `and`, `or`, `xor`, `shl`, `ceq`, `conv`), thirteen families of instructions on objects, fields, arrays and addresses (`box`, `initobj`, `isinst`, `ldflda`, `ldsfld`, `stfld`, `ldobj`, `ldind`, `stind`, `newarr`, `newobj`, `stelem`, `ldtoken`), twenty families of branches and other transfers of control (`br`, `brfalse`, `brtrue`, `beq`, `bge`, `bge.un`, `bgt`, `bgt.un`, `ble`, `ble.un`, `blt`, `blt.un`, `bne.un`, `switch`, `ret`, `leave`, `throw`, `rethrow`, `endfilter`, `endfinally`), the calls (`call`, `callvirt`) with one rule on the list of prefixes (`constrained.`, `no.`, `readonly.`, `tail.`, `unaligned.`, `volatile.`), and two procedures that answer the type relations, with one combined answer | **Written and reconciled**, each from the drafts of two authors who did not see each other's. The rules for loads and stores: two questions of reading stay open under working choices, by the maintainer's decision, until their cases have been observed ([`docs/differences/loads-stores.md`](docs/differences/loads-stores.md)). The rules for the numeric instructions: of two questions of reading, one is ruled, and one stays open in the same way ([`docs/differences/numeric.md`](docs/differences/numeric.md)). The rules for the instructions on objects and addresses: four questions of reading stay open in the same way ([`docs/differences/objects.md`](docs/differences/objects.md)). The rules for the branches and the other transfers of control: one question of reading stays open in the same way ([`docs/differences/branches.md`](docs/differences/branches.md)). The rules for the calls and the prefixes: three questions of reading stay open in the same way ([`docs/differences/calls-prefixes.md`](docs/differences/calls-prefixes.md)). The procedures and the combined answer: **proved** sound, not complete for every program ([`docs/differences/relations-decide.md`](docs/differences/relations-decide.md)). Six tests that show that one type is not verifier-assignable-to another were added after the reconciliation, by the lead and not by the two authors: **proved** sound, three of them for every program and three for a program whose tables meet stated conditions. The combined answer now asks the first three between the two procedures; that this changes an answer only from undecided to "does not hold", and changes nothing for any other relation, is proved. A further procedure asks all six ([`Codicil/Types/Decide/Apart.lean`](Codicil/Types/Decide/Apart.lean)). Neither is complete. |
| What the standard asks of a whole method about the flow of control and the evaluation stack, beyond what it asks of each instruction | **Written and reconciled** from the drafts of two authors who did not see each other's: four trees of clauses, checked once for the method, at every instruction, at an instruction that control reaches, and where control arrives ([`Codicil/Method/Flow.lean`](Codicil/Method/Flow.lean), [its page](docs/generated/judgments/method-flow.md)). They state the conditions on the instruction block and the exception table, which arrivals each instruction causes, those at filters and handlers included, and what is asked and kept where paths meet. On five questions of reading the maintainer decided on 2026-12-23 to make no ruling until their cases have been observed; the library follows a working choice on each ([`docs/differences/method-flow.md`](docs/differences/method-flow.md)). On one reading the two authors agree, and it has a consequence worth knowing: no method with a tiny header is verifiable. How the trees are put together to follow a method is the row after the next. |
| What the standard has a verifier keep along the paths of a method beyond the stack: whether `this` is still uninitialized in a constructor, and which values are the result of `ldarg.0` | **Written and reconciled** from the drafts of two authors who did not see each other's: four trees of clauses, which say what is kept at the entry of a method, after an instruction, where paths meet, and on entry to a filter or a handler ([`Codicil/Method/Marks.lean`](Codicil/Method/Marks.lean), [its page](docs/generated/judgments/method-marks.md)). The judgment states no condition of its own. The rules of the instructions already test what may be done with an uninitialized `this` and when a constructor may return, and they take the facts that they need as given; the judgment says what those facts are. **Proved**: the combining of what is kept never fails where paths meet; what is kept settles, in the sense that the next row needs; and as paths meet each fact moves one way only: a value that was an uninitialized `this`, or a constructor that had still to be called, stays so, and a value that was not the result of `ldarg.0` does not become one. On three questions of reading the maintainer decided on 2026-12-23: no ruling on two until their cases have been observed, and on the third that the library follows no origin of a managed pointer for now; the library follows a working choice on each. A note sets out three points where both authors read otherwise than a rule that is already published ([`docs/differences/method-marks.md`](docs/differences/method-marks.md)). Where a whole method is followed, the rules are given these facts, as the next row says; the examples of this judgment by itself follow whole methods with a rule made up for them. |
| For whole methods: the certificate checker, which checks a supplied map from blocks to stack states, and the solver, which computes such a map | **Written; proved in part.** Four parts of the work are done, and what is proved and what is not is said with each. First, a general scheme is written and **proved** ([`Codicil/Method/Follow.lean`](Codicil/Method/Follow.lean)). It reads nothing of the standard. It takes three things as given: what a method begins with, what each instruction passes on to the instructions that can follow it, and how what arrives at an instruction is combined with what is kept there. Over those it defines a *stable* map, which keeps something for each instruction that is reached, such that nothing that arrives changes what is kept; a checker of such maps, which agrees exactly with the definition; and a solver. What the solver keeps is proved stable under a stated condition on the combining, and without any condition when the solver ends with the checker. Under a second stated condition, the solver is never stopped on a method that has a stable map. That the solver ends is **proved** under a third stated condition, in every order of the visits and within a number of visits that can be computed beforehand: the frames have a rank that is bounded, every arrival that changes what is kept raises it, and the arrivals land at the addresses of a finite list ([`Codicil/Method/Follow/Ends.lean`](Codicil/Method/Follow/Ends.lean)). Without that condition the solver need not end. Examples on made-up machines show that the first two conditions are needed, and that the order in which the instructions are visited can decide the outcome. Second, what the standard asks of a method about the flow of control and the stack is written and reconciled, as the first of the two rows above says. Third, the scheme is given those four trees ([`Codicil/Method/Whole.lean`](Codicil/Method/Whole.lean)). Over them the module states a *certificate*: a map that every arrival leaves as it is, for a method whose every instruction, reached or not, obeys the conditions that are asked at every instruction. It has a checker of certificates, a solver, and the judgment *accepted in every order*, which is the working choice on one of the five questions of that row. **Proved**: the checker lists exactly what is wrong with a map; whether a map is a certificate does not depend on the order of the arrivals; what the solver keeps, when it ends with the checker, is a certificate; and what following a method keeps, whatever the order of the visits, is a certificate under three stated conditions. Those are a condition on the program (every type that a class or delegate is declared to extend is of the kind of an object reference), that the test given for verifier-assignable-to is right, and a condition on the part of the state that the row above defines, which is proved of it. An example has a certificate, and no order of the visits ends with a map kept: every order that ends is stopped, and one is. So a method with a certificate and a method that the algorithm accepts are not the same thing, and which of them the standard asks for is one of the five questions. When following a method ends is examined too ([`Codicil/Method/Whole/Ends.lean`](Codicil/Method/Whole/Ends.lean)). It is **proved** to end, in every order and with an explicit bound on the number of visits, under four stated conditions: the test for verifier-assignable-to is right; no class or delegate is declared to extend a managed pointer (a controlled-mutability pointer does not count as one for this condition); the types that the rules give for the method, and those with which its filters and handlers are entered, lie in a finite list that has the base class of each of its types; and the other part of the state has a bounded rank that every change raises, which is proved of the part that the row above defines, with rules that keep that part in step with the stack. Under them a method is accepted exactly when it obeys the conditions that are asked at every instruction and is stopped in no order, and every method is accepted or rejected. Two methods with made-up rules are proved never to be finished by the solver: one where the test is wrong, and one whose types lie in no finite list. That module takes what the rule of each instruction gives as something supplied, and the rules in its examples are made up. Fourth, the rules of this library are joined to it ([`Codicil/Method/Joined.lean`](Codicil/Method/Joined.lean)). A method of real instructions is followed with the rule of each instruction, with the decisions on types found by the combined procedure for the type relations, and with the facts about `this` that the row above defines. The module reads no passage of the standard, and lists the seven choices that the joining makes. It states a certificate, which here also has one mark for each item of each stack that it keeps, a solver, and what it is for such a method to be *accepted* and to be *rejected*. **Proved**: no method is both; a map that the solver keeps is a certificate; a method is rejected where the solver reports an operand that names an address below 0, an instruction that breaks a condition asked at every instruction, or a refusal by a rule or by a tree; what following keeps, whatever the order of the visits, is a certificate, under the conditions on the program and on the test that the third part names, where no operand names an address below 0; and the stack that a rule gives to a next instruction or to a target is the stack before it without as many of its top items, and with as many new ones, as a table says for that instruction. Where the procedure does not settle a judgment on types, following stops there. That stop does not make the method rejected, and a method that is stopped in some order is not accepted either. Following a method of real instructions is **proved** to end, in every order and within a number of visits that is computed from what is given of the method ([`Codicil/Method/Joined/Ends.lean`](Codicil/Method/Joined/Ends.lean)), under two conditions: the test for verifier-assignable-to is right for every two types, and no class or delegate is declared to extend a managed pointer of either kind, a controlled-mutability one included, which is more than the third part asks. The reason is that no rule of the first slice builds a larger type out of one on the stack, so that the types of a method lie in a finite list. Under the two conditions a method is accepted, or rejected, or stopped only at judgments on types that the procedure does not settle; an example of the third is proved. A method of twenty real instructions with a wrong test is proved never to be finished by the solver. So the solver is **proved** complete with enough fuel ([`Codicil/Method/Joined/Complete.lean`](Codicil/Method/Joined/Complete.lean)): where the test is right for every two types and every type that a class or delegate is declared to extend is of the kind of an object reference, the solver with more fuel than that number ends on every accepted method with frames kept, and they are a certificate. The converse fails: a method of ten real instructions is proved to be kept in the solver's order and stopped in another, so that it is not accepted. Three things are not claimed. That following ends with a test that can be run: no such test in the library is proved right for every two types, so nothing is claimed of a run of the command-line driver. That the solver keeps a map shows a certificate, and not that the method is accepted in every order: the examples check every order for one method at a time ([`Codicil/Method/Joined/Examples.lean`](Codicil/Method/Joined/Examples.lean)). And a verdict is one of the library as it stands, for the method as it is given, and not of a ruled reading. It follows the working choices on the open questions, the five and the three of the two rows above among them, where the method is given with the working reading of the type relations; and the module does not check that the parts of what it is given agree, or that the test given for verifier-assignable-to is right. A `newobj` of a delegate's constructor is refused by its rule wherever following reaches it: the instructions that load a function are not in the first slice. The command-line driver runs this solver on a method that is given from outside, as its row above says. |

"Proved" means stated as a Lean theorem, checked by Lean's kernel (its proof checker),
and covered by the [axiom audit](#building-and-checking). A proof that the rules and
the checker agree shows that they say the same thing. It does not show that either
reads the standard correctly; for that, read each clause of the rule beside the passage
it cites.

## Reading the rules

- [`docs/rule-format.md`](docs/rule-format.md) explains the format, and
  [`docs/process.md`](docs/process.md) explains how the work is done.
- [`docs/generated/`](docs/generated/README.md) has one page for each family of
  instructions that one rule covers (such as `ldloc`, `ldloc.s` and `ldloc.0`). The
  page has one row for each clause of the rule: its statement, its sources and the
  Lean line that states it. There is also a page for each group of clauses that
  several rules share, a page for each judgment on a whole method, an index by section
  of the standard, an index by finding, a
  list of the headings of the augments document, and every definition the rules use.
  All of it is generated from the Lean source: the generator writes one data file,
  [`docs/generated/codicil.json`](docs/generated/codicil.json), and renders every page
  from that file.
- The Lean source is in [`Codicil/`](Codicil/):
  - `Tree.lean`: what any rule means, the checker that computes it, and the proofs
    that they agree;
  - `Source.lean`: sources, findings, conventions and rulings, as data;
  - `Families/`: one module for each family, with its clauses, its rule and its
    examples;
  - `Groups/`: the clauses that several rules share, for calls and for prefixes;
  - `Instr.lean`: the rule for an instruction with its prefixes, for every family;
  - `Instr/`: a function that tries to find the decisions on types that this rule
    takes, and examples;
  - `Method/`: for whole methods. `Flow.lean` states what the standard asks of a method
    about the flow of control and the stack, over the types of `Frame.lean`;
    `Stored.lean` and `Orders.lean` have laws of the merge; `Follow.lean` is the scheme
    for following a method; `Whole.lean` gives the scheme the trees of `Flow.lean`;
    `Marks.lean` states what is kept of `this` along the paths of a method, over the
    types of `Tracked.lean`; `Joined.lean` follows a method of real instructions with
    the rules of the library;
  - `Registry.lean`: the list of families, and the checks made across all of them.

## Building and checking

You need [elan](https://github.com/leanprover/elan), which installs the Lean version
pinned in `lean-toolchain`. There are no other dependencies.

```sh
lake build          # build the library and check every proof
scripts/audit.sh    # run `#print axioms` on every theorem; check for disallowed constructs
scripts/docs.sh     # regenerate the rule documentation under docs/generated/
```

The audit confirms that no theorem depends on any axiom other than `propext`,
`Classical.choice` and `Quot.sound`, and that the library uses the constructs listed
in [`ALLOWED.md`](ALLOWED.md) only where that file allows them. Its last
report is [`docs/generated/axiom-audit.txt`](docs/generated/axiom-audit.txt).

## Checking a case of your own

`scripts/check.sh CASE.json` runs the checker on one instruction that you describe in a JSON
file, and prints its verdict, the clauses that failed, and the findings that the outcome rests
on. A case can also be a whole method, which the driver follows with the library's solver; its
answers are others, since the solver follows one order of the visits.
[`docs/driver.md`](docs/driver.md) gives the format of both, with a worked case of each. The
cases it is tested on are in [`tests/check/`](tests/check/cases.txt).

```sh
scripts/check.sh tests/check/worked.json           # check one instruction
scripts/check.sh tests/check/method-worked.json    # follow one method
scripts/check_tests.sh                             # test the driver on every case
```

The driver is *tested*, not *proved*: it runs as interpreted code, and Lean's kernel does not
check its answers. Its passing tests show that it gives the answers that their author expected.
That is self-consistency and nothing more: it is not evidence that a reading of the standard is
right.

## Sources

[`SOURCES.md`](SOURCES.md) gives the edition, URL and SHA-256 of each source. The
standard and the augments document are not redistributed here. Sentences of the
standard and of the augments document are quoted, so that each rule can be read beside
its text; [`NOTICE.md`](NOTICE.md) carries the copyright notice and licence of each.

## Showing it wrong

This repository is meant to be checked and, where it is wrong, shown wrong. If a rule
accepts as verifiable an instruction sequence that the standard, read correctly,
rejects, report it privately, as [`SECURITY.md`](SECURITY.md) explains. Otherwise, open
an issue if a rule misreads the passage it cites, cites the wrong passage, or misses a
condition the standard states. See [`CONTRIBUTING.md`](CONTRIBUTING.md).

## Licence

Licensed under either of

- the Apache License, Version 2.0 ([`LICENSE-APACHE`](LICENSE-APACHE)), or
- the MIT license ([`LICENSE-MIT`](LICENSE-MIT)),

at your option. Unless you state otherwise, any contribution you submit for inclusion
in this work is licensed in the same way, without additional terms.

These licences cover the work of this project. They do not cover quoted text:

- Every quotation from ECMA-335 remains © 2012 Ecma International, and is reproduced
  under the standard's own Copyright License and Disclaimer.
- Every quotation from the augments document is from the .NET runtime project, and is
  reproduced under that project's MIT License.

[`NOTICE.md`](NOTICE.md) gives both notices in full.

The codicil name and logo are covered by the same licence as the project's work; see
[`assets/README.md`](assets/README.md).

[`CODE_OF_CONDUCT.md`](CODE_OF_CONDUCT.md) is the exception to the MIT and Apache-2.0
licences: it is adapted from the
[Contributor Covenant](https://www.contributor-covenant.org/version/3/0/), version
3.0, and is licensed under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).
