<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/readme/codicil-readme-banner-1280x640-dark.png">
    <img src="assets/readme/codicil-readme-banner-1280x640.png" alt="Codicil: a formal reading of CIL verification. Open source. ECMA-335 and Lean 4." width="1280">
  </picture>
</p>

<p align="center">
  <a href="https://github.com/pcshrosbree/codicil/actions/workflows/ci.yml"><img src="https://github.com/pcshrosbree/codicil/actions/workflows/ci.yml/badge.svg?branch=main" alt="CI status of the main branch"></a>
  <a href="https://pcshrosbree.github.io/codicil/"><img src="https://github.com/pcshrosbree/codicil/actions/workflows/pages.yml/badge.svg?branch=main" alt="Documentation site: status of its last publication"></a>
</p>

# codicil

A formal reading of CIL verification under ECMA-335, written and proved in Lean 4.
Every rule cites the standard clause by clause; where the standard is silent or
ambiguous, that is recorded as a finding. It is being built as a reference to test
verifiers against.

This is early work: nothing here is yet a reference for any instruction. See
[Status](#status-work-in-progress).

The rules, findings and definitions can be read on the
[documentation site](https://pcshrosbree.github.io/codicil/).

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
disagreement between the two recorded. You are not asked to trust the authors.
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

This is early work. **Nothing here is yet a reference for any instruction.** The
table gives the state of each part in a few words. [`docs/status.md`](docs/status.md) says
what is proved of each, what is not claimed, and which questions stay open.

| Part | State |
|---|---|
| Milestone reached | **None yet.** Three are planned: [`docs/process.md`](docs/process.md), section 7 |
| Charter and list of sources | Written: [`CHARTER.md`](CHARTER.md), [`SOURCES.md`](SOURCES.md) |
| Rule format | Design **approved** by the maintainer: [`docs/rule-format.md`](docs/rule-format.md) |
| What any rule means, and the checker that computes it | **Proved** once, for all rules: the checker agrees exactly with the rules |
| Shared definitions: types, type relations, the merge of stack states, exception handling | **Written; two of eleven questions ruled on** |
| Laws of the type relations and of the merge | Some **proved**, some **refuted** by proved counterexamples |
| Rules for the first slice of instructions | **Written and reconciled**, with questions of reading open under working choices |
| Procedures that answer the type relations | **Proved** sound, not complete |
| What the standard asks of a whole method | **Written and reconciled**, with questions of reading open under working choices |
| Certificate checker and solver for whole methods | **Written; proved in part** |
| Command-line driver, and the examples that run the checker | **Tested** only, not proved |
| Conventions and rulings | Three working conventions ([`docs/conventions.md`](docs/conventions.md)); three rulings ([`RULINGS.md`](RULINGS.md)) |
| Comparison with implementations | **Not yet made** |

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

Two other parts of the repository are not under the MIT and Apache-2.0 licences. The
documentation site uses four faces of Newsreader by Production Type: Regular, Italic,
Medium and SemiBold. The four font files in [`site/fonts/`](site/fonts/) are © 2020 The
Newsreader Project Authors. They are licensed under the SIL Open Font License 1.1
([`site/fonts/OFL.txt`](site/fonts/OFL.txt)).
[`CODE_OF_CONDUCT.md`](CODE_OF_CONDUCT.md) is adapted from the
[Contributor Covenant](https://www.contributor-covenant.org/version/3/0/), version
3.0, and is licensed under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).
