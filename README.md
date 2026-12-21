# codicil

A formal reading of CIL verification under ECMA-335, written and proved in Lean 4.
Every rule cites the standard clause by clause; where the standard is silent or
ambiguous, that is recorded as a finding. A reference to test verifiers against.

## Status: work in progress

This is early work. **Nothing here is yet a reference for any instruction.** What
exists is the charter and a format for rules, shown on a few worked rules.

| Part | State |
|---|---|
| Charter and list of sources | Written: [`CHARTER.md`](CHARTER.md), [`SOURCES.md`](SOURCES.md) |
| Rule format | Design **approved**, with changes required before the rules of the first slice are written: [`docs/rule-format.md`](docs/rule-format.md), section 14 |
| How a rule is read: when it accepts, which clauses fail, the verdict, and the checker | **Proved**, once for every rule: the checker agrees exactly with the rules |
| Worked rules (`ldloc`, `stloc`, `add`, `call`, `callvirt`, `leave`, `ldind`, and the prefixes `volatile.` and `constrained.`) | A demonstration of the format. They rest on placeholder type definitions and are not yet the project's reading of these instructions. |
| Conventions for classes of finding | Two **adopted as working conventions**, in force; they are not rulings: [`docs/conventions.md`](docs/conventions.md) |
| Rulings | **None yet** |
| Comparison with implementations | **Not yet made.** It is made separately, by observation, after the rules concerned are committed; see the [charter](CHARTER.md), section 3. |
| Examples that run the checker on the worked rules | **Tested** only. Passing examples show that the checker is consistent with what their author expected. They are not evidence that a rule reads the standard correctly. |
| Shared definitions: verification types, the three type relations, the merge of stack states, the exception-handling rules | **Not yet written** |
| Laws of the type relations and of the merge | **Not yet written** |
| Rules for the first slice of instructions | **Not yet written** |
| Certificate checker and solver for whole methods | **Not yet written** |

"Proved" means stated as a Lean theorem, checked by Lean's kernel, and covered by the
axiom audit. A proof that the rules and the checker agree shows that they say the
same thing. It does not show that either reads the standard correctly; for that, read
the rule beside the clause it cites.

## What it is

ECMA-335 says which CIL programs are *verifiable* in prose, tables and a sketch of an
algorithm. Codicil writes one reading of that text down formally:

- **Rules**, one for each instruction: its conditions, clause by clause, and its
  result.
- **An executable checker** that computes what the rules say, and reports every
  clause that fails.
- **Proofs** that the rules and the checker agree exactly.
- **A source for every clause**, held as data beside the rule: the partition, section
  and paragraph of the standard, or a heading of the augments document.
- **Findings**, wherever the standard is silent, ambiguous or in conflict with itself.

A rejected instruction is either **invalid** (not correct CIL) or **unverifiable**
(correct CIL outside the verifiable subset). The two verdicts are never merged.

The reading is made from the text of the standard alone. The source code of CIL
verifiers and CLR implementations is deliberately not consulted, so that the
specification can later be compared with them. See the [charter](CHARTER.md).

## Reading the rules

- [`docs/rule-format.md`](docs/rule-format.md) explains the format.
- [`docs/generated/`](docs/generated/README.md) has one page for each family of
  instructions, with its clauses, their sources and its rule; an index by section of
  the standard; an index by finding; and every definition the rules use. It is
  generated from the Lean source.
- The Lean source is in [`Codicil/`](Codicil/). The worked rules are in
  `Codicil/Proposal/`: `Clauses.lean` (the clauses and their sources), `Rules.lean`
  (the rules), `Predicates.lean` (the tables and predicates the rules use) and
  `Tree.lean` (how any rule is read and checked, with the proofs).

## Building and checking

You need [elan](https://github.com/leanprover/elan), which installs the Lean version
pinned in `lean-toolchain`. There are no other dependencies.

```sh
lake build          # build the library and check every proof
scripts/audit.sh    # run `#print axioms` on every theorem; check for disallowed constructs
scripts/docs.sh     # regenerate the rule documentation under docs/generated/
```

The audit confirms that no theorem depends on any axiom other than `propext`,
`Classical.choice` and `Quot.sound`, and that the library uses none of the constructs
listed in [`ALLOWED.md`](ALLOWED.md) beyond the exceptions given there. Its last
report is [`docs/generated/axiom-audit.txt`](docs/generated/axiom-audit.txt).

## Sources

[`SOURCES.md`](SOURCES.md) gives the edition, URL and SHA-256 of each source. The
standard and the augments document are not redistributed here. Sentences of the
standard and of the augments document are quoted, so that each rule can be read beside
its text; [`NOTICE.md`](NOTICE.md) carries the copyright notice and licence of each.

## Showing it wrong

That is what this repository is for. If a rule misreads the clause it cites, cites the
wrong clause, or misses a condition the standard states, please open an issue. See
[`CONTRIBUTING.md`](CONTRIBUTING.md).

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

[`CODE_OF_CONDUCT.md`](CODE_OF_CONDUCT.md) is the exception: it is adapted from the
[Contributor Covenant](https://www.contributor-covenant.org/version/3/0/), version
3.0, and is licensed under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).
