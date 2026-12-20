# codicil

A formal reading of CIL verification under ECMA-335, written and proved in Lean 4.
Every rule cites the standard clause by clause; where the standard is silent or
ambiguous, that is recorded as a finding. A reference to test verifiers against.

## Status: work in progress

This is early work. **Nothing here is yet a reference for any instruction.** What
exists is the charter and a proposed format for rules, shown on six worked rules.

| Part | State |
|---|---|
| Charter and list of sources | Written: [`CHARTER.md`](CHARTER.md), [`SOURCES.md`](SOURCES.md) |
| Rule format | **Proposed**, not yet approved: [`docs/rule-format.md`](docs/rule-format.md) |
| Six worked rules (`ldloc`, `stloc`, `add`, `call`, `leave`, `volatile. ldind`) | A demonstration of the format. Written in both forms, and **proved** to agree. They rest on placeholder type definitions and are not yet the project's reading of these instructions. |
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

- **Rules** in the style of inference rules, one for each way an instruction can be
  accepted or rejected.
- **An executable checker** that computes what the rules say.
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
- [`docs/generated/rules.md`](docs/generated/rules.md) lists every rule with its
  clauses and sources, and the findings so far. It is generated from the Lean source.
- The Lean source is in [`Codicil/`](Codicil/). The worked rules are in
  `Codicil/Proposal/`: `Rules.lean` (the rules), `Checker.lean` (the checker) and
  `Agreement.lean` (the proofs).

## Building and checking

You need [elan](https://github.com/leanprover/elan), which installs the Lean version
pinned in `lean-toolchain`. There are no other dependencies.

```sh
lake build          # build the library and check every proof
scripts/audit.sh    # run `#print axioms` on every theorem; check for disallowed constructs
scripts/docs.sh     # regenerate docs/generated/rules.md and check the form of the rules
```

The audit confirms that no theorem depends on any axiom other than `propext`,
`Classical.choice` and `Quot.sound`, and that the library uses none of the constructs
listed in [`ALLOWED.md`](ALLOWED.md) beyond the exceptions given there. Its last
report is [`docs/generated/axiom-audit.txt`](docs/generated/axiom-audit.txt).

## Sources

[`SOURCES.md`](SOURCES.md) gives the edition, URL and SHA-256 of each source. The
standard and the augments document are not redistributed here.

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

The codicil name and logo are covered by the same licence; see
[`assets/README.md`](assets/README.md).
