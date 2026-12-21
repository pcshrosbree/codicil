# Contributing

This project is a formal reading of CIL verification as ECMA-335 specifies it. The most
useful contribution is to show where the reading is wrong.

## Argue from the standard, not from implementations

**This project's specification is written without looking at implementations.** It
will later be compared with CIL verifiers, and that comparison means nothing if the
specification was shaped by one of them.

So, for anything you contribute to the rules, the definitions or their documentation:

- argue from the text of ECMA-335 and of the augments document, the .NET runtime
  project's addendum to ECMA-335 (see [`SOURCES.md`](SOURCES.md)), quoting the clause;
- do not argue from what ILVerify, the .NET runtime, Mono or any other implementation
  does;
- do not contribute anything derived from reading an implementation's source code.

"Implementation X accepts this" is welcome as a reason to *look* at a clause again. It
is not evidence about what the clause says.

## Reporting a problem with a rule

If a rule misreads the clause it cites, cites the wrong clause or misses a condition,
open an issue with the **Rule or citation problem** form. The best reports give:

- the name of the rule or clause as it appears in the pages under `docs/generated/`;
- the passage of the standard, quoted, with its section number;
- what the rule says and what you think the passage says.

Reports of this kind are welcome even when you are not sure. If two careful readers
disagree about a passage, that is worth recording.

## Reporting a gap in the standard

If the standard is silent, ambiguous or contradicts itself at a point that bears on
verification, open an issue with the **Finding** form.

## Changes to rules and definitions

Rules and shared definitions are written by two authors working independently, whose
drafts are then reconciled (see the [charter](CHARTER.md), section 5). A pull request
that changes a rule or a shared definition directly would bypass that. Please open an
issue instead; the change is then made through the same process.

## Other changes

Pull requests are welcome for documentation, tooling, scripts and proofs, as long as
they do not change what any rule or shared definition says. Before you open one, run
these from the repository root:

```sh
lake build
scripts/audit.sh
scripts/docs.sh
```

All three must succeed, and `docs/generated/` must be up to date.

The library may not use `sorry` (Lean's placeholder for a missing proof), new axioms,
or the other constructs listed in [`ALLOWED.md`](ALLOWED.md). It imports only Lean's
core library.

## Brand assets

The files in `assets/` are not edited, redrawn or regenerated. If one looks wrong,
open an issue.

## Licence

By contributing you agree that your contribution is licensed under MIT OR Apache-2.0,
as the rest of the repository is, without additional terms.

## Conduct

This project follows a [code of conduct](CODE_OF_CONDUCT.md).
