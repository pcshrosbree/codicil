<p>
  <a href="README.md">
    <picture>
      <source media="(prefers-color-scheme: dark)" srcset="assets/logo/codicil-lockup-horizontal-dark.svg">
      <img src="assets/logo/codicil-lockup-horizontal.svg" alt="Codicil" width="248">
    </picture>
  </a>
</p>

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
open an issue with the **Rule or citation problem** form.

There is one exception. If a rule accepts as verifiable an instruction sequence that
the standard, read correctly, rejects, do not open a public issue: a verifier tested
against this reference could inherit the mistake. Report it privately, as
[`SECURITY.md`](SECURITY.md) explains.

The best reports give:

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
scripts/check_tests.sh
python3 scripts/check_manifest.py assets
python3 scripts/check_links.py
python3 -m unittest discover -s scripts
python3 -m unittest discover -s site
python3 site/build.py --data docs/generated/codicil.json --assets assets \
  --notice NOTICE.md --out _site --commit "$(git rev-parse HEAD)"
```

All of them must succeed, and `docs/generated/` and `RULINGS.md` must be up to date:
`scripts/audit.sh` and `scripts/docs.sh` write them. The last command builds the
documentation site; it needs the folder `_site/` to be missing or empty. You need Python
3.10 or later and a git checkout, not a downloaded archive.

The library may not use `sorry` (Lean's placeholder for a missing proof), new axioms,
or the other constructs listed in [`ALLOWED.md`](ALLOWED.md). It imports only Lean's
core library.

## Contributions made with AI tools

You may use AI tools. You answer for what you submit, however it was made, including its
licence and where it came from. The rule on implementations above holds for the tool as
well: do not give it the source code of a CIL verifier or a CLR implementation to work
from, and do not submit a claim about the standard that you have not checked against the
passage it quotes.

## Brand assets

The files in `assets/` are not edited, redrawn or regenerated. If one looks wrong,
open an issue.

## Licence

Unless you state otherwise, any contribution you submit for inclusion in this work is
licensed in the same way as the project's own work, under MIT OR Apache-2.0, without
additional terms. Some material in the repository is licensed separately, such as
quoted text and the code of conduct; the README's [Licence](README.md#licence) section
lists it.

## Conduct

This project follows a [code of conduct](CODE_OF_CONDUCT.md).
