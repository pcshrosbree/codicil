# Security policy

## What counts as a security problem here

Codicil is a specification and a reference checker. It is not a security boundary,
and nothing should rely on it to decide whether code is safe to run.

Two kinds of problem are still worth reporting privately:

- **A rule that accepts unsafe code:** an instruction sequence that the rules accept as
  verifiable although the standard, read correctly, rejects it. If a verifier were
  tested against this reference and inherited the mistake, that could matter.
- **A problem in the repository's tooling or build**, such as a script or workflow
  that could run untrusted input.

An ordinary misreading of the standard that only rejects too much is not a security
problem. Please report it as a normal issue.

## How to report

Use GitHub's private vulnerability reporting for this repository: open the
**Security** tab and choose **Report a vulnerability**. If you cannot use that, write
to codicil@rydra.dev. Please do not open a public issue for a problem of the two
kinds above.

Include the rule or file concerned, the instruction sequence or input, and the clause
of the standard you rely on.

## What to expect

This is a small project with one maintainer. You should have an acknowledgement
within two weeks. Fixes are made on the main branch; there are no supported release
branches.
