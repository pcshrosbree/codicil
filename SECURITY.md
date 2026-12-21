# Security policy

## What counts as a security problem here

Codicil is a specification of CIL verification and a reference checker. It is not a
security boundary, and nothing should rely on it to decide whether code is safe to run.

Report these two kinds of problem privately:

- **A rule that accepts unsafe code:** an instruction sequence that the rules accept as
  verifiable although the standard, read correctly, rejects it. A verifier tested
  against this reference could inherit the mistake and accept the same unsafe code.
- **A problem in the repository's tooling or build**, such as a script or workflow
  that could run untrusted input.

An ordinary misreading of the standard that only rejects too much is not a security
problem. Please report it as a normal issue.

## How to report

Use GitHub's private vulnerability reporting for this repository: open the
**Security** tab and choose **Report a vulnerability**. If you cannot use that, write
to codicil@rydra.dev. Please do not open a public issue for a problem of the two
kinds above.

For a rule, include the rule concerned, the instruction sequence and the clause of the
standard you rely on. For a tooling or build problem, include the file concerned and
the input that triggers the problem.

## What to expect

This is a small project with one maintainer. You should have an acknowledgement
within two weeks. Fixes are made on the main branch; there are no supported release
branches.
