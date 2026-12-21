# Observation requests

> **TL;DR:** A request asks what named implementations do with one small piece of CIL.
> It is written from the project's reading of the sources alone. Each request is about
> one *finding*, a place where the sources are silent, ambiguous or in conflict. It
> gives the instruction sequences that separate the candidate readings, and the verdict
> each reading gives. It says nothing about what any implementation does. Observations
> are made by people other than those who write the rules, after the reading is
> committed.

The [charter](../CHARTER.md), section 3, says how implementations are observed and why
no rule rests on an implementation. This folder holds the requests.

## What a request holds

- **The finding** it is about, and the commit at which the finding, its *working
  choice* and its other readings were recorded. The working choice is the reading the
  rules follow while the finding is open. The reading comes first: a request is written
  only for a finding that is already committed.
- **The cases.** Each is the smallest instruction sequence on which the readings give
  different verdicts, written in the assembly syntax of ECMA-335, Partition II, with
  the instruction in question marked.
- **The verdict under each reading:** accepted, unverifiable or invalid, for the marked
  instruction. If the rest of the method is verifiable, this is also the verdict for
  the method.
- **What to record:** for each named implementation and version, whether it accepts the
  method as verifiable or rejects it, and, if it rejects it, with what message.

A request does not say which verdict is expected of an implementation, and its author
does not see the results until the project's maintainer passes them on with a ruling
(the maintainer's decision on the finding).

## Index

| Request | Finding | Question |
|---|---|---|
| [OR-001](requests/OR-001.md) | F-020 | Is a `leave` within a filter, a fault handler or a finally handler valid when its target is within the same region? |
