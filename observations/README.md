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

A request may be about a finding that is already ruled, since a ruling on the text does
not end observation. The request then gives the ruling. A result that differs from a
ruling is recorded as a divergence; it does not change the ruling by itself.

## Index

| Request | Finding | Question |
|---|---|---|
| [OR-001](requests/OR-001.md) | F-020 | Is a `leave` within a filter, a fault handler or a finally handler valid when its target is within the same region? |
| [OR-002](requests/OR-002.md) | F-010 | May a `leave` exit a filter? |
| [OR-003](requests/OR-003.md) | F-006 | Without the localsinit bit, is a load from a local that has been assigned verifiable? |
| [OR-004](requests/OR-004.md) | F-003 | May the same prefix appear twice on one instruction? |
| [OR-005](requests/OR-005.md) | F-002 | Is `volatile.` before an instruction that is not in its list invalid? |
| [OR-006](requests/OR-006.md) | F-019 | May `callvirt` call a method that is not virtual, or a method of an interface? |
| [OR-007](requests/OR-007.md) | F-018 | May `callvirt` be used through a managed pointer to a value type? |
| [OR-008](requests/OR-008.md) | F-013 | Does `constrained. callvirt` allow a method of an interface that thisType implements? |
| [OR-009](requests/OR-009.md) | F-024 | Must the pointer given to `constrained.` point to thisType itself? |
| [OR-010](requests/OR-010.md) | F-023 | Is a call to a method that returns a managed pointer verifiable? |
| [OR-011](requests/OR-011.md) | F-021 | Is a store to a local valid when the value's type is verifier-assignable-to the local's type but is not the same type? |
| [OR-012](requests/OR-012.md) | F-027 | Is `ldind` valid through a pointer to a type that is assignable-to the type the instruction names but is not that type? |
| [OR-013](requests/OR-013.md) | F-060 | May a `rethrow` stand in a handler that is nested within a catch handler? |
| [OR-014](requests/OR-014.md) | F-061 | May a `rethrow` stand in a filter that lies within a catch handler? |
| [OR-015](requests/OR-015.md) | F-028 | When two object types meet at a join, what type does the stack slot get? |
| [OR-016](requests/OR-016.md) | F-011 | Is adding an integer to a value loaded from a location of unmanaged pointer type verifiable? |
| [OR-017](requests/OR-017.md) | F-030 (ruled, R-001) | Is a vector verifier-assignable-to a general array of rank 1, or the reverse? |
| [OR-018](requests/OR-018.md) | F-044 | Which parts of the calling convention are compared between two method pointer types? |
| [OR-019](requests/OR-019.md) | F-104, F-108, F-110 and F-117 | Before the base constructor is called, may `this` be copied, discarded or stored, or its argument slot be written or have its address taken? |
| [OR-020](requests/OR-020.md) | F-102 | In a virtual method of a value type, is argument 0 a managed pointer to the value or its boxed form? |
| [OR-021](requests/OR-021.md) | F-011 | May the address of a local of unmanaged pointer type be stored to a local whose type is a managed pointer to that type, or a managed pointer to `native int`? |
| [OR-022](requests/OR-022.md) | F-120 | Before the base constructor is called, may `this` be compared with null by `ceq`? |
| [OR-023](requests/OR-023.md) | F-121 | May a method pointer be compared, added to or converted, as a `native int` may? |

## Findings without a request

- **F-005.** Its readings give the same verdict for every method whose exception table
  §I.12.4.2.7 allows, so no valid method separates them.
- **F-026.** No instruction written so far may carry two different prefixes under
  either reading.
- **F-001, F-004, F-007, F-009, F-017, F-022 and F-025.** The readings of each
  differ only in the kind of rejection, invalid or unverifiable. Requests for them are
  still to be written; they can tell the readings apart only on an implementation that
  distinguishes the two kinds.
- **F-008, F-012, F-014, F-015 and F-016.** No clause written so far cites any of
  these findings. The index by finding says, for each, what is still to be written.
  The other readings of F-015 and F-016 have an effect that is not established; a
  request is written for such a reading once its effect has been worked out.
- **F-051.** A request is still to be written. A store of a method pointer of one
  type to a local of another, as in OR-018, would separate its readings.
- **F-052 and F-053.** No rule written so far binds a delegate or checks an override,
  so no method that separates their readings can be written yet with instructions that
  have rules.
- **The other findings of the shared definitions,** F-029 to F-050 apart from F-030
  and F-044, and F-062 to F-080. The rules for the loads and stores use the
  definitions on types, and no rule uses those on exception handling yet. Requests
  for the findings whose readings differ on valid code are still to be written.
- **The other findings of the loads and stores:** F-101, F-105, F-106, F-107, F-109,
  F-111, F-112, F-113, F-114, F-116, F-118 and F-119. Requests are still to be
  written. The readings of F-101 and F-109 differ only in the kind of rejection.
  F-113 is about values and changes no verdict.
- **The other findings of the numeric instructions,** F-122 to F-139. The case of OR-016
  bears on F-123 as well as on F-011. For the rest:
  - F-122, F-126, F-127, F-128 and F-129: requests are still to be written. The readings of
    F-122 differ only where a reading of F-011 keeps an unmanaged pointer type on the stack.
  - F-124, F-125, F-130 and F-131: requests are still to be written. The readings of each
    differ only in the kind of rejection.
  - F-134, F-135 and F-136 are about instructions that have no rule yet.
  - F-132, F-133, F-137, F-138 and F-139: no clause cites them, and the effect of their other
    readings on a verdict is not established.
