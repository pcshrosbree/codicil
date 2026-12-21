<p>
  <a href="README.md">
    <picture>
      <source media="(prefers-color-scheme: dark)" srcset="assets/logo/codicil-lockup-horizontal-dark.svg">
      <img src="assets/logo/codicil-lockup-horizontal.svg" alt="Codicil" width="248">
    </picture>
  </a>
</p>

# Charter

> **TL;DR:** Codicil is a formal reading of CIL verification as ECMA-335 specifies it,
> written and proved in Lean 4 from the sources admitted in section 3, and from no
> implementation. It is meant to be
> read, cited and shown wrong, and later used as a reference to test verifiers
> against. This charter says what is in scope, which sources count, how the work is
> done and what "done" means for each part. The README says which parts are proved,
> which are tested and which are not yet written.

## 1. Purpose

ECMA-335 specifies which CIL programs are verifiable in prose, tables and a sketch of
an algorithm. Implementations of verification differ from one another and from the
text, and the text is in places silent or ambiguous.

Codicil writes down one reading of the text, formally:

- as **rules** that read like the standard's own conditions, each tied to the passage
  of the standard or other source it comes from;
- as an **executable checker** that computes what the rules say;
- with **proofs** that the two agree.

Where the standard does not settle a question, Codicil does not settle it quietly. It
records the question as a **finding**, makes a **working choice** (the reading the
rules use until the question is decided), and marks the choice as open.

The result is a reference: something a verifier can be compared with, where each
difference can be traced to a clause of the standard or to a recorded finding.

## 2. What it is not

- It is not a description of any implementation. It does not say what ILVerify, the
  .NET runtime, Mono or any other system does, and no rule rests on an
  implementation. What implementations are observed to do is recorded separately from
  the rules. An observation may be cited by a ruling (a decision of the maintainer,
  section 3), and where an implementation differs from a rule the difference is listed
  as a divergence. Section 3 describes how observations are made.
- It is not a proof that verified programs are memory safe. It formalises the
  verification rules, not the execution of CIL.
- It is not a metadata validator or a file parser. It starts from decoded
  instructions and metadata facts.

## 3. Sources

`SOURCES.md` lists the sources with their editions and digests. In short:

- **Authority:** ECMA-335, 6th edition, Partitions I to III; the ECMA-335 augments
  document from dotnet/runtime, at a pinned commit; and rulings, the maintainer's
  decisions on open questions for this project, recorded in `RULINGS.md` as they are
  made.
- **Background only:** published formal models of CLR verification. They may suggest
  where to look. No rule rests on one.
- **Excluded:** the source code of every CIL verifier and CLR implementation. Nobody
  writing this specification reads it. No rule appeals to what an implementation
  does, and nor does any argument for a reading made by those who write, reconcile or
  review the rules.

The exclusion is what makes the later comparison meaningful. A specification written
with one eye on an implementation would agree with it for the wrong reason.

**Observations, kept apart.** Implementations are observed from outside: small CIL
cases are run on named implementations, with their versions recorded, and the
verdicts are noted. Those who write, reconcile and review the rules do not make the
observations and do not run an implementation. An observation is not a source for
any rule: no rule rests on an implementation. Observations are recorded separately
from the rules. A ruling may cite an observation, and each difference between an
implementation and a rule is listed as a **divergence**.

## 4. The artifact

This section says what each part must be and what must be proved of it. The README
says which parts are proved, which are tested and which are not yet written.

**Language.** Lean 4, at the version pinned in `lean-toolchain`. The specification
library imports only Lean's core library (`Init` and `Std`).

**Inputs.** The checker is given, as data: the decoded instructions of a method, its
exception table, and the metadata facts the rules need (signatures, the class
hierarchy, accessibility and the like). The metadata is assumed complete. The checker
parses no files.

**Two layers of rules.**

1. *Per-instruction rules*, including an instruction with its prefixes: the stack
   before, the stack after, the side conditions, and the verdict when a condition
   fails.
2. *Whole-method judgments*: control flow, the merge of stack states where paths meet,
   and exception-handling regions.

**Two verdicts, kept apart.** Code can be rejected as **invalid** (not correct CIL) or
as **unverifiable** (correct CIL outside the verifiable subset). The standard
distinguishes them (§III.1.8), and so does every rule here.

**A per-instruction rule is written once,** as a *clause tree*: one line for each
clause, giving the clause and the condition it states. What it means for a tree to
accept, which of its clauses fail, when it rejects, and the function that checks it
are each defined once, for every tree, and proved to agree once. That proof shows
that the checker computes the tree's meaning. It is not a second statement of any
rule. A rule is stated once, and a slip in it is found by reading the rule beside the
clause it cites, not by the proof.

**Written twice and proved to agree exactly,** as a relation that reads like the
standard's own conditions and as an executable function:

- every named predicate, table or function that a rule's condition uses and that is
  more than a lookup of input data;
- the shared relations;
- the *certificate checker*, which checks a supplied map from blocks to stack states
  over all blocks, edges and exception regions.

The *solver*, which computes such a map, is a total function. Where it needs a bound
the bound is an explicit argument. It is to be proved sound, and complete when the
bound is sufficient.

**Shared definitions are written in one place and used by every rule that needs
them:** the
verification types; the standard's three type relations, *compatible-with* (§I.8.7.1,
extended to location types in §I.8.7.2), *assignable-to* (§I.8.7.3) and
*verifier-assignable-to* (§III.1.8.1.2.3); the merge of stack states (§III.1.8.1.3);
and the exception-handling rules (§I.12.4.2).

**Laws.** The laws to be proved are reflexivity and transitivity for each type
relation, and that the merge is a least upper bound. A definition follows the
standard's text and is never bent to make a law provable. If a law fails, that is a
finding: a counterexample is proved where possible, and the clause responsible is
recorded.

**Sources are data.** Every clause of every rule carries its sources as data: a place
in the standard (partition, section, paragraph), a heading of the augments document,
or a finding. A clause under a finding cites the finding. A finding records its
readings, which are the working choice and each alternative, with its effect; and it
records the *convention* its working choice applies, if any. Rulings are data,
each with its basis: it follows the text, it follows an observed behaviour, or it is a
choice where the sources are silent. A finding is an open question until it is ruled
on. The rule documentation is generated from this data and from the rules themselves.

**Nothing unproved is hidden.** The library may not use `sorry`, new axioms,
`partial`, `unsafe`, `native_decide`, `implemented_by`, `extern`, `opaque`, `csimp`,
`Lean.ofReduceBool` or `Lean.trustCompiler`, except as listed, with a reason, in
`ALLOWED.md`. A script runs `#print axioms` on every theorem and confirms that nothing
beyond `propext`, `Classical.choice` and `Quot.sound` appears.

## 5. How the work is done

**Two blind authors.** Two authors draft each batch of definitions or rules
independently, each working from the sources and from the definitions already agreed.
Neither sees the other's draft. The two drafts are then reconciled.

**Every difference is recorded.** Where the two authors read the standard differently,
the difference goes into `DIFFERENCES.md` as a question. Two careful readers
disagreeing is evidence that the standard is ambiguous at that point.

**Review before publication.** The charter, each proposal and each deliverable is
reviewed by an advisor before it is published.

**Rulings.** Open questions, whether findings, conventions or differences, are decided
by the maintainer. Each decision is recorded in `RULINGS.md` with its date and the
question it answers, and is what the finding then rests on.

**Arguing from the text.** The authors, whoever reconciles their drafts, and the
advisor defend a reading by quoting the sources. "This is what implementations do" is
not an argument they may use. Only the maintainer's rulings may cite an observation.

**The reading comes first.** Each batch of rules, with its findings and working
choices, is committed before any observation of it is made. The commit is recorded
with the batch, so that anyone can see that the reading came first. Where the text is
clear and an implementation differs, the rule follows the text.

## 6. What "proved" and "tested" mean

The README says, for each part, which of these applies:

- **Proved:** stated as a Lean theorem, checked by Lean's kernel, and covered by the
  axiom audit (section 4).
- **Tested:** exercised by examples only. A passing test shows that the checker
  agrees with what the test's author expected. It shows self-consistency and nothing
  more: it is not evidence that the reading is right.
- **Not yet written.**

A proof of agreement between the rules and the checker shows that they say the same
thing. It does not show that either is a correct reading of the standard. That
question is answered only by reading the rule beside the clause it cites, which is
why the citation is attached to the rule.

## 7. Order of work

1. This charter and `SOURCES.md`.
2. The rule format, shown on worked rules.
3. The shared definitions and their laws.
4. The rules for a first slice of instructions.
5. For that slice: the certificate checker and the solver, their tests, the axiom
   audit, the laws proved and the laws that failed, `DIFFERENCES.md`, and the list of
   every place the standard is silent or ambiguous.

## 8. Out of scope for now

- Rules for instructions beyond the first slice.
- Partitions IV to VI of the standard.

Comparing the specification with implementations is in scope, but it is not done by
those who write the rules. The comparison is made separately, using this repository
as published, as section 3 describes.

## 9. Amendments

- **2026-12-20.** Section 4: a per-instruction rule is written once, as a clause
  tree, where the charter first said that every judgment is written twice. Sections
  2, 3 and 5: observations of implementations are recorded separately and may be
  cited only by a ruling, and each difference between an implementation and a rule is
  listed as a divergence. Section 8: comparison with
  implementations is no longer out of scope; it is made separately.
- **2026-12-20.** Section 4, "Sources are data": a clause under a finding cites the
  finding; a finding records its readings and any convention its working choice
  applies; and rulings are data, each with its basis. A convention and a ruling are no
  longer kinds of source of their own.
- **2026-12-20.** Section 5, "Rulings": a decision, once recorded, is what the finding
  then rests on, where the charter first said that it may be cited as a source.
