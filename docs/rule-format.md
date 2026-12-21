<p>
  <a href="../README.md">
    <picture>
      <source media="(prefers-color-scheme: dark)" srcset="../assets/logo/codicil-lockup-horizontal-dark.svg">
      <img src="../assets/logo/codicil-lockup-horizontal.svg" alt="Codicil" width="248">
    </picture>
  </a>
</p>

# The rule format

> **TL;DR:** A rule is written once, as a *clause tree*: one line per clause, each
> giving the clause and the condition it states. Each clause carries its source and
> its kind as data, and each condition its verdict. When a rule accepts, which
> clauses fail, the verdict, the executable checker, and the proofs that these agree
> are all defined **once**, for every rule. An author writes a clause table, a rule
> of about seven lines and its *shape* (the rule's lines with the conditions and the
> result left out), and no proofs. Nine worked rule families show the format, one of
> them a prefix that changes what its instruction requires. **Status: the design was
> approved by the maintainer on 2026-12-20, with changes required before the rules
> for the first slice of instructions are written.** Section 14 gives the decisions
> and lists those changes. Until they are made, the library is as this document
> describes it.

This document says how per-instruction rules are written. The worked rules test
the form on real clauses of the standard; they are not yet the project's reading of
those instructions. They are in `Codicil/Proposal/`. The generated documentation,
starting at [`generated/README.md`](generated/README.md), has one page for each
family of instructions, an index by section of the standard, an index by finding (a
place where the sources are silent, ambiguous or in conflict; section 6), and every
definition the rules' conditions use. The definitions that decide which rule applies
to an instruction with prefixes are in `Codicil/Proposal/Rules.lean`.

The first version of this proposal wrote every failure rule and every agreement proof
by hand. It is kept in the repository's history and compared in section 12.

## 1. What a rule must say

For each instruction, with its prefixes: the **stack before**; the **stack after**
and where control goes; the **side conditions**; for each condition the **verdict**
when it fails, *invalid* or *unverifiable*; and for each of these, **where the
standard says so**.

## 2. Clauses

A *clause* is one thing a rule says. Each has an identifier and a record of data:

```lean
structure ClauseInfo where
  kind : ClauseKind        -- requires v | defines | allows
  text : String            -- one line of English, for the reader
  sources : List Source    -- where the clause comes from; never empty
  leftOut : Option String  -- if the clause states less than its sources do: what, and why
```

| Kind | Meaning |
|---|---|
| `requires v` | a condition; `v` is the verdict when it fails |
| `defines` | defines part of the result; cannot fail |
| `allows` | records that something is accepted where the sources are silent; cannot fail |

A source is a place in the standard (partition, section, locator), a heading of the
augments document ([`SOURCES.md`](../SOURCES.md)), a *ruling* (a decision of the
maintainer), or a *convention* ([`conventions.md`](conventions.md)), which carries
the question it raises and stays open until ruled on.

The function from clause identifiers to this data is total, so Lean rejects the
library if a clause has no data, and a theorem states that no clause has an empty
list of sources. This clause table is the one place where the reading classifies each
condition as a matter of validity or of verifiability.

## 3. A rule is a clause tree

```lean
def stlocRule (n : Nat) (s : State Ty) : Rule (Succ Ty) stlocShape :=
  .test .stloc_range (n ≤ 65534) <|
  .bind .stloc_stack (top1 s.stack) fun (v, rest) =>
  .bind .stloc_index M.locals[n]? fun t =>
  .test .stloc_assignable (T.VerifierAssignableTo v t) <|
  .done .stloc_result ⟨some ⟨rest⟩, []⟩
```

Read it from the top. There are four kinds of line:

| Line | Meaning |
|---|---|
| `.bind c found fun x => …` | clause `c` holds when `found` yields a value; the lines below may use it as `x` |
| `.test c p` | clause `c` holds when the proposition `p` does |
| `.note c` | clause `c` always holds |
| `.done c result` | clause `c` defines the result |

So the rule above says: the index is at most 65534; the stack has a top item `v`
over `rest`; local `n` exists, with type `t`; `v` is verifier-assignable-to `t`; and
the instruction falls through with the stack `rest`.

**What a clause needs is declared, and checked by Lean.** A clause *needs* every
`bind` clause above it: it is checked only when all of them hold, because it may be
stated in terms of what they found. The declaration is the rule's *shape*: the same
lines with the conditions and the result left out.

```lean
def stlocShape : Shape :=
  .test .stloc_range <|
  .bind .stloc_stack <|
  .bind .stloc_index <|
  .test .stloc_assignable <|
  .done .stloc_result
```

The shape is part of the rule's type, `Rule (Succ Ty) stlocShape`, so a rule whose
lines differ from its declared shape does not compile. The generated documentation
prints, for each clause, the clauses it needs.

Two `bind` lines are always ordered, so the later is recorded as needing the earlier
even when the two are independent, as `stloc_index` and `stloc_stack` are. Here the
only effect is on which failures are reported: on an empty stack, a missing local is
not reported as well. In general, such a need cannot change a verdict without the
case being listed (section 5).

**Successors.** The result gives the state on falling through, if the instruction can
fall through, and the state carried to each branch target. `leave` ends
`.done .leave_result ⟨none, [(target, ⟨[]⟩)]⟩`: no fall-through, one target, empty
stack. Merging states at a target belongs to the whole-method judgment.

## 4. What is defined once, for every rule

`Codicil/Proposal/Tree.lean` defines, by recursion on the lines of any rule:

- `r.Accepts x`: every clause holds, and the result is `x`;
- `r.Fails c`: clause `c` fails, meaning its condition does not hold although every
  `bind` clause above it does;
- `r.Rejects v`: the rule rejects with verdict `v`;
- `r.run`: the executable checker, which returns the result or **every** failed
  clause, in the sense of `r.Fails`.

It also proves the following, each a single theorem about all rules:

| Theorem | Statement |
|---|---|
| `Rule.run_ok_iff` | the rule accepts with result `x` if and only if the checker returns `x` |
| `Rule.run_fail_iff` | clause `c` fails if and only if the checker reports `c` |
| `Rule.run_verdict_iff` | the rule rejects with verdict `v` if and only if the checker's verdict is `v` |
| `Rule.total` | every rule accepts or has a failed clause |
| `Rule.accepts_unique` | a rule has at most one result |
| `Rule.accepts_not_fails` | no rule both accepts and fails |

So the failure rules are not written: "clause `c` fails" is derived from the success
rule and the declared needs. And no agreement proof is written per instruction.

A rule can still be restated in the classical form, premises over a conclusion, and
the restatement proved. `stloc_accepts_iff` does this for `stloc`:

```lean
(stlocRule T M n s).Accepts σ ↔
  ∃ v rest t,
    s.stack = v :: rest ∧ M.locals[n]? = some t ∧ n ≤ 65534
    ∧ T.VerifierAssignableTo v t ∧ σ = ⟨some ⟨rest⟩, []⟩
```

**What none of this proves.** Agreement shows that the checker computes what the
rules say. It does not show that the rules say what the standard says. Nothing but
reading a rule beside its cited clauses can show that.

## 5. The verdict

Several clauses can fail at once. The verdict is computed from all of them:

> **invalid** if any failed clause is a validity condition; **unverifiable** if some
> clause failed and none of the failed clauses is a validity condition.

This follows §III.1.8.1, "Only valid programs shall be verifiable", and makes the
verdict independent of the order in which conditions are tested.

There is one way this could be defeated: a validity clause that needs a
verifiability clause. If the verifiability clause fails, the validity clause is not
checked, and the verdict is *unverifiable* although the instruction might also have
been *invalid*. Every such pair is therefore listed with its reason, and the theorem
`crossVerdict_all_justified` proves the list complete. The worked rules have one:

| Validity clause | needs | Why |
|---|---|---|
| `ldind_ref_not_generic` | `ldind_managed` | The condition is about T, the type addr points to. T exists only when addr is a managed pointer. |

## 6. Conventions and findings

A *finding* is a place where the sources are silent, ambiguous or in conflict. It is
data in the library, with a *working choice*: the reading the rules use until the
question is ruled on.

**Every working choice is carried by clauses.** A choice to reject is a `requires`
clause with a convention among its sources: `volatile_repeat` makes a repeated
`volatile.` prefix invalid, by convention C-2. A choice to accept is an `allows`
clause, which always holds; no worked rule has one at present. Each finding names the
clauses that carry its choice.

**An accepted instruction reports the open choices it rests on.** `Instr.restsOn`
gives the clauses of its rule that rest on a convention or carry a finding's working
choice, and `Instr.openFindings` gives the findings. An accepted `ldloc` rests on
F-006; an accepted `stloc` on F-001; an accepted `leave` on F-004, F-005 and F-010.
Two theorems, `every_convention_has_a_finding` and `every_finding_has_a_clause`, keep
the clauses and the findings in step: every clause that rests on a convention is named
by a finding, and every finding names its clauses or says why it names none yet.

These lists are computed from the clauses of the instruction's rule, so they report
too much: an accepted `volatile. ldind.i4` lists F-002 and F-003, though no reading
of either finding would reject it. Section 14 lists the change required.

Findings are grouped into classes by the kind of question they raise, and are handled
by class. [`conventions.md`](conventions.md) gives the
conventions for the first two classes. They are working conventions, in force, and
not rulings.

## 7. Named predicates, functions and tables

Much of the reading sits in what the conditions mention: `addCell` is Table III.2,
`LeaveSrcProtected` is a rule of §I.12.4.2.8.2.8. The generated documentation prints
the definition of every predicate, function, table and structure that any rule uses,
found by following the rules' own references, so nothing a rule depends on is out of
sight.

A predicate over the exception table is written twice, as a proposition and as a
function to `Bool`, with a proof that the two agree. The type relations will be
delivered in the same way.

## 8. Prefixes

An instruction and its prefixes are one instruction (§III.1.7.1), so a rule's subject
is the list of prefixes together with the operation.

There are two kinds of prefix, and one of each is worked.

**A prefix that leaves the instruction as it is: `volatile.`** It adds lines in front
of that instruction's rule: a condition on what follows it, and a note that the
instruction is otherwise unchanged. A second condition makes a repeated prefix
invalid, by convention C-2.

**A prefix that changes what the instruction requires: `constrained.`** The prefixed
instruction has a rule of its own, with its own clauses. It is not the rule for
`callvirt` with lines added, because the two ask different things of the same stack:

| | `callvirt method` | `constrained. thisType callvirt method` |
|---|---|---|
| the item under the arguments | obj | ptr |
| what it must be | of a type verifier-assignable-to the method's `this` type | a managed pointer to thisType |
| the further condition | none | boxed thisType is verifier-assignable-to the type the method belongs to |

```lean
  .test .constrained_this (T.VerifierAssignableTo (T.boxed thisType) m.owner) <|
  .bind .constrained_stack (popCall m.params.length s.stack) fun (ptr, args, rest) =>
  .test .constrained_args (Forall₂ T.VerifierAssignableTo args m.params) <|
  .bind .constrained_ptr_byref (T.pointee ptr) fun pointee =>
  .test .constrained_ptr_type (pointee = thisType) <|
```

In this excerpt, each condition stands below only the `bind` lines whose values it
reads. The condition on boxed thisType reads neither the stack nor ptr, so it comes
first in this excerpt, and its failure is reported whatever the stack holds.

The examples use one method, with the same two items on top of the stack: a managed
pointer to a value type, under an `int32`. There, `callvirt` is rejected as unverifiable by `callvirt_this`, and
`constrained. callvirt` is accepted.

The first line of the prefixed rule reads the whole instruction, prefixes and
operation together, so where a prefix may stand is an ordinary clause:
`constrained_follows` requires the prefix immediately before a `callvirt`, and fails
for `constrained. add`, for a doubled prefix, and for `constrained. volatile.
callvirt`.

Still to be written in the same two ways:

- the prefixes `readonly.` and `tail.`, which change what the instruction produces or
  where control goes;
- the prefixes `unaligned.` and `no.`;
- the joint restrictions, which are clauses over the whole list of prefixes, such as
  §III.2.6 allowing `volatile.` on `ldsfld` and `stsfld` but not `unaligned.`.

## 9. Instruction variants and encodings

The input is a decoded instruction. `ldloc indx`, `ldloc.s indx` and `ldloc.0` to
`ldloc.3` all decode to `ldloc n`, and there is one rule for them.

A condition the standard states on an instruction is in scope when it can be stated
on the decoded form: "indx shall lie in the range 0–65534" is the clause
`ldloc_range`, and holds trivially of the short forms. A condition that exists only
in the bytes is the decoder's and is out of scope: that `ldloc.s` cannot express an
index above 255, or that the instruction block ends on a complete instruction
(§III.1.7.1). The decoded form does not record which encoding was used. If a rule is
found to depend on the encoding, the operation will gain a field for it.

## 10. What is checked mechanically

As theorems, checked whenever the library is built:

- `every_clause_in_one_rule`: every clause stands on exactly one line of the rules,
  where the lines for `volatile.` are counted once, in front of the rule for `ldind`;
- `shapes_wellKinded`: `bind` and `test` lines carry conditions, `note` lines and the
  last line carry clauses that cannot fail, and the last line defines the result;
- `crossVerdict_all_justified`: section 5's table is complete;
- `every_convention_has_a_finding` and `every_finding_has_a_clause` (section 6);
- the six theorems listed in section 4.

By Lean's type checker: every rule has exactly its declared shape.

By `scripts/docs.sh`: the Lean source text of every rule can be found and printed.

By `scripts/audit.sh`: `#print axioms` on every theorem; no disallowed construct; no
library file left unimported; each compiler-generated declaration is confirmed by
the absence of a source position and by the link Lean reports to the declaration it
was generated for, not by its name alone.

Both scripts were run against deliberately broken versions of the library; the
results are reported with each delivery.

## 11. What the examples show

`Codicil/Proposal/Examples.lean` runs the checker on a toy type system, with each
example checked by Lean's kernel. The examples show that the checker computes and
what its answers look like. They are **tested, not proved** to be right: a passing
example shows only that the checker agrees with what the example's author expected.

## 12. Cost, and what an author writes

| | First version | This version |
|---|---|---|
| Written per instruction | clause table; success rule; one failure rule per condition; checker; agreement proofs | clause table; shape; rule |
| Lines per instruction, beyond the clause table | about 225, of which about 135 are proofs | about 15, none of them proofs |
| Written once | — | about 290 lines, proofs included |
| A clause's needs | repeated by hand in each failure rule | declared once, in the shape |

Two *blind authors* draft the rules independently, without seeing each other's drafts
([`CHARTER.md`](../CHARTER.md), section 5). **Each writes**, for each instruction: the
clause table entries (kind, verdict, statement, sources), the shape, and the rule;
and, where a condition needs one, a new predicate or table. No failure rules and no
proofs.

## 13. Limits of the worked rules

- **Placeholder types.** The verification types and the type relations are not
  written yet. The worked rules take them as a parameter.
- **`call` is partial.** It covers the "typical use" of §III.3.19, items (a) to (e).
  Constructors, `tail.`, and the restriction on calling a non-final virtual method
  are not covered. Nor is the sentence "If the target method is global (defined
  outside of any type), then the method shall be static": the description of a method
  that the rules read does not say whether it is global.
- **`call` and `callvirt` state no type condition of validity.** Their Correctness
  paragraphs ask for arguments of the correct type in general words. The rules state
  only the verifiability conditions; finding F-001 records why, and the other reading.
  The same holds for `ldind` and "in a manner consistent with the type of the
  pointer". `ldind` also has no clause for the alignment of the address, which the
  state does not record.
- **`callvirt` has no condition about value types, and none that the method be
  virtual.** Partition II says that `callvirt` "shall not be used with unboxed value
  types" (finding F-018), and §I.12.4.1.3 says that the method token "shall refer to a
  virtual method on a class that is a direct ancestor of the class of the first
  argument" (finding F-019). The worked rule follows §III.4.2 in both cases.
- **Accessibility is one fact about the method.** The rules read whether the method is
  accessible from the call site as given. For family access, §I.8.5.3.2 adds a
  requirement for verifiable code on the item the member is accessed through, and
  the rules do not pass that item on.
- **The state is only the stack.** Constructors need to know whether `this` is
  initialised; the virtual-call restriction needs to know that a stack item is the
  `this` argument.
- **`maxstack`** is to be checked in the whole-method judgment (§III.1.7.4), as
  approved in section 14.
- **Two prefixes only**, `volatile.` and `constrained.` (section 8).
- **`constrained.` covers the `callvirt` form only.** The augments document also
  allows the prefix on `call` and `ldftn`, for a virtual static method of an
  interface. Those forms are not written. Until they are, the worked rule rejects
  `constrained. call`, which is wrong for such a method, and `constrained. ldftn`
  cannot be written at all, since `ldftn` is not among the worked instructions. The
  clause `constrained_follows` cites the
  augment and records, as data, what it leaves out and why; the generated page prints
  it beside the clause.
- **"A managed pointer to thisType" is tested as equality of types.** With the
  placeholder types, `constrained_ptr_type` asks that the type ptr points to be the
  same type as thisType. Whether §III.2.1 means identity of types, identity of
  verification types, or the standard's pointer-element-compatible-with relation is
  to be settled when the type definitions are written.
- **The blind authors see one worked family, `ldloc`.** Every worked instruction is in
  the first slice of instructions to be drafted. The two authors are given this
  format, the conventions in force and the `ldloc` family, which is marked as not
  blind-authored. They are not given the other eight worked families, the predicates
  those use, the examples or the list of findings. For those eight families the
  worked rule is a third draft when the two authors' drafts are reconciled, with the
  caveat that its author is also the reconciler; a difference from it is recorded
  like any other.

## 14. Decisions, and changes required

The maintainer decided the four questions this document asked, on 2026-12-20.

1. **The format: approved.** A per-instruction rule is written once, as a clause tree
   (section 3). What it means for a tree to accept, which clauses fail, when it
   rejects and the checker are defined once for every tree and proved to agree once
   (section 4). That proof shows that the checker computes the tree's meaning; it is
   not a second statement of any rule. What is still written twice and proved to
   agree: every named predicate, table or function that a rule's condition uses and
   that is more than a lookup of input data; the shared relations; and the
   certificate checker. The charter's section 4 was amended to say so.
2. **All failed clauses, not the first: approved.** Every failed clause whose
   prerequisites hold is reported (section 5).
3. **Invalid outranks unverifiable: approved,** with every validity clause that
   depends on a verifiability clause listed and justified (section 5).
4. **The stack limit in the whole-method judgment: approved.** Each family page is to
   say so, and the verdict when the limit is exceeded is to be a clause there, with a
   source.

Ruled earlier: a ruling is a fourth kind of source; tools may import the `Lean`
library; compiler-generated declarations are allowed and listed in
[`ALLOWED.md`](../ALLOWED.md).

**Changes required before the rules of the first slice are written.** The first is
made. The others are not, and for them the sections above describe the library as it
is.

- *Augments: made.* An augment source carries its feature area, its heading and the
  section of the standard it amends. Every heading of the augments document is
  transcribed once, as data, in `Codicil/Augments.lean`, and printed in
  [`generated/augments.md`](generated/augments.md). The build fails when a citation
  names a heading that is not in the table, and when the augments document touches a
  section a family cites and neither a clause of the family cites the amendment nor a
  recorded note says why not.
- *Findings.* A finding is to record its candidate readings as data, each with its
  effect: it accepts something the working choice rejects, rejects something the
  working choice accepts, or changes only the verdict of a rejection.
- *What an outcome rests on* is to be computed from the outcome, not from the
  instruction's shape. A rejection rests on the findings of its failed clauses. An
  acceptance rests only on findings that have an alternative which would reject.
- *One mechanism for open choices.* A clause under a finding is to cite the finding,
  in place of a convention with its own question. Rulings are to be data, each with
  its basis: it follows the text, it follows an observed behaviour, or it is a choice
  where the sources are silent. `RULINGS.md` is to be generated from them.
- *Shared clauses.* A named group of clauses may be shared by several rules, so that
  `constrained. callvirt` does not restate five clauses of `callvirt`.
- *Prefixes.* The treatment of the list of prefixes, its order and repetition, is to
  be stated once, as clauses with sources, for every prefix.
- *Exception entries.* "Associated" is to have one definition.
- *One module for each family,* holding its clauses, shape, rule and examples, with
  the tree generic in the type of clause.
- *Results by named operations* (push, replace the stack, fall through, branch to),
  so that the verification state can gain fields without every rule being edited.
- *Family pages* are to show each clause on one row: the citation, the English line
  and the Lean line.
- *Helper definitions in two forms.* Decision 1 keeps "written twice and proved to
  agree" for every named predicate, table or function that a rule's condition uses.
  Among the worked rules the predicates over the exception table are written so. The
  table `addCell` and the functions `popN`, `popCall`, `volatileAllowed` and
  `constrainedCallvirt?` are each written once so far, and are to be given their
  second form and its proof.
