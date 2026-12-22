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
> result left out), and no proof that the checker agrees with the rule. Four worked
> rule families show the format, one of them for a prefix that changes what its
> instruction requires. **Status: the design was approved by the maintainer on
> 2026-12-20, with changes required before the rules for the first slice of
> instructions are written.** Those changes have now been made, one of them only in
> part, and the maintainer approved them on 2026-12-20. The three conditions that the
> maintainer set for writing those rules are met, and five of six batches of them are
> written ([`process.md`](process.md), section 7). Section 14 gives the decisions and says
> where each change is.

This document says how per-instruction rules are written. The worked rules test
the form on real clauses of the standard; they are not yet the project's reading of
those instructions. Each family of instructions is one module under
`Codicil/Families/`, and the clauses shared by several rules are under
`Codicil/Groups/`. The generated documentation, starting at
[`generated/README.md`](generated/README.md), has one page for each family and for
each group of shared clauses, an index by section of the standard, an index by
finding (a place where the sources are silent, ambiguous or in conflict; section 6),
the headings of the augments document (the .NET runtime project's addendum to
ECMA-335, listed in [`SOURCES.md`](../SOURCES.md)), and every definition the rules
use, including the shared definitions. The list of rulings (decisions of the
maintainer), [`RULINGS.md`](../RULINGS.md), at the root of the repository, is
generated with it. Every family, clause, finding, ruling and cited
section has an identifier that does not depend on the page, such as `leave`,
`callvirt.calls.method`, `F-006`, `R-001` and `III.3.19`; this document names clauses by
these identifiers.
The definitions that decide which rule applies to an instruction with prefixes are
in `Codicil/Instr.lean`.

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
structure ClauseInfo (F : Type) where
  kind : ClauseKind
  /-- A one-line statement of the clause in English. The formal statement is the
  line of the rule that carries the clause; this line is for the reader, and Lean
  does not check that the two agree. -/
  text : String
  /-- Where the clause comes from. Never empty. -/
  sources : List (Source F)
  /-- If the clause states less than its sources do: what is left out, and why. -/
  leftOut : Option String := none
  deriving Repr
```

| Kind | Meaning |
|---|---|
| `requires v` | a condition; `v` is the verdict when it fails |
| `defines` | defines part of the result; cannot fail |
| `allows` | records that something is accepted where the sources are silent; cannot fail |

Each family has its own type of clause identifiers, and so does each group of shared
clauses. `F` is the type of the findings the clauses may cite, so a clause can cite
only a finding that exists.

A source is a place in the texts, or a finding (section 6). A place is in the
standard (partition, section, locator), or under a heading of the augments document
([`SOURCES.md`](../SOURCES.md)), with the section of the standard the text amends
where it amends one. A *convention* (a rule adopted for a whole class of findings;
[`conventions.md`](conventions.md)) and a *ruling* (a decision of the maintainer) are
not sources of their own: a finding names the convention its *working choice* (the
reading the rules use until the question is ruled on) applies, and records the ruling
on it once there is one.

The function from clause identifiers to this data is total, so Lean rejects the
library if a clause has no data, and a theorem, `every_clause_sourced`, states that no
clause has an empty list of sources. This clause table is the one place where the
reading classifies each condition as a matter of validity or of verifiability.

## 3. A rule is a clause tree

From `Codicil/Families/Ldloc.lean`:

```lean
def rule {Ty : Type} (intermediate : Ty → Ty) (locals : List Ty) (localsInit : Bool)
    (indx : Nat) (s : State Ty) : Rule Clause (Succ Ty) shape :=
  .test Clause.range (indx ≤ 65534) <|
  .test Clause.init (localsInit = true) <|
  .bind Clause.index locals[indx]? fun t =>
  .done Clause.result (.fallThrough (s.push (intermediate t)))
```

Read it from the top. There are four kinds of line:

| Line | Meaning |
|---|---|
| `.bind c found fun x => …` | clause `c` holds when `found` yields a value; the lines below may use it as `x` |
| `.test c p` | clause `c` holds when the proposition `p` does |
| `.note c` | clause `c` always holds |
| `.done c result` | clause `c` defines the result |

So the rule above says: indx is at most 65534; the method's localsinit flag is set;
local `indx` exists, with type `t`; and the instruction falls through with the
intermediate type of `t` pushed on the stack.

**What a clause needs is declared, and checked by Lean.** A clause *needs* every
`bind` clause above it: it is checked only when all of them hold, because it may be
stated in terms of what they found. The declaration is the rule's *shape*: the same
lines with the conditions and the result left out.

```lean
def shape : Shape Clause :=
  .test .range <|
  .test .init <|
  .bind .index <|
  .done .result
```

The shape is part of the rule's type, `Rule Clause (Succ Ty) shape`, so a rule whose
lines differ from its declared shape does not compile. The generated documentation
prints, for each clause, the clauses it needs.

Two `bind` lines are always ordered, so the later is recorded as needing the earlier
even when the two are independent, as `stloc.stack` and `stloc.index` are in the rule
for `stloc`. There the only effect is on which failures are reported: on an empty
stack, a missing local is not reported as well. In general, such a need cannot change a verdict without the
case being listed (section 5).

**Successors.** The result gives the state on falling through, if the instruction can
fall through, and the state carried to each branch target. A rule builds it with the
named operations of `Codicil/State.lean` (`State.push`, `State.withStack`,
`Succ.fallThrough`, `Succ.branchTo`, `Succ.fallThroughOr`), so that the state can gain
fields without any rule being edited. `leave` ends
`.done Clause.result (.branchTo target (s.withStack []))`: no fall-through, one
target, empty stack. Merging states at a target belongs to the whole-method judgment.

## 4. What is defined once, for every rule

`Codicil/Tree.lean` defines, by recursion on the lines of any rule:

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

All of this is generic in the type of clause identifiers. `Rule.map` renames a rule's
clauses, and three theorems, `Rule.map_run`, `Rule.map_accepts` and `Rule.map_fails`,
prove that renaming changes neither what a rule accepts nor which clauses fail.
`Codicil/Instr.lean` renames each family's clauses into one type of clause for every
instruction. Its agreement theorems for an instruction with its prefixes
(`step_ok_iff`, `step_fail_iff`, `rejected_iff`, `step_total`, `accepted_unique` and
`accepted_not_failed`) are instances of the six above.

A rule can still be restated in the classical form, premises over a conclusion, and
the restatement proved from `r.Accepts`. No rule in the library carries such a
restatement at present. The lead's earlier rule for `stloc` had one, `accepts_iff`; it
went when that rule was replaced by the rule reconciled from two authors' drafts
([`docs/differences/loads-stores.md`](differences/loads-stores.md)).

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
been *invalid*. Every such pair is therefore listed, with its reason, in a theorem of
its family, `crossVerdict`, which states that the family's shape has exactly the
pairs listed. The family's page prints the pairs, with the reason that the theorem's
doc comment gives. No rule has such a pair at present. A condition of validity on T, the type
an address points to, could need the verifiability clause that the address is a managed
pointer, since only then is there a T. The rules for `ldind` and `stind` avoid the pair: each
states the condition first, for every T that the address points to. For a `native int` address
there is none, and the condition holds.

## 6. Conventions and findings

A *finding* is a place where the sources are silent, ambiguous or in conflict. It is
data in the library, with a *working choice*: the reading the rules use until the
question is ruled on. It also gives every other reading the sources allow, each with
its effect: the reading accepts something the working choice rejects, rejects
something the working choice accepts, changes only the verdict of a rejection, or has
an effect that is not established. A ruling, once made, is recorded in the finding it rules on, with what it rests on: the
text, an observed behaviour, or a choice where the sources are silent.

**An effect that is not established.** The fourth effect is for a reading whose effect
on a verdict has not been worked out, or is none for the rules written so far. F-015
and F-016 have such a reading: they are about misprinted references in the augments
document, in passages that no rule written so far reads. F-032 has two: they have been
worked out for the loads and stores, and change nothing there. No clause may cite a finding
that has such a reading. When a rule first needs the finding, the effect is worked
out in the same batch, and until it is the build fails
(`cited_findings_have_established_effects`). The other reading of F-026 keeps the
effect "accepts more": it would accept two different prefixes on one instruction,
although none of the instructions written so far may carry two different prefixes
even then, and its text says so.

**Working choices are carried by clauses.** A clause whose statement depends on a
finding cites the finding among its sources. A choice to reject is a `requires`
clause: `prefixes.once.volatile` makes a repeated `volatile.` prefix invalid, and cites
F-003, whose working choice applies convention C-2. A choice to accept may be carried
by a `requires` clause that states less than its sources do: `callvirt.this` cites
F-018, whose working choice is that the rule has no condition about value types. A choice to accept can
also be an `allows` clause, which always holds; no worked rule has one at present. The
index by finding lists, for each finding, the clauses that cite it. A finding that no
clause cites yet says why.

**When a clause cites a finding of the shared definitions.** The rules for the loads
and stores use the shared definitions on types, and those definitions rest on findings of
their own. Three rules say which of them a clause cites.

1. A clause cites the finding when some reading of it changes what the clause does: whether
   its condition holds, or, for a clause that defines the result, the type pushed. The input
   on which it does so must be one that a valid program can supply, or one whose validity the
   sources do not settle. In the second case the finding says so. F-031 is such a case: its
   other reading matters only if a generic parameter may be constrained to a type such as
   `unsigned int32`. A reading that only gives another name to the type pushed, which no load
   or store tells from the first, does not count: F-042 is not cited.
2. A finding no reading of which does that is not cited. The finding says why, in a sentence
   that a reader can check. If a rule uses the definition that the finding is about, each of
   its readings that has the fourth effect says what has been worked out for that rule.
3. A cited finding has no reading with the fourth effect. A reading of it may differ from the
   working choice only on inputs that no valid program supplies. Its effect is then what it
   does on those inputs, and its text says that no valid program supplies them. The first
   other reading of F-045 is the case. A reading may also accept some code that the working
   choice rejects and reject some that it accepts. Its effect is then "rejects something the
   working choice accepts", so that an acceptance rests on it, and its text says both. F-051
   has such a reading. So has F-011. Its other readings accept a store that the working
   choice rejects only if a generic parameter may be constrained to an unmanaged pointer
   type, or to a managed pointer to one, which is not settled, or if a type is declared to
   implement such a type as an interface, and no interface is such a type.

**An outcome reports the open choices it rests on.** `Result.restsOn`, in
`Codicil/Tree.lean`, is computed from the outcome. A rejection rests on the findings
that its failed clauses cite. An acceptance rests only on those findings, among the
ones its rule's clauses cite, that have a reading which would reject. `Result.basis`
gives the weakest ground among them: the text, a ruling, or a working choice. An
accepted `ldloc` rests on no finding. An accepted `stloc` rests on nine. Two are findings
of the loads and stores, F-021 and F-111. Under one reading of F-021, "match" is narrower
than verifier-assignable-to, and some stores the rule accepts are invalid. Under one reading
of F-111, a managed pointer may not be copied into a local variable. The other seven are
findings of the shared definitions that the clause on verifier-assignable-to cites: F-011,
F-037, F-044, F-045, F-047, F-049 and F-051. Each has a reading that rejects some store the
rule accepts. An accepted `leave` rests on F-020, F-066, F-005, F-077 and F-217. An
accepted `volatile. ldind.i4` rests on five. F-027 is there for the same kind of reason as for
`stloc`. F-011, F-037 and F-122 are about how types are read, and F-145 is about a pointer past
the end of an object or an array. Each has a reading that rejects some code that the working
choice accepts. What an acceptance rests on is computed clause by clause, so these findings are
reported for every accepted `ldind`, also where no other reading of them would reject the one at
hand. The other findings its clauses cite, such as F-002, F-003 and F-022, have no reading that
would reject anything the rule accepts. A rejection of `ldloc` for
want of `localsinit` rests on F-006.
The examples of each family, and those for instructions with prefixes, check such
cases.

The list for an acceptance is still made from the clauses of the instruction's rule,
so it can report too much: an accepted `leave` whose source is in no handler lists
F-020, which is about a `leave` within a handler. It lists F-005 as well, whose
readings differ only on an exception table that §I.12.4.2.7 forbids; the rule does
not check the table against that subclause.

The theorem `findings_cited_or_pending` keeps the clauses and the findings in step:
every finding is cited by a clause or says why none cites it yet, and none does both.
A clause cannot rest on a convention except through a finding, since a convention is
not a kind of source.

Findings are grouped into classes by the kind of question they raise, and are handled
by class. [`conventions.md`](conventions.md) gives the
conventions for three classes. They are working conventions, in force, and
not rulings. Their text is `Convention.statement` in `Codicil/Source.lean`.

## 7. Named predicates, functions and tables

Much of the reading sits in what the conditions mention: `binaryTable` is Table III.2,
`LeaveSource2` is a rule of §I.12.4.2.8.2.8. Each family page prints, for each clause,
the Lean line that states it, and then the rule as written and the definitions it uses,
found by following the rule's own references. Each group page lists the definitions
its lines use. [`generated/definitions.md`](generated/definitions.md) prints each of
these definitions as it is written. Among them are the definitions in
`Codicil/Instr.lean` that give the conditions of the prefix lines; the page of the
prefix group lists them. A *shared definition*, such as `binaryTable`, is also recorded
with the places in the sources it is written from, and the same page lists those
places. A shared definition may also record the findings its statement depends on,
what a failure of the condition makes the code, and what it leaves out. The
definitions of the types, the type relations, the merge and exception handling, which
two blind authors drafted, are recorded in this way. The rules for the loads and stores
use those on the types and the type relations. The rules for the numeric instructions use
those on the types. The rules for the instructions on objects and addresses use those on the
types and the type relations. The rules for the branches and the other transfers of control use
those on exception handling, and `ret` uses those on the types and the type relations. No rule yet
uses the merge.
A declaration added to them afterwards, to carry out a decision of the maintainer, is
recorded as written by one author, and its entry on the definitions page says so.

Each predicate over the exception table is written twice, as a proposition and as a
function to `Bool`, with a proof that the two agree. So are the five operand type tables in
`Codicil/Tables/Numeric.lean`: for Table III.2, the relation `BinaryTable`, row by row as
printed, and the function `binaryTable`, box by box. So are the reading of Tables III.2 and
III.4 for one instruction (`BinaryFor` and `binaryFor`, `CompareFor` and `compareFor`), the
kind of a type, which says which row and column it takes (`KindOf` and `kindOf`), the reading
of the stack (`PopsN` and `popN`, `PopsCall` and `popCall`), and the predicates of
`ldind` and of the rules for calls. The type relations will be delivered in the same
way.

## 8. Prefixes

An instruction and its prefixes are one instruction (§III.1.7.1), so a rule's subject
is the list of prefixes together with the operation.

What the standard asks of the list of prefixes is stated once, in
`Codicil/Groups/Prefixes.lean`, as clauses with sources: each prefix stands on an
instruction it may precede (`prefixes.permitted.volatile`,
`prefixes.permitted.constrained`), no prefix is repeated (`prefixes.once.volatile`,
`prefixes.once.constrained`), and two different prefixes stand together only where the
standard says they can be combined, in an order it allows (`prefixes.together`). The
rule for a prefixed instruction, in `Codicil/Instr.lean`, begins with these lines.

On the order of prefixes the standard says one thing: `unaligned.` and `volatile.` can
be combined in either order (§III.2.6). No line reads the order in which prefixes
stand. Each reads only how often a prefix appears, and the line for two different
prefixes asks whether the standard says that the two can be combined. It does not say
so of `volatile.` and `constrained.`, the two prefixes written, so no question of order
arises yet.
Finding F-026 records what the standard leaves unsaid about other pairs and their
order.

There are two kinds of prefix, and one of each is worked.

**A prefix that leaves the instruction as it is: `volatile.`** It adds lines in front
of that instruction's rule: a condition on what follows it, a condition that it
appears only once, and a note, `prefixes.transparent`, that the instruction is
otherwise unchanged. The second condition makes a repeated prefix invalid; it cites
F-003, whose working choice applies convention C-2.

**A prefix that changes what the instruction requires: `constrained.`** The prefixed
instruction has a rule of its own, with its own clauses and five that it shares with
`callvirt`. It is not the rule for `callvirt` with lines added, because the two ask
different things of the same stack:

| | `callvirt method` | `constrained. thisType callvirt method` |
|---|---|---|
| the item under the arguments | obj | ptr |
| what it must be | of a type verifier-assignable-to the method's `this` type | a managed pointer to thisType |
| the further condition | none | boxed thisType is verifier-assignable-to the type the method belongs to |

From `Codicil/Families/Constrained.lean`:

```lean
  .test Clause.this (VerifierAssignableTo (boxed thisType) m.owner) <|
  .bind Clause.stack (popCall m.params.length s.stack) fun (ptr, args, rest) =>
  argsLine Clause.calls VerifierAssignableTo args m.params <|
  .bind Clause.ptrByref (pointee ptr) fun pointedTo =>
  .test Clause.ptrType (pointedTo = thisType) <|
```

In this excerpt, each condition stands below only the `bind` lines whose values it
reads. The condition on boxed thisType reads neither the stack nor ptr, so it comes
first in this excerpt, and its failure is reported whatever the stack holds.
`argsLine` places the clause on the arguments, which is written once in
`Codicil/Groups/Calls.lean` and used by `callvirt` as well.

The examples use one method, with the same two items on top of the stack: a managed
pointer to a value type, under an `int32`. There, `callvirt` is rejected as
unverifiable by `callvirt.this`, and `constrained. callvirt` is accepted.

Which operation a prefix may stand on, and how prefixes combine, are ordinary clauses
of the prefix lines: `prefixes.permitted.constrained` requires that the instruction be
a `callvirt`, and fails for `constrained. ldloc.0`; `prefixes.once.constrained` fails for a
doubled prefix; and `prefixes.together` fails, with `prefixes.permitted.volatile`, for
`constrained. volatile. callvirt`. The examples in `Codicil/Instr.lean` check each of
these, and that `volatile. constrained. callvirt` gives the same result.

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
`ldloc.range`, and holds trivially of the short forms. A condition that exists only
in the bytes is the decoder's and is out of scope: that `ldloc.s` cannot express an
index above 255, or that the instruction block ends on a complete instruction
(§III.1.7.1). The decoded form does not record which encoding was used. If a rule is
found to depend on the encoding, the operation will gain a field for it.

## 10. What is checked mechanically

As theorems, checked whenever the library is built:

- in each family's module:
  - `eachClauseOnce`: every clause of the family stands on exactly one line of its
    rule;
  - `noStrayClause`: every line carries a clause of the family;
  - `sourced`: every clause of the family has a source;
  - `wellKinded`: `bind` and `test` lines carry conditions, `note` lines and the last
    line carry clauses that cannot fail, and the last line defines the result;
  - `findingsCited`: every finding of the family is cited by a clause or says why
    none cites it;
  - `crossVerdict` (section 5);
- in `Codicil/Registry.lean`, across the library:
  - the lists of clauses and of findings hold every identifier there is
    (`every_clause_listed`, `every_finding_listed`), except four identifiers of `call`
    that name no clause; so the checks below, which run over those lists, are about
    every clause and every finding;
  - family names are distinct (`family_names_distinct`);
  - every clause stands on a line of some family's rule or is one of the clauses of
    the prefix lines (`every_clause_has_a_line`);
  - every clause of the prefix lines stands on one of them
    (`every_prefix_clause_has_a_line`);
  - with the prefix lines in front, any rule is well kinded exactly when it is
    without them (`prefix_lines_well_kinded`);
  - every clause has a source (`every_clause_sourced`);
  - finding numbers are distinct;
  - every finding gives another reading (`findings_have_readings`);
  - every finding is cited or says why not (`findings_cited_or_pending`, section 6),
    where a finding is looked for among the clauses that can cite it, and
    `citers_complete` proves that no citing clause is left out; the reason given is
    not empty (`pending_reasons_given`);
  - every place in the augments document that a finding is about is in the table of
    headings (`finding_places_known`);
  - no clause cites a finding that has a reading whose effect is not established
    (`cited_findings_have_established_effects`, section 6);
  - the rulings are well formed: no two share a number
    (`ruling_numbers_distinct`), each chooses a reading its finding lists
    (`rulings_choose_a_reading`), and a ruling names an observation only if it follows
    one (`observed_rulings_name_the_observation`);
  - every list of open points names a family;
  - no amendment of the augments document is overlooked (`no_augment_overlooked`,
    with `augment_notes_needed` and `augment_places_known`; section 14). Where a note
    stands in place of a citation, the check is that the note exists and gives a
    reason (`augment_note_reasons_given`); whether the reason is a good one is for a
    reader.

  A check about every clause is proved for each family from the theorems of the
  family's own module, and the whole follows from the parts; a check about everything
  that cites the sources is proved for each family, group and definition in turn.
  None evaluates one list of every clause;
- in `Codicil/Augments.lean`: the table of headings has 76 entries, in the order of
  their lines, and each misprint of the augments document is recorded by one test.
  That the table's entries are the document's headings, each with the sections the
  text under it amends, is checked by reading the two side by side, not by Lean;
- the six theorems listed in section 4, and the three about renaming.

By Lean's type checker: every rule has exactly its declared shape.

By `scripts/docs.sh`: the Lean line that states each clause, and the source text of
each rule and of each shared definition, can be found and printed; the generator fails
if it cannot. It also fails if a validity clause needs a verifiability clause and the
family's `crossVerdict` theorem gives no reason.

By `scripts/audit.sh`: `#print axioms` on every theorem; no disallowed construct; no
library file left unimported; each compiler-generated declaration is confirmed by
the absence of a source position and by the link Lean reports to the declaration it
was generated for, not by its name alone.

Both scripts were run against deliberately broken versions of the library; the
results are reported with each delivery.

## 11. What the examples show

Each family's module ends with examples that run the checker on a toy type system,
or, for `leave`, on small exception tables, with each example checked by Lean's
kernel. The examples in `Codicil/Instr.lean` do the same for instructions with
prefixes. The examples show that the checker computes and what its answers look like.
They are **tested, not proved** to be right: a passing example shows only that the
checker agrees with what the example's author expected.

## 12. Cost, and what an author writes

| | First version | This version |
|---|---|---|
| Written per instruction | clause table; success rule; one failure rule per condition; checker; agreement proofs | clause table; shape; rule; a `Family` record; the checks on its form |
| Lines per instruction, beyond the clause table | about 225, of which about 135 are proofs | about 15 for the shape and the rule, none of them proofs; the checks on its form are one line each, proved by `decide` |
| Written once | — | `Codicil/Tree.lean`, about 410 lines, proofs included |
| A clause's needs | repeated by hand in each failure rule | declared once, in the shape |

Two *blind authors* draft the rules independently, without seeing each other's drafts
([`CHARTER.md`](../CHARTER.md), section 5; [`process.md`](process.md) gives the
procedure). **Each writes**, for each family: its findings, the clause table entries
(kind, verdict, statement, sources), the shape, the rule, the `Family` record, the
checks on its form, and examples; and, where a condition needs one, a new predicate or
table, written twice with a proof that the two forms agree. No failure rules, and no
proof that the checker agrees with a rule.

## 13. Limits of the worked rules

- **Placeholder types.** The worked rules take the verification types and the type
  relations as a parameter. The definitions of both now exist, under `Codicil/Types/`,
  drafted by two blind authors and reconciled, and the worked rules do not use them
  yet. The rule for `leave` is no longer a worked rule: it is reconciled from two authors'
  drafts, and uses the definitions under `Codicil/Exceptions/`.
- **`call` is partial.** It covers the "typical use" of §III.3.19, items (a) to (e).
  Constructors, `tail.`, the restriction on calling a non-final virtual method, and
  calls to virtual static methods, which the augments document adds, are not
  covered. Nor is the sentence "If the target method is global (defined
  outside of any type), then the method shall be static": the description of a method
  that the rules read does not say whether it is global.
- **`call` and `callvirt` state no type condition of validity.** Their Correctness
  paragraphs ask for arguments of the correct type in general words. The rules state
  only the verifiability conditions; finding F-001 records why, and the other reading.
  The rule for `ldind`, which is reconciled and no longer a worked rule, likewise states no
  condition of validity for "in a manner consistent with the type of the pointer". Finding
  F-027 records the question and the other readings, and the clauses `ldind.reference` and
  `ldind.assignable` cite it. `ldind` also has no clause for the alignment of the address, which
  the state does not record.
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
  `this` argument. [`shared-conditions.md`](shared-conditions.md) lists what the state
  must carry besides the stack.
- **Controlled-mutability managed pointers.** §III.1.8.1.2.2 allows them only in
  certain operand positions. The placeholder types do not tell such a pointer from
  another managed pointer, so the rules for `call`, `callvirt` and
  `constrained. callvirt` state no such condition.
- **`leave` within a filter or handler.** The rule follows §I.12.4.2.8.2.8 alone, and
  accepts a `leave` within a filter, a fault handler or a finally handler when its
  target is within the same region. The descriptions of `endfilter` and `endfinally`
  call such a `leave` not valid (finding F-020).
- **`maxstack`** is to be checked in the whole-method judgment (§III.1.7.4), as
  approved in section 14. Each family page says so. That judgment is not written yet.
- **Two prefixes only**, `volatile.` and `constrained.` (section 8).
- **`constrained.` covers the `callvirt` form only.** The augments document also
  allows the prefix on `call` and `ldftn`, for a virtual static method of an
  interface. Those forms are not written. Until they are, the worked rules reject
  `constrained. call`, which is wrong for such a method, and `constrained. ldftn`
  cannot be written at all, since `ldftn` is not among the worked instructions. The
  clause `prefixes.permitted.constrained` cites the augment and records, as data, what
  it leaves out and why; the generated page prints it beside the clause.
- **"A managed pointer to thisType" is tested as equality of types.** With the
  placeholder types, `constrained.ptrType` asks that the type ptr points to be the
  same type as thisType; finding F-024 records the question. Whether §III.2.1 means
  identity of types, identity of verification types, or the standard's
  pointer-element-compatible-with relation is to be settled when the type definitions
  are written.
- **The blind authors see one worked family, `ldloc`.** Every worked instruction is in
  the first slice of instructions to be drafted. The two authors are given the format
  as `authoring/FORMAT.md` states it, the conventions in force and the `ldloc` family,
  which is marked as not blind-authored. They are not given the other worked
  families, the groups of shared clauses, the predicates and tables those use, their
  examples or the findings they state. For each of those families the worked rule is a
  third draft when the two authors' drafts are reconciled, with the caveat that its
  author is also the reconciler; a difference from it is recorded like any other.

Each family page also lists the open points against its rule.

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
   source. Each family page now says so. There is no clause for the limit yet: the
   judgments on a whole method are not written.

Ruled earlier: a ruling is a fourth kind of source; tools may import the `Lean`
library; compiler-generated declarations are allowed and listed in
[`ALLOWED.md`](../ALLOWED.md). The change *One mechanism for open choices* below
departs from the first of these: a ruling is recorded in the finding it rules on, and
is not a kind of source.

**Changes required before the rules of the first slice are written.** They have been
made, except the last, *Helper definitions in two forms*, which is made in part. The
maintainer approved them, as they stand, on 2026-12-20, and decided on the same day
that the writing of the rules of the first slice may start once three conditions are
met ([`process.md`](process.md), section 7). The sections above describe the library
with them made.

- *Augments: made.* An augment source carries its feature area, its heading and the
  section of the standard it amends. Every heading of the augments document is
  transcribed once, as data, in `Codicil/Augments.lean`, and printed in
  [`generated/augments.md`](generated/augments.md). The build fails when a citation
  names a heading that is not in the table, and when the augments document touches a
  section that a family, a group of shared clauses or a shared definition cites, and
  neither does it cite the amendment nor does a recorded note say why not. The
  misprints of the augments document are data in the same file.
- *Findings: made.* A finding records its other readings as data
  (`Alternative` in `Codicil/Source.lean`), each with its effect (`Effect`): it accepts
  something the working choice rejects, rejects something the working choice accepts,
  changes only the verdict of a rejection, or has an effect that is not established.
  `findings_have_readings` checks that every finding gives at least one, and
  `cited_findings_have_established_effects` that no clause cites a finding whose
  effect is not established.
- *What an outcome rests on: made.* It is computed from the outcome, by
  `Result.restsOn` in `Codicil/Tree.lean` (section 6). A rejection rests on the
  findings of its failed clauses. An acceptance rests only on findings that have an
  alternative which would reject (`Finding.couldReject`).
- *One mechanism for open choices: made.* A clause under a finding cites the finding;
  a source is a place or a finding, and the finding names the convention its working
  choice applies. Rulings are data, recorded in the finding they rule on, each with
  its basis (`RulingBasis`): it follows the text, it follows an observed behaviour,
  or it is a choice where the sources are silent. The list of rulings is generated
  from them, as [`RULINGS.md`](../RULINGS.md) at the root of the repository.
- *Shared clauses: made.* A named group of clauses may be shared by several rules.
  `Codicil/Groups/Calls.lean` holds five clauses that `callvirt` and
  `constrained. callvirt` both use, so the latter does not restate them; `call` uses
  one of them. `WithGroup`, in `Codicil/Source.lean`, gives a finding of a group one
  identifier whichever family cites it.
  [`shared-conditions.md`](shared-conditions.md) lists the conditions of the standard
  that bear on every instruction or on a class of instructions, and says where each
  will be written.
- *Prefixes: made.* The treatment of the list of prefixes is stated once, as clauses
  with sources, in `Codicil/Groups/Prefixes.lean`, for the two prefixes written: which
  instruction each may precede, that none is repeated, and which two may stand
  together, in an order the standard allows (section 8). No line reads the order in
  which prefixes stand: the standard does not say that `volatile.` and `constrained.`
  can be combined, so the rules reject the two together, in either order, and no
  question of order arises.
- *Exception entries: made.* "Associated" is defined once, in
  `Codicil/Exceptions/Regions.lean`, from the two sides: `Block.associatedProtected`, the
  protected block of a handler, and `AssociatedCatchOrFiltered`, the handlers of a protected
  block. Both read the protected region of the handler's entry. Each of the two rules for `leave`
  in which the word appears uses one of them.
- *One module for each family: made.* Each module under `Codicil/Families/` holds its
  findings, clauses, shape, rule and examples, and the tree is generic in the type of
  clause. Each family proves the checks on its own form. The checks across the
  library in `Codicil/Registry.lean` are proved from those, part by part, so that
  none evaluates one list of every clause (section 10). In one run with 800
  synthetic clauses in 40 families, each family's module built in 1 to 4 seconds and
  the module of checks across them in about 4 seconds, with no limit of Lean raised.
  Before this change, three of those checks evaluated one list of every clause: on
  the same 800 clauses they failed at Lean's default recursion limit, and took about
  two minutes with the limit raised.
- *Results by named operations: made* (push, replace the stack, fall through, branch
  to), in `Codicil/State.lean` (section 3), so that the verification state can gain
  fields without every rule being edited. [`shared-conditions.md`](shared-conditions.md)
  lists what the state must carry besides the stack.
- *Family pages: made.* Each clause is shown on one row: its line kind, its kind, what
  it needs, the English line, the citation, what it rests on and the Lean line. After
  the table, each page says where the stack limit is checked, prints the rule as
  written, links to the definitions the rule uses, and, where it applies, gives each
  validity clause that needs a verifiability clause, with the reason (section 7).
- *Helper definitions in two forms: made in part.* Decision 1 keeps "written twice and
  proved to agree" for every named predicate, table or function that a rule's
  condition uses and that is more than a lookup of input data. The operand type tables and the functions `popN` and `popCall` now have
  their second form and its proof (section 7). `volatileAllowed` and
  `constrainedCallvirt?` are replaced by `Op.volatileMayPrecede`,
  `Op.constrainedMayPrecede` and `Instr.base`, in `Codicil/Instr.lean`, which are each
  written once. So are, among others, `thisCount` and
  `arity` in the rule for `call`, and `Fits`, on the offset of a branch, which the rule for
  `leave` uses too. The library does not record whether each of these is more than a lookup
  of input data.
