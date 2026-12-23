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
> result left out), and no proof that the checker agrees with the rule. The format was
> first shown on worked rules, each by one author. Rules reconciled from the drafts of two
> authors have since replaced them all. **Status: the design was approved by the maintainer on
> 2026-12-20, with changes required before the rules for the first slice of
> instructions are written.** Those changes have now been made, one of them only in
> part, and the maintainer approved them on 2026-12-20. The three conditions that the
> maintainer set for writing those rules are met, and all six batches of them are
> written ([`process.md`](process.md), section 7). Section 14 gives the decisions and says
> where each change is.

This document says how per-instruction rules are written. The form was first tested on
worked rules, which one author wrote from real clauses of the standard and which have since
been replaced. Each family of instructions is one module under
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
What the standard asks of the prefixes on an instruction is one rule on the list of them, in
`Codicil/Groups/Prefixes.lean`. `Codicil/Instr.lean` puts its lines in front of an instruction's
rule (section 8).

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
def rule (rd : Reading) (locals : List Ty) (localsInit : Bool) (indx : Nat) (s : State Ty) :
    Rule Clause (Succ Ty) shape :=
  .test Clause.range (indx ≤ 65534) <|
  .test Clause.init (localsInit = true) <|
  .bind Clause.index locals[indx]? fun t =>
  .done Clause.result (.fallThrough (s.push (intermediateIn rd t)))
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
target, empty stack. Merging states at a target belongs to the judgment on control flow in a whole
method.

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
checked, and the verdict can be *unverifiable* although the instruction is also
*invalid*. Every such pair is therefore listed, with its reason, in a theorem of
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
document, in passages that no rule written so far reads. F-042 has one: it has been
worked out for the rules written so far, and changes only the name of a type. No clause may cite a finding
that has such a reading. When a rule first needs the finding, the effect is worked
out in the same batch, and until it is the build fails
(`cited_findings_have_established_effects`).

**Working choices are carried by clauses.** A clause whose statement depends on a
finding cites the finding among its sources. A choice to reject is a `requires`
clause: `prefixes.once.volatile` makes a repeated `volatile.` prefix invalid, and cites
F-003, whose working choice applies convention C-2. A choice to accept may be carried
by a `requires` clause that states less than its sources do: `call.argument0` cites
F-269, whose working choice is that the condition does not bind a managed pointer to a value type. A
choice to accept can also be an `allows` clause, which always holds: `callvirt.nonVirtual` says that the
method need not be virtual, and cites F-019 and F-018. The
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
accepted `ldloc` rests on four findings. Under one reading of F-114 the localsinit flag does
not initialize a local variable of value type. Under one reading of F-302 the short form may
not name the first four slots. F-011 and F-037 are findings of the shared definitions on which
the type pushed depends. An accepted `stloc` rests on ten. Three are findings
of the loads and stores: F-302, F-021 and F-111. Under one reading of F-021, "match" is narrower
than verifier-assignable-to, and some stores the rule accepts are invalid. Under one reading
of F-111, a managed pointer may not be copied into a local variable. The other seven are
findings of the shared definitions that the clause on verifier-assignable-to cites: F-011,
F-037, F-044, F-045, F-047, F-049 and F-051. Each has a reading that rejects some store the
rule accepts. An accepted `leave` rests on F-020, F-066, F-005, F-077 and F-217. An
accepted `volatile. ldind.i4` rests on eight. Three are findings on the prefixes: F-012, whether
the diagram of `volatile.` is a condition, and F-265 and F-266, which are about `unaligned.`. The clause
that says that these prefixes change nothing cites all three. Of the other five, F-027 is there for the same kind of reason as for
`stloc`. F-011, F-037 and F-122 are about how types are read, and F-145 is about a pointer past
the end of an object or an array. Each has a reading that rejects some code that the working
choice accepts. What an acceptance rests on is computed clause by clause, so these findings are
reported for every accepted `ldind`, also where no other reading of them would reject the one at
hand. The other findings its clauses cite, such as F-002, F-003 and F-022, have no reading that
would reject anything the rule accepts. A rejection of `ldloc` for
want of `localsinit` rests on F-006, F-114 and F-301.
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
`Codicil/Groups/Prefixes.lean` that give the conditions of the prefix lines; the page of the
prefix group lists them. A *shared definition*, such as `binaryTable`, is also recorded
with the places in the sources it is written from, and the same page lists those
places. A shared definition may also record the findings its statement depends on,
what a failure of the condition makes the code, and what it leaves out. The
definitions of the types, the type relations, the merge and exception handling, which
two blind authors drafted, are recorded in this way. The rules for the loads and stores
use those on the types and the type relations. The rules for the numeric instructions use
those on the types. The rules for the instructions on objects and addresses use those on the
types and the type relations, and so do those for `call` and `callvirt`. The rules for the branches
and the other transfers of control use those on exception handling, and `ret` uses those on the types
and the type relations. The rules for `call` and `callvirt` use those on exception handling too, for a
call after `tail.`. No rule of an instruction uses the merge. The judgment on control flow in a whole
method (`Codicil/Method/Flow.lean`) uses it, with the definitions on exception handling.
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
`Codicil/Groups/Prefixes.lean`, as clauses with sources. It is a rule on the list, for the six
prefixes of the first slice: `constrained.`, `no.`, `readonly.`, `tail.`, `unaligned.` and
`volatile.`. Its clauses say that:

- each prefix stands on an instruction it may precede (`prefixes.permitted.volatile`, and so for each);
- no prefix is repeated (`prefixes.once.volatile`, and so for each);
- two different prefixes stand together only where the standard says they can be combined
  (`prefixes.together`);
- the operands are right: `constrained.` names a type (`prefixes.thisType`), and the flags of `no.`
  (`prefixes.flags`) and the alignment (`prefixes.alignment`) are ones that the standard defines;
- `no.` is never verifiable (`prefixes.noVerifiable`);
- `no.`, `unaligned.` and `volatile.` change nothing in what the instruction asks of the stack or leaves on it
  (`prefixes.transparent`, a note).

The function `Prefixes.lines` puts these lines in front of any rule. Their shape is the same
whatever prefixes are present: the line of a prefix that is absent holds trivially. With no prefix
the lines ask nothing, which is proved (`lines_nil`). The rule for a prefixed instruction, in
`Codicil/Instr.lean`, begins with these lines.

On the order of prefixes the standard says one thing: `unaligned.` and `volatile.` can
be combined in either order (§III.2.6). The conditions on repetition and combination
impose no order. It is proved that the lines on repetition and combination allow the empty list, one prefix, and
those two in either order, and nothing else (`arranged_iff`). Finding F-026 records what the
standard leaves unsaid about other pairs and their order. The record described below does read the order in one
case: if `constrained.` is repeated, which is invalid, the record takes the first.

There are two kinds of prefix.

**A prefix that changes nothing in what the instruction asks of the stack or leaves on it: `volatile.`, `unaligned.`
and `no.`** It adds its
conditions in front of the instruction's rule, and the rule itself does not know of it.

**A prefix that changes what the instruction requires or gives: `constrained.`, `tail.` and
`readonly.`** The rule on the list gives a record of these (`Prefixes.Prefixed`), and the rules for
`call` and `callvirt` take the record as an input. For `constrained.` the record says whether the
prefix is there and, apart from that, which type its operand names. If the operand names no type, the
instruction is invalid, and a condition that asks only for the prefix is still tested. A condition that
depends on a prefix is an ordinary clause of the call, and holds trivially without the prefix. So
`constrained. callvirt` has no rule of its own, although it asks something else of the same stack:

| | `callvirt method` | `constrained. thisType callvirt method` |
|---|---|---|
| the item under the arguments | obj | ptr |
| what it must be | of a type verifier-assignable-to the method's `this` type | a managed pointer to thisType |
| the further condition | none | boxed thisType is verifier-assignable-to the type the method belongs to |

Where thisType is a reference type, the type itself takes the place of its boxed form. Where the
signature gives an explicit type for `this`, that type takes the place of the class.

From `Codicil/Families/Callvirt.lean`:

```lean
  .test Clause.subclass (∀ t ∈ pre.thisType, ∀ u ∈ comparedWith m.val, boxable t = true →
    VerifierIn p rd (compared nullable m.val.owner t) u) <|
  stackLines Clause.calls p rd pre m.val s.stack argumentIsUninitThis (d m).shared fun q =>
  .test Clause.notUninit (thisIsUninitThis = false) <|
  .test Clause.pointer
    (pre.constrained.isSome = true → ∀ a ∈ q.this, (points a).isSome = true) <|
  .test Clause.pointsTo (∀ t ∈ pre.thisType, ∀ v ∈ q.this.bind points,
    verificationIn rd v = verificationIn rd t) <|
```

In this excerpt, each condition stands below only the `bind` lines whose values it
reads. The condition on boxed thisType does not read the stack, so it comes
first, and its failure is reported whatever the stack holds.
`stackLines` places the shared clauses that find the values and test them. They are written once in
`Codicil/Groups/Calls.lean` and used by `call` as well.

The examples of `callvirt` in `Codicil/Instr/Examples/Prefixes.lean` call one method, with the same two items on
the stack: a managed pointer to a value type, under an `int32`. There `callvirt` alone is invalid, by
`callvirt.calls.thisCorrect`, and `constrained. callvirt` is accepted. The examples of that module also check that
`prefixes.permitted.constrained` fails for `constrained. ldloc.0`, that
`prefixes.once.constrained` fails for a doubled prefix, that `prefixes.together` fails, with
`prefixes.permitted.volatile`, for `constrained. volatile. callvirt`, and that the other order of these two gives the
same result.

`Codicil/Instr.lean` states the rule for a prefixed instruction once, for the 57 families of the first
slice. It takes what is fixed for the method from one record, and the facts about the instruction,
such as that a value is an uninitialized `this`, from another. It computes none of those facts. The
decisions of the relations on types that a rule tests are an input too. `Codicil/Instr/Decide.lean`
tries to find them, with the procedure of `Codicil/Types/Decide.lean`. Where that procedure does not
settle a judgment, the judgment is given back, which is not a refusal of the instruction. The examples in
`Codicil/Instr/Examples/` run every family through this rule. They are a test, and not a proof, that each
family's rule is given its own arguments: Lean checks only the types of those arguments. To see what the
examples notice, 928 changes were made one at a time and undone, in one run over all of them, when the rule was
first stated over the whole slice and with the examples of that time: two arguments of one type exchanged, a field of one of the two records put in place of another
of its type, an argument replaced by a fixed or a shifted value. An example noticed 866, and Lean refused 49 for
their types. The other 13 cannot be noticed by any example. Twelve exchange two marks for an uninitialized `this`
that a rule reads alike, in one condition: the marks on the two operands of `add`, `sub`, `mul`, `and`, `or`,
`xor`, `shl`, `ceq`, `beq` and `bne.un`, those on the value and the address of `stind`, and those on the value and
the array of `stelem`. One gives `conv` another reading, on which the types that its forms name do not depend. The
changes were made in three definitions of `Codicil/Instr.lean`: `opRule`, which gives each family's rule its
arguments, and `Method.site` and `Method.caller`, which put together what a branch and a call read. They were not
made in `OpDecisions`, the type of the decisions that each rule takes, nor in `Op.follower`, the name of each
operation's family for the lines on the prefixes.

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
    (`every_clause_listed`, `every_finding_listed`); so the checks below, which run over those lists, are about
    every clause and every finding;
  - family names are distinct (`family_names_distinct`);
  - every clause stands on a line of some family's rule or is one of the clauses of
    the prefix lines (`every_clause_has_a_line`);
  - the same three checks hold of the clauses of the library, which are those of the instructions
    and those of the two judgments on a whole method (`every_library_clause_listed`,
    `every_library_clause_has_a_line`,
    `every_library_clause_sourced`);
  - every clause of the rule on the list of prefixes stands on a line of that rule
    (`every_prefix_clause_has_a_line`);
  - with the prefix lines in front, any rule is well kinded exactly when it is
    without them (`prefix_lines_well_kinded`);
  - every clause has a source (`every_clause_sourced`);
  - finding numbers are distinct;
  - every finding gives another reading (`findings_have_readings`);
  - every finding is cited or says why not (`findings_cited_or_pending`, section 6),
    where a finding is looked for among the clauses that can cite it, those of the two judgments on
    a whole method included, and `citers_complete` proves that no citing clause
    is left out; the reason given is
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
  that cites the sources is proved for each family, group and definition, and for each judgment on a
  whole method, in turn.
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

Each family's module ends with examples that run the checker, each checked by Lean's
kernel. They use the library's own
types, or small exception tables. The examples in `Codicil/Instr/Examples/` do the same for
instructions with their prefixes. The examples show that the checker computes and what its answers look like.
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

## 13. Limits of the rules

This section lists what the rules leave out or leave open. The
points below are about the rules for the calls and the prefixes, unless they say otherwise.

- **A wrong argument.** The rules for `call` and `callvirt` make an argument of the wrong type
  invalid, with one exception. Finding F-001 records the question and the other readings. The
  maintainer decided on 2026-12-22 that this working choice stands until the cases of request OR-040
  have been observed. The rule for `ldind` states no
  condition of validity for "in a manner consistent with the type of the pointer". Finding
  F-027 records the question and the other readings, and the clauses `ldind.reference` and
  `ldind.assignable` cite it. `ldind` also has no clause for the alignment of the address, which
  the state does not record.
- **`callvirt` has no condition about value types, and none that the method be
  virtual.** Partition II says that `callvirt` "shall not be used with unboxed value
  types" (finding F-018), and §I.12.4.1.3 says that the method token "shall refer to a
  virtual method on a class that is a direct ancestor of the class of the first
  argument" (finding F-019). The rule follows §III.4.2 in both cases.
- **Accessibility is one fact about the method.** The rules read whether visibility and
  accessibility allow the call, as given. For family access, §I.8.5.3.2 adds a
  requirement for verifiable code on the item the member is accessed through. The input does not
  include it, and no clause states it (finding F-287).
- **The state is only the stack.** A call needs to know whether a value is an uninitialized
  `this`, and the condition on a call of a virtual method needs to know that `this` is the
  result of `ldarg.0`. The rules take these facts as inputs.
  [`shared-conditions.md`](shared-conditions.md) lists what the state
  must carry besides the stack.
- **`leave` within a filter or handler.** On where a `leave` may go, the rule follows §I.12.4.2.8.2.8 alone, and
  accepts a `leave` within a filter, a fault handler or a finally handler when its
  target is within the same region. The descriptions of `endfilter` and `endfinally`
  call such a `leave` not valid (finding F-020).
- **`maxstack`** is not checked by any rule. The judgment on control flow in a whole method states
  it (§III.1.7.4),
  as approved in section 14, in its clause `method-flow.maxStack`. Each family page says so.
- **The prefixes of the first slice only.** `constrained.` may also stand on `ldftn`, `tail.` on
  `calli`, and `readonly.` on `ldelema`. These instructions are not in the slice. The clause
  `prefixes.permitted.constrained`, for example, records as data what it leaves out, and the
  generated page prints it beside the clause.
- **The blind authors saw one worked family.** Every worked instruction is in
  the first slice of instructions. The two authors of each batch were given the format
  as `authoring/FORMAT.md` stated it, the conventions in force and the worked rule for `ldloc`,
  which was marked as not blind-authored. They were not given the other worked
  families, the groups of shared clauses, the predicates and tables those used, their
  examples or the findings they stated. For each of those families the worked rule was a
  third draft when the two authors' drafts were reconciled, with the caveat that its
  author was also the reconciler; a difference from it was recorded like any other. One
  batch was an exception: the authors who wrote the rule for `ldloc`
  itself were given the rule for `ldstr` as their example, and not `ldloc`
  ([`process.md`](process.md), section 2).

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
   source. Each family page now says so. The clause is `method-flow.maxStack`: a method that
   exceeds the limit is invalid.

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
  `Codicil/Groups/Calls.lean` holds the nineteen clauses that `call` and `callvirt` share, so
  neither restates them. `WithGroup`, in `Codicil/Source.lean`, gives a finding of a group one
  identifier whichever family cites it.
  [`shared-conditions.md`](shared-conditions.md) lists the conditions of the standard
  that bear on every instruction or on a class of instructions, and says where each
  will be written.
- *Prefixes: made.* The treatment of the list of prefixes is stated once, as clauses
  with sources, in `Codicil/Groups/Prefixes.lean`, for the six prefixes of the first slice: which
  instruction each may precede, that none is repeated, which two may stand
  together, and what their operands may be (section 8). The conditions on repetition
  and combination impose no order: the one pair that the standard allows may stand in either order.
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
  their second form and its proof (section 7). So have the definitions of the rules for the calls and
  for the list of prefixes that say which instruction a prefix may precede (`MayPrecede` and
  `mayPrecede`), what type `this` has (`ThisSig` and `thisSig`), what a call takes from the stack
  (`Pops` and `pop`) and what it pushes (`Pushed` and `pushed`). `Fits`, on the offset of a
  branch, which the rule for `leave` uses too, is written once. The library does not record, of a
  definition that is written once, whether it is more than a lookup of input data.
