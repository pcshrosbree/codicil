# The rule format (proposal)

> **TL;DR:** A rule is one constructor of an inductive relation. Each premise is tagged
> with a *clause*, and each clause carries its source and its verdict as data. For
> every instruction there is one success rule and one failure rule per condition. An
> executable checker returns the successors, or *every* failed clause, and is proved to
> agree exactly with the rules. Six worked rules show the format. **Status: proposed,
> awaiting approval.** Eight decisions are listed at the end.

This document proposes how per-instruction rules are written in this repository. It
is a proposal about form. The six worked rules are there to test the form on real
clauses of the standard; they are not yet the project's reading of those instructions.

The worked rules are in `Codicil/Proposal/`. Everything printed below is generated
into [`generated/rules.md`](generated/rules.md), where all forty rules appear in full.

## 1. What a rule must say

For each instruction, with its prefixes, the standard gives four things, and a rule
has a place for each:

1. the **stack before**: what must be on the stack;
2. the **stack after**: what the instruction leaves, and where control goes;
3. the **side conditions**;
4. for each condition, the **verdict** when it fails: *invalid* or *unverifiable*.

and for each of these, **where the standard says so**.

## 2. Clauses

A *clause* is one thing a rule says: one condition, or one definition of part of the
result. Each clause has an identifier and a record of data:

```lean
structure ClauseInfo where
  kind : ClauseKind        -- `requires v`: a condition, with verdict `v` when it fails
                           -- `defines`: defines part of the result; cannot fail
  text : String            -- one line of English, for the reader
  sources : List Source    -- where the clause comes from; never empty
```

A source is one of:

```lean
inductive Source where
  | standard (partition : Partition) (sect : List Nat) (paragraph : String)
  | augment (heading : String)
  | ruling (id : String)
  | convention (question : String)
```

`standard .III [3, 43] "Correctness, sentence 1"` is §III.3.43, Correctness, first
sentence. A `convention` marks a clause the sources do not supply; it carries the
question it raises, and stays an open question until it is ruled on. A `ruling` cites
a decision recorded in `RULINGS.md`.

The function from clause identifiers to this data is total, so Lean rejects the
library if a clause has no data, and a theorem states that no clause has an empty
list of sources.

For `stloc` the clauses are:

| Clause | Kind | Statement | Sources |
|---|---|---|---|
| `stloc_stack` | condition; **invalid** if it fails | the stack holds at least one item, value | §III.3.63, Stack Transition; §III.1.8, paragraph 5 |
| `stloc_index` | condition; **invalid** if it fails | indx is the index of a local variable of the method | §III.3.63, Correctness, sentence 1 |
| `stloc_range` | condition; **invalid** if it fails | indx is at most 65534 | §III.3.63, Correctness, sentence 2 |
| `stloc_assignable` | condition; **unverifiable** if it fails | the type of value is verifier-assignable-to the type of the local variable | §III.3.63, Verifiability |
| `stloc_result` | defines the result | value is popped | §III.3.63, Stack Transition |

This table is the one place where the reading classifies each condition as a matter of
validity or of verifiability. It can be reviewed against the standard on its own.

## 3. Rules as inference rules

A rule is a constructor of the relation

```lean
StepOp T M pc op s o
```

read: *instruction `op` at address `pc` of method `M`, in state `s`, has outcome `o`*.
`T` supplies the type definitions. An outcome is `ok σ`, where `σ` gives the
successors, or `fail c`, where `c` is a clause.

Each premise is written `Clause c p`: the proposition `p`, tagged with the clause `c`
it states. The tag changes nothing logically (`Clause c p` unfolds to `p`); it is
there so that every premise of every rule can be traced to its source by a program.

The success rule for `stloc`, as the generator prints it:

```text
stloc_ok
  [stloc_stack]       s.stack = v :: rest
  [stloc_index]       M.locals[n]? = some t
  [stloc_range]       n ≤ 65534
  [stloc_assignable]  T.VerifierAssignableTo v t
  [stloc_result]      s' = { stack := rest }
  ────────────────────────────────────────────────────────────
  StepOp T M pc (Op.stloc n) s (Outcome.ok { next := some s', jumps := [] })
```

and in Lean:

```lean
| stloc_ok {n : Nat} {s s' : State Ty} {v t : Ty} {rest : List Ty} :
    Clause .stloc_stack (s.stack = v :: rest) →
    Clause .stloc_index (M.locals[n]? = some t) →
    Clause .stloc_range (n ≤ 65534) →
    Clause .stloc_assignable (T.VerifierAssignableTo v t) →
    Clause .stloc_result (s' = ⟨rest⟩) →
    StepOp pc (.stloc n) s (.ok ⟨some s', []⟩)
```

The stack before and the stack after are premises like any other, so they have clauses
and sources too.

**Failure rules.** For each condition there is a rule that says when it fails. Its
last premise is `Violated c p`, meaning `¬ p`, and it concludes `fail c`. It repeats
only the premises it needs in order to be stated: a condition on the type of the top
of the stack needs the stack to have a top.

```text
stloc_fail_assignable
  [stloc_stack]       s.stack = v :: rest
  [stloc_index]       M.locals[n]? = some t
  [stloc_assignable]  not: T.VerifierAssignableTo v t
  ────────────────────────────────────────────────────────────
  StepOp T M pc (Op.stloc n) s (Outcome.fail ClauseId.stloc_assignable)
```

**Successors.** A success gives the state on falling through to the next instruction,
if the instruction can fall through, and the state carried to each branch target.
`leave` has no fall-through and one target, reached with an empty stack:

```text
leave_ok
  [leave_target]         M.isInstr tgt = true
  [leave_src_handler]    LeaveSrcHandler M.blocks pc tgt
  [leave_src_protected]  LeaveSrcProtected M.blocks pc tgt
  [leave_src_catch]      LeaveSrcCatch M.blocks pc tgt
  [leave_tgt_handler]    LeaveTgtHandler M.blocks pc tgt
  [leave_tgt_protected]  LeaveTgtProtected M.blocks pc tgt
  [leave_result]         σ = { next := none, jumps := [(tgt, { stack := [] })] }
  ────────────────────────────────────────────────────────────
  StepOp T M pc (Op.leave tgt) s (Outcome.ok σ)
```

Merging those states with what other paths bring to the same address is the business
of the whole-method judgment, not of the instruction's rule.

**Prefixes.** An instruction and its prefixes are one instruction (§III.1.7.1), so the
input is a list of prefixes and an operation. A prefix rule says what the prefix
requires and how the prefixed instruction relates to the unprefixed one:

```text
volatile_ok
  [volatile_follows]      op.volatileAllowed = true
  [volatile_transparent]  Step T M pc { prefixes := ps, op := op } s (Outcome.ok σ)
  ────────────────────────────────────────────────────────────
  Step T M pc { prefixes := Prefix.volatile :: ps, op := op } s (Outcome.ok σ)
```

## 4. The verdict

More than one failure rule can apply to the same instruction in the same state: a
`call` can have a wrong argument type and an inaccessible target. The rules do not
choose between them. The verdict is computed from all the failed clauses:

> **invalid** if any failed clause is a validity condition; **unverifiable** if some
> clause failed and none of the failed clauses is a validity condition.

This follows §III.1.8.1: "Only valid programs shall be verifiable." It makes the
verdict independent of the order in which conditions happen to be tested, which the
standard does not fix.

## 5. The checker

The checker is a function:

```lean
step T M pc i s : Result      -- `ok σ`, or `fail cs` with every failed clause
```

For example, on a method without `localsinit`, loading a local that does not exist:

```lean
(step T MNoInit 0 ⟨[], .ldloc 2⟩ ⟨[]⟩).failed   = [.ldloc_index, .ldloc_init]
(step T MNoInit 0 ⟨[], .ldloc 2⟩ ⟨[]⟩).verdict? = some .invalid
```

Each failed clause brings its citation with it, so a failure is reported as a list of
places in the standard.

## 6. What is proved

For the six worked rules, for every instruction, state and outcome
(`Codicil/Proposal/Agreement.lean`):

| Theorem | Statement |
|---|---|
| `step_ok_iff` | the rules accept with successors `σ` if and only if the checker returns `ok σ` |
| `step_fail_iff` | the rules say clause `c` fails if and only if the checker reports `c` |
| `rejected_iff` | the rules reject with verdict `v` if and only if the checker's verdict is `v` |
| `step_total` | every instruction in every state is accepted or has a failed clause |
| `step_ok_unique` | an instruction has at most one set of successors |
| `step_ok_not_fail` | no instruction is both accepted and failed |

The type relations appear in these theorems as parameters: each is supplied as a
proposition, a function to `Bool`, and a proof that the two agree. That is the form in
which the shared definitions will deliver them.

**What this does not prove.** Agreement shows that the rules and the checker say the
same thing. It does not show that they say what the standard says. Nothing but
reading a rule beside its cited clause can show that.

## 7. What is checked mechanically about the form

`scripts/docs.sh` reads the rules out of the compiled library and fails unless:

1. every premise of every rule is tagged with a clause;
2. every failure rule violates exactly one clause, and concludes with that clause;
3. the success rules of an instruction, together, cite every clause of the instruction;
4. every clause is cited by some rule;
5. every condition has a failure rule.

`scripts/audit.sh` runs `#print axioms` on every theorem and checks the library for
the constructs listed in [`ALLOWED.md`](../ALLOWED.md).

Both scripts were run against deliberately broken versions of the library. The six
disallowed constructs tried (an axiom, a partial, an opaque, an unsafe and a replaced
definition, and a disallowed word in a comment) were each reported. The four broken
rules tried were each caught: one by a form check, three by a proof that no longer
compiled. The other five disallowed words were not tried one by one.

## 8. Findings

A finding is a place where the sources are silent, ambiguous or in conflict. Findings
are data in the library, like sources, and are listed in the generated documentation
with the working choice made meanwhile. Writing six rules produced ten. Three
examples:

- **F-001.** The standard does not say, in general, when a wrong operand type makes an
  instruction *invalid* and when only *unverifiable*. This affects almost every rule.
- **F-002.** For `volatile.`, the Description says the prefix "shall" precede one of
  the listed instructions; the Correctness and Verifiability paragraph says "should".
- **F-005.** "The first instruction of a disjoint protected block" (§I.12.4.2.8.2.8)
  does not say what the block is disjoint from.

## 9. Limits of the worked rules

- **Placeholder types.** The verification types and the type relations are not
  written yet. The worked rules take them as a parameter and use only named
  operations of it. They will be restated over the real definitions.
- **`call` is partial.** The worked rule covers the "typical use" of §III.3.19, items
  (a) to (e). Constructors, `tail.`, and the restriction on calling a non-final
  virtual method are not covered.
- **The state is only the stack.** Rules for constructors need to know whether `this`
  is initialised, and the virtual-call restriction needs to know that a stack item is
  the `this` argument. The state will grow fields for these.
- **`maxstack` is not checked per instruction.** The proposal is to check it in the
  whole-method judgment (§III.1.7.4), since it is a property of the method.
- **Only `volatile.` is shown, and it is the easy case.** `volatile.` leaves the
  instruction it precedes unchanged, so its rule passes the unprefixed instruction's
  outcome straight through. The other prefixes do not all work like that:
  - `constrained.` changes what must be on the stack before the call (§III.2.1), so a
    constrained call cannot be read off the rule for the unprefixed call;
  - `readonly.` changes the type the instruction pushes (§III.2.3);
  - `tail.` changes where control goes and adds conditions on the next instruction
    and on the enclosing blocks (§III.2.4);
  - prefixes are also restricted jointly: §III.2.6 allows `volatile.` on `ldsfld` and
    `stsfld` but not `unaligned.`, which a rule that looks at one prefix at a time
    cannot express.

  The format covers these, because a rule's subject is the whole instruction, the
  list of prefixes together with the operation. A prefix of this kind gets its own
  rules for each prefixed form, with its own clauses, in place of a pass-through
  rule. None of that is written yet.

## 10. How the worked rules relate to the blind authors

All six worked instructions are in the first slice. The two blind authors will write
those rules independently and **will not be shown the worked rules**, nor the
examples from them that this document prints. They will be given a description of
the format with one worked example of an instruction outside the first slice (`neg`,
say), written for that purpose. The worked rules then serve as a third reading for
the reconciliation, with the caveat that their author is also the reconciler.

## 11. Decisions asked for

1. **The format itself:** tagged premises, one success rule and one failure rule per
   condition, as in section 3.
2. **All failed clauses, not the first.** The checker reports every failed clause
   whose prerequisites hold, and the verdict is computed from the set (section 4).
   The alternative is a fixed order of checks and one reported failure; the standard
   gives no such order.
3. **Invalid outranks unverifiable** when both kinds of clause fail (section 4).
4. **`ruling` as a fourth kind of source**, beside standard, augment and convention.
5. **Tools may import the `Lean` compiler library.** The specification library
   imports only `Init` and `Std`. The audit and the documentation generator need to
   inspect compiled declarations, which requires `import Lean`. `Lean` ships with the
   pinned toolchain; it is not a third-party package.
6. **Compiler-generated declarations** are allowed and listed in `ALLOWED.md`. Lean
   4.37.1 generates an `implemented_by` replacement marked `unsafe` for every
   multi-constructor inductive type, and a `partial` copy of every recursive
   definition. They cannot be avoided and no proof uses them.
7. **`maxstack` in the whole-method judgment**, not in each instruction's rule.
8. **Blind authors are not shown the worked rules** (section 10).
