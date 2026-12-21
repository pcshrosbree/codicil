# volatile

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

A worked rule, written to show [the rule format](../../rule-format.md). It is not yet the project's reading of this instruction.

| | |
|---|---|
| Forms covered | `volatile. followed by an instruction` |
| Parameterised by | the instruction that follows the prefix |
| Described in | §III.2.6, whole section |
| Written by | One author. It is a third draft: when two authors have each drafted this rule without seeing it, it is to be compared with their drafts. |

## Clauses

Each clause is one named condition or step of the rule. **Line** is how the clause appears in the rule below. A `bind` line finds a value that later lines use. A `test` line states a condition. A `note` line, where a rule has one, states something that always holds. The `done` line gives the result. **Needs** lists the clauses that must hold before this one is checked.

| Clause | Line | Kind | Needs | Statement | Sources |
|---|---|---|---|---|---|
| `volatile_follows` | test | condition; **invalid** if it fails |  | the instruction that follows the prefix is one that volatile. may precede | §III.2.6, Description, paragraph 2<br>§III.2.6, Correctness and Verifiability<br>§III.2, paragraph 1 ("It is not valid CIL to have a prefix without immediately following it by one of the instructions it is permitted to precede.") |
| `volatile_repeat` | test | condition; **invalid** if it fails |  | the volatile. prefix appears only once on the instruction | A choice the sources do not make. Open question: Convention C-2 is applied: the sources do not say what a prefix that appears twice on one instruction means, so it is invalid. Finding F-003. Should a repeated prefix be accepted? |
| `volatile_transparent` | note | defines the result |  | the prefixed instruction has the stack transition of the instruction without the prefix | §III.2.6, Stack Transition<br>§III.1.7.1, paragraph 4 (a prefixed instruction is one instruction) |

## Rule

Read the rule from the top, one clause to a line. The names the rule uses are defined in [the definitions](../definitions.md).

```lean
def volatileRule {σ : Type} (op : Op) (repeated : Bool) :
    (present : Bool) → {sh : Shape} → Rule σ sh → Rule σ (volatileShape present sh)
  | false, _, r => r
  | true, _, r =>
    .test .volatile_follows (op.volatileAllowed = true) <|
    .test .volatile_repeat (repeated = false) <|
    .note .volatile_transparent <|
    r
```

## When the instruction is rejected

This table is derived from the rule, not written separately. A condition is reported as failed when it does not hold and every clause it needs does hold. If any reported condition is marked *invalid* below, the verdict is *invalid*; if every reported condition is marked *unverifiable*, the verdict is *unverifiable*.

| Condition | If it fails | Reported only when these hold |
|---|---|---|
| `volatile_follows` | invalid | always |
| `volatile_repeat` | invalid | always |

## Open choices

A finding is an open question about how to read the sources. Its working choice is the answer the rules use until the question is ruled on. Clauses of this family's rule carry the working choices of the findings below. The list is made from the rule's lines and not from an outcome, so it can name a finding that a given accepted instruction does not depend on; section 14 of [the rule format](../../rule-format.md) lists the change that will mend this. Each entry lists the clauses that carry the choice:

- [F-002](../by-finding.md#f-002), through `volatile_follows`
- [F-003](../by-finding.md#f-003), through `volatile_repeat`
- [F-012](../by-finding.md#f-012), through `volatile_transparent`
