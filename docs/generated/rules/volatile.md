# volatile

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

A worked rule of the format proposal. It shows the format; it is not yet the project's reading of this instruction.

| | |
|---|---|
| Forms covered | `volatile. followed by an instruction` |
| Parameterised by | the instruction that follows the prefix |
| Described in | §III.2.6, whole section |

## Clauses

| Clause | Line | Kind | Needs | Statement | Sources |
|---|---|---|---|---|---|
| `volatile_follows` | test | condition; **invalid** if it fails |  | the instruction that follows the prefix is one that volatile. may precede | §III.2.6, Description, paragraph 2<br>§III.2.6, Correctness and Verifiability<br>§III.2, paragraph 1 ("It is not valid CIL to have a prefix without immediately following it by one of the instructions it is permitted to precede.") |
| `volatile_repeat` | note | records what is accepted |  | the instruction may already carry a volatile. prefix | Convention, not in the sources. Open question: The standard does not say whether a prefix may appear twice on one instruction. This reading accepts it. Should it be invalid? |
| `volatile_transparent` | note | defines the result |  | the prefixed instruction has the stack transition of the instruction without the prefix | §III.2.6, Stack Transition<br>§III.1.7.1, paragraph 4 (a prefixed instruction is one instruction) |

## Rule

Read from the top, one clause to a line. A `bind` line finds a value that later lines use; a `test` line states a condition; a `note` line always holds; the `done` line gives the result. The names it mentions are defined in [the definitions](../definitions.md).

```lean
def volatileRule {σ : Type} (op : Op) :
    (present repeated : Bool) → {sh : Shape} → Rule σ sh →
      Rule σ (volatileShape present repeated sh)
  | false, _, _, r => r
  | true, false, _, r =>
    .test .volatile_follows (op.volatileAllowed = true) <|
    .note .volatile_transparent <|
    r
  | true, true, _, r =>
    .test .volatile_follows (op.volatileAllowed = true) <|
    .note .volatile_repeat <|
    .note .volatile_transparent <|
    r
```

## When it is rejected

Derived from the rule; not written separately. A condition is reported as failed when it does not hold although every clause it needs does. The verdict is *invalid* if any reported condition is a validity condition, and *unverifiable* otherwise.

| Condition | If it fails | Reported only when these hold |
|---|---|---|
| `volatile_follows` | invalid | always |

## Open choices

An accepted instruction of this family rests on these findings' working choices:

- [F-002](../by-finding.md#f-002), through `volatile_follows`
- [F-003](../by-finding.md#f-003), through `volatile_repeat`
- [F-012](../by-finding.md#f-012), through `volatile_transparent`
