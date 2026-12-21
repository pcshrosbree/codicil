# stloc

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

A worked rule, written to show [the rule format](../../rule-format.md). It is not yet the project's reading of this instruction.

| | |
|---|---|
| Forms covered | `stloc indx`, `stloc.s indx`, `stloc.0`, `stloc.1`, `stloc.2`, `stloc.3` |
| Parameterised by | the index of the local variable |
| Described in | §III.3.63, whole section |
| Written by | One author. It is a third draft: when two authors have each drafted this rule without seeing it, it is to be compared with their drafts. |

## Clauses

Each clause is one named condition or step of the rule. **Line** is how the clause appears in the rule below. A `bind` line finds a value that later lines use. A `test` line states a condition. A `note` line, where a rule has one, states something that always holds. The `done` line gives the result. **Needs** lists the clauses that must hold before this one is checked.

| Clause | Line | Kind | Needs | Statement | Sources |
|---|---|---|---|---|---|
| `stloc_range` | test | condition; **invalid** if it fails |  | indx is at most 65534 | §III.3.63, Correctness, sentence 2 |
| `stloc_stack` | bind | condition; **invalid** if it fails |  | the stack holds at least one item, value | §III.3.63, Stack Transition<br>§III.1.8, paragraph 5 ("The verifiability section of each operation description…") |
| `stloc_index` | bind | condition; **invalid** if it fails | `stloc_stack` | indx is the index of a local variable of the method | §III.3.63, Correctness, sentence 1 |
| `stloc_assignable` | test | condition; **unverifiable** if it fails | `stloc_stack`, `stloc_index` | the type of value is verifier-assignable-to the type of the local variable | §III.3.63, Verifiability |
| `stloc_result` | done | defines the result | `stloc_stack`, `stloc_index` | value is popped | §III.3.63, Stack Transition |

## Rule

Read the rule from the top, one clause to a line. The names the rule uses are defined in [the definitions](../definitions.md).

```lean
def stlocRule (n : Nat) (s : State Ty) : Rule (Succ Ty) stlocShape :=
  .test .stloc_range (n ≤ 65534) <|
  .bind .stloc_stack (top1 s.stack) fun (v, rest) =>
  .bind .stloc_index M.locals[n]? fun t =>
  .test .stloc_assignable (T.VerifierAssignableTo v t) <|
  .done .stloc_result ⟨some ⟨rest⟩, []⟩
```

## When the instruction is rejected

This table is derived from the rule, not written separately. A condition is reported as failed when it does not hold and every clause it needs does hold. If any reported condition is marked *invalid* below, the verdict is *invalid*; if every reported condition is marked *unverifiable*, the verdict is *unverifiable*.

| Condition | If it fails | Reported only when these hold |
|---|---|---|
| `stloc_range` | invalid | always |
| `stloc_stack` | invalid | always |
| `stloc_index` | invalid | `stloc_stack` |
| `stloc_assignable` | unverifiable | `stloc_stack`, `stloc_index` |

## Open points

Points raised against this rule that are not settled. The rule is a demonstration of the format and is to be replaced; each point is to be taken up when the rule is drafted again.

- §III.1.8.1.2.2 allows a controlled-mutability managed pointer only in certain operand positions and calls every other use invalid. The placeholder types do not tell such a pointer from another managed pointer, so the rule states no such condition.

## Open choices

A finding is an open question about how to read the sources. Its working choice is the answer the rules use until the question is ruled on. Clauses of this family's rule carry the working choices of the findings below. The list is made from the rule's lines and not from an outcome, so it can name a finding that a given accepted instruction does not depend on; section 14 of [the rule format](../../rule-format.md) lists the change that will mend this. Each entry lists the clauses that carry the choice:

- [F-001](../by-finding.md#f-001), through `stloc_assignable`
