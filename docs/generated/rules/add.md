# add

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

A worked rule, written to show [the rule format](../../rule-format.md). It is not yet the project's reading of this instruction.

| | |
|---|---|
| Forms covered | `add` |
| Parameterised by | none |
| Described in | §III.3.1, whole section |
| Written by | One author. It is a third draft: when two authors have each drafted this rule without seeing it, it is to be compared with their drafts. |

## Clauses

Each clause is one named condition or step of the rule. **Line** is how the clause appears in the rule below. A `bind` line finds a value that later lines use. A `test` line states a condition. A `note` line, where a rule has one, states something that always holds. The `done` line gives the result. **Needs** lists the clauses that must hold before this one is checked.

| Clause | Line | Kind | Needs | Statement | Sources |
|---|---|---|---|---|---|
| `add_stack` | bind | condition; **invalid** if it fails |  | the stack holds at least two items, value1 and value2 | §III.3.1, Stack Transition<br>§III.1.8, paragraph 5 ("The verifiability section of each operation description…") |
| `add_tracked` | bind | condition; **invalid** if it fails | `add_stack` | each operand has one of the six types tracked by the CLI | §III.1.5, paragraph 1<br>§I.12.1, the sentence beginning "User-defined value types can appear"<br>A choice the sources do not make. Open question: Convention C-2 is applied: Table III.2 has no row or column for a user-defined value type or a typed reference on the stack, and the sources do not say whether an arithmetic instruction with such an operand is invalid or only unverifiable. This reading treats it as invalid, like a cell marked ✗. Finding F-007. Is that right? |
| `add_valid` | bind | condition; **invalid** if it fails | `add_stack`, `add_tracked` | the cell of Table III.2 for the two operand types is not marked ✗, and is not restricted to instructions other than add | §III.3.1, Correctness and Verifiability<br>§III.1.5, Table III.2: Binary Numeric Operations |
| `add_verifiable` | bind | condition; **unverifiable** if it fails | `add_stack`, `add_tracked`, `add_valid` | the cell of Table III.2 for the two operand types is not shaded | §III.3.1, Correctness and Verifiability<br>§III.1.5, Table III.2: Binary Numeric Operations |
| `add_result` | done | defines the result | `add_stack`, `add_tracked`, `add_valid`, `add_verifiable` | both operands are popped and the result type given by Table III.2 is pushed | §III.3.1, Stack Transition<br>§III.1.5, Table III.2: Binary Numeric Operations |

## Rule

Read the rule from the top, one clause to a line. The names the rule uses are defined in [the definitions](../definitions.md).

```lean
def addRule (s : State Ty) : Rule (Succ Ty) addShape :=
  .bind .add_stack (top2 s.stack) fun (v2, v1, rest) =>
  .bind .add_tracked (kinds2 T v1 v2) fun (k1, k2) =>
  .bind .add_valid (addCell k1 k2).valid? fun cell =>
  .bind .add_verifiable cell fun r =>
  .done .add_result ⟨some ⟨T.ofNum r :: rest⟩, []⟩
```

## When the instruction is rejected

This table is derived from the rule, not written separately. A condition is reported as failed when it does not hold and every clause it needs does hold. If any reported condition is marked *invalid* below, the verdict is *invalid*; if every reported condition is marked *unverifiable*, the verdict is *unverifiable*.

| Condition | If it fails | Reported only when these hold |
|---|---|---|
| `add_stack` | invalid | always |
| `add_tracked` | invalid | `add_stack` |
| `add_valid` | invalid | `add_stack`, `add_tracked` |
| `add_verifiable` | unverifiable | `add_stack`, `add_tracked`, `add_valid` |

## Open points

Points raised against this rule that are not settled. The rule is a demonstration of the format and is to be replaced; each point is to be taken up when the rule is drafted again.

- §III.1.8.1.2.2 allows a controlled-mutability managed pointer only in certain operand positions and calls every other use invalid. The placeholder types do not tell such a pointer from another managed pointer, so the rule states no such condition.

## Open choices

A finding is an open question about how to read the sources. Its working choice is the answer the rules use until the question is ruled on. Clauses of this family's rule carry the working choices of the findings below. The list is made from the rule's lines and not from an outcome, so it can name a finding that a given accepted instruction does not depend on; section 14 of [the rule format](../../rule-format.md) lists the change that will mend this. Each entry lists the clauses that carry the choice:

- [F-001](../by-finding.md#f-001), through `add_valid`
- [F-007](../by-finding.md#f-007), through `add_tracked`
