# add

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

A worked rule of the format proposal. It shows the format; it is not yet the project's reading of this instruction.

| | |
|---|---|
| Forms covered | `add` |
| Parameterised by | none |
| Described in | §III.3.1, whole section |

## Clauses

| Clause | Line | Kind | Needs | Statement | Sources |
|---|---|---|---|---|---|
| `add_stack` | bind | condition; **invalid** if it fails |  | the stack holds at least two items, value1 and value2 | §III.3.1, Stack Transition<br>§III.1.8, paragraph 5 ("The verifiability section of each operation description…") |
| `add_tracked` | bind | condition; **invalid** if it fails | `add_stack` | each operand has one of the six types tracked by the CLI | §III.1.5, paragraph 1<br>Convention, not in the sources. Open question: Table III.2 has no row or column for a value type or a typed reference on the stack. This reading treats such an operand as invalid, like a cell marked ✗. Is that right? |
| `add_valid` | test | condition; **invalid** if it fails | `add_stack`, `add_tracked` | the cell of Table III.2 for the two operand types is not marked ✗, and is not restricted to instructions other than add | §III.3.1, Correctness and Verifiability<br>§III.1.5, Table III.2: Binary Numeric Operations |
| `add_verifiable` | bind | condition; **unverifiable** if it fails | `add_stack`, `add_tracked` | the cell of Table III.2 for the two operand types is not shaded | §III.3.1, Correctness and Verifiability<br>§III.1.5, Table III.2: Binary Numeric Operations |
| `add_result` | done | defines the result | `add_stack`, `add_tracked`, `add_verifiable` | both operands are popped and the result type given by Table III.2 is pushed | §III.3.1, Stack Transition<br>§III.1.5, Table III.2: Binary Numeric Operations |

## Rule

Read from the top, one clause to a line. A `bind` line finds a value that later lines use; a `test` line states a condition; a `note` line always holds; the `done` line gives the result. The names it mentions are defined in [the definitions](../definitions.md).

```lean
def addRule (s : State Ty) : Rule (Succ Ty) addShape :=
  .bind .add_stack (top2 s.stack) fun (v2, v1, rest) =>
  .bind .add_tracked (kinds2 T v1 v2) fun (k1, k2) =>
  .test .add_valid (addCell k1 k2 ≠ .invalid) <|
  .bind .add_verifiable (addCell k1 k2).result? fun r =>
  .done .add_result ⟨some ⟨T.ofNum r :: rest⟩, []⟩
```

## When it is rejected

Derived from the rule; not written separately. A condition is reported as failed when it does not hold although every clause it needs does. The verdict is *invalid* if any reported condition is a validity condition, and *unverifiable* otherwise.

| Condition | If it fails | Reported only when these hold |
|---|---|---|
| `add_stack` | invalid | always |
| `add_tracked` | invalid | `add_stack` |
| `add_valid` | invalid | `add_stack`, `add_tracked` |
| `add_verifiable` | unverifiable | `add_stack`, `add_tracked` |

## Open choices

An accepted instruction of this family rests on these findings' working choices:

- [F-001](../by-finding.md#f-001), through `add_valid`
- [F-007](../by-finding.md#f-007), through `add_tracked`
