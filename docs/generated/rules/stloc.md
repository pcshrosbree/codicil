# stloc

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

A worked rule of the format proposal. It shows the format; it is not yet the project's reading of this instruction.

| | |
|---|---|
| Forms covered | `stloc indx`, `stloc.s indx`, `stloc.0`, `stloc.1`, `stloc.2`, `stloc.3` |
| Parameterised by | the index of the local variable |
| Described in | §III.3.63, whole section |

## Clauses

| Clause | Line | Kind | Needs | Statement | Sources |
|---|---|---|---|---|---|
| `stloc_range` | test | condition; **invalid** if it fails |  | indx is at most 65534 | §III.3.63, Correctness, sentence 2 |
| `stloc_stack` | bind | condition; **invalid** if it fails |  | the stack holds at least one item, value | §III.3.63, Stack Transition<br>§III.1.8, paragraph 5 ("The verifiability section of each operation description…") |
| `stloc_index` | bind | condition; **invalid** if it fails | `stloc_stack` | indx is the index of a local variable of the method | §III.3.63, Correctness, sentence 1 |
| `stloc_assignable` | test | condition; **unverifiable** if it fails | `stloc_stack`, `stloc_index` | the type of value is verifier-assignable-to the type of the local variable | §III.3.63, Verifiability |
| `stloc_result` | done | defines the result | `stloc_stack`, `stloc_index` | value is popped | §III.3.63, Stack Transition |

## Rule

Read from the top, one clause to a line. A `bind` line finds a value that later lines use; a `test` line states a condition; a `note` line always holds; the `done` line gives the result. The names it mentions are defined in [the definitions](../definitions.md).

```lean
def stlocRule (n : Nat) (s : State Ty) : Rule (Succ Ty) stlocShape :=
  .test .stloc_range (n ≤ 65534) <|
  .bind .stloc_stack (top1 s.stack) fun (v, rest) =>
  .bind .stloc_index M.locals[n]? fun t =>
  .test .stloc_assignable (T.VerifierAssignableTo v t) <|
  .done .stloc_result ⟨some ⟨rest⟩, []⟩
```

## When it is rejected

Derived from the rule; not written separately. A condition is reported as failed when it does not hold although every clause it needs does. The verdict is *invalid* if any reported condition is a validity condition, and *unverifiable* otherwise.

| Condition | If it fails | Reported only when these hold |
|---|---|---|
| `stloc_range` | invalid | always |
| `stloc_stack` | invalid | always |
| `stloc_index` | invalid | `stloc_stack` |
| `stloc_assignable` | unverifiable | `stloc_stack`, `stloc_index` |

## Open choices

An accepted instruction of this family rests on these findings' working choices:

- [F-001](../by-finding.md#f-001), through `stloc_assignable`
