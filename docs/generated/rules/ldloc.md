# ldloc

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

A worked rule of the format proposal. It shows the format; it is not yet the project's reading of this instruction.

| | |
|---|---|
| Forms covered | `ldloc indx`, `ldloc.s indx`, `ldloc.0`, `ldloc.1`, `ldloc.2`, `ldloc.3` |
| Parameterised by | the index of the local variable |
| Described in | §III.3.43, whole section |

## Clauses

| Clause | Line | Kind | Needs | Statement | Sources |
|---|---|---|---|---|---|
| `ldloc_range` | test | condition; **invalid** if it fails |  | indx is at most 65534 | §III.3.43, Correctness, sentence 2 |
| `ldloc_init` | test | condition; **unverifiable** if it fails |  | the method's localsinit flag is set | §III.3.43, Verifiability, sentence 1<br>§III.1.8.1.1, paragraph 2 ("verifiable methods shall have the localsinit bit set")<br>Convention, not in the sources. Open question: The standard lets a CLI accept a method without localsinit if it performs definite-assignment analysis, and does not define that analysis. This reading performs none. Should it? |
| `ldloc_index` | bind | condition; **invalid** if it fails |  | indx is the index of a local variable of the method | §III.3.43, Correctness, sentence 1 |
| `ldloc_result` | done | defines the result | `ldloc_index` | the intermediate type of the local variable's type is pushed | §III.3.43, Stack Transition<br>§III.3.43, Verifiability, sentence 2 |

## Rule

Read from the top, one clause to a line. A `bind` line finds a value that later lines use; a `test` line states a condition; a `note` line always holds; the `done` line gives the result. The names it mentions are defined in [the definitions](../definitions.md).

```lean
def ldlocRule (n : Nat) (s : State Ty) : Rule (Succ Ty) ldlocShape :=
  .test .ldloc_range (n ≤ 65534) <|
  .test .ldloc_init (M.localsInit = true) <|
  .bind .ldloc_index M.locals[n]? fun t =>
  .done .ldloc_result ⟨some ⟨T.intermediate t :: s.stack⟩, []⟩
```

## When it is rejected

Derived from the rule; not written separately. A condition is reported as failed when it does not hold although every clause it needs does. The verdict is *invalid* if any reported condition is a validity condition, and *unverifiable* otherwise.

| Condition | If it fails | Reported only when these hold |
|---|---|---|
| `ldloc_range` | invalid | always |
| `ldloc_init` | unverifiable | always |
| `ldloc_index` | invalid | always |

## Open choices

An accepted instruction of this family rests on these findings' working choices:

- [F-006](../by-finding.md#f-006), through `ldloc_init`
