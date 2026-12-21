# ldloc

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

A worked rule, written to show [the rule format](../../rule-format.md). It is not yet the project's reading of this instruction.

| | |
|---|---|
| Forms covered | `ldloc indx`, `ldloc.s indx`, `ldloc.0`, `ldloc.1`, `ldloc.2`, `ldloc.3` |
| Parameterised by | the index of the local variable |
| Described in | §III.3.43, whole section |
| Written by | One author, as an example of the format. It is shown to the authors of the other rules, and is not the product of two independent readings. |

## Clauses

Each clause is one named condition or step of the rule. **Line** is how the clause appears in the rule below. A `bind` line finds a value that later lines use. A `test` line states a condition. A `note` line, where a rule has one, states something that always holds. The `done` line gives the result. **Needs** lists the clauses that must hold before this one is checked.

| Clause | Line | Kind | Needs | Statement | Sources |
|---|---|---|---|---|---|
| `ldloc_range` | test | condition; **invalid** if it fails |  | indx is at most 65534 | §III.3.43, Correctness, sentence 2 |
| `ldloc_init` | test | condition; **unverifiable** if it fails |  | the method's localsinit flag is set | §III.3.43, Verifiability, sentence 1<br>§III.1.8.1.1, paragraph 2 ("verifiable methods shall have the localsinit bit set")<br>A choice the sources do not make. Open question: The standard lets a CLI accept a method without localsinit if it performs definite-assignment analysis, and does not define that analysis. This reading performs none. Should it? |
| `ldloc_index` | bind | condition; **invalid** if it fails |  | indx is the index of a local variable of the method | §III.3.43, Correctness, sentence 1 |
| `ldloc_result` | done | defines the result | `ldloc_index` | the intermediate type of the local variable's type is pushed | §III.3.43, Stack Transition<br>§III.3.43, Verifiability, sentence 2 |

## Rule

Read the rule from the top, one clause to a line. The names the rule uses are defined in [the definitions](../definitions.md).

```lean
def ldlocRule (n : Nat) (s : State Ty) : Rule (Succ Ty) ldlocShape :=
  .test .ldloc_range (n ≤ 65534) <|
  .test .ldloc_init (M.localsInit = true) <|
  .bind .ldloc_index M.locals[n]? fun t =>
  .done .ldloc_result ⟨some ⟨T.intermediate t :: s.stack⟩, []⟩
```

## When the instruction is rejected

This table is derived from the rule, not written separately. A condition is reported as failed when it does not hold and every clause it needs does hold. If any reported condition is marked *invalid* below, the verdict is *invalid*; if every reported condition is marked *unverifiable*, the verdict is *unverifiable*.

| Condition | If it fails | Reported only when these hold |
|---|---|---|
| `ldloc_range` | invalid | always |
| `ldloc_init` | unverifiable | always |
| `ldloc_index` | invalid | always |

## Open choices

A finding is an open question about how to read the sources. Its working choice is the answer the rules use until the question is ruled on. Clauses of this family's rule carry the working choices of the findings below. The list is made from the rule's lines and not from an outcome, so it can name a finding that a given accepted instruction does not depend on; section 14 of [the rule format](../../rule-format.md) lists the change that will mend this. Each entry lists the clauses that carry the choice:

- [F-006](../by-finding.md#f-006), through `ldloc_init`
