# ldind

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

A worked rule, written to show [the rule format](../../rule-format.md). It is not yet the project's reading of this instruction.

| | |
|---|---|
| Forms covered | `ldind.i1`, `ldind.u1`, `ldind.i2`, `ldind.u2`, `ldind.i4`, `ldind.u4`, `ldind.i8`, `ldind.u8`, `ldind.i`, `ldind.r4`, `ldind.r8`, `ldind.ref` |
| Parameterised by | the type named by the instruction |
| Described in | §III.3.42, whole section |
| Written by | One author. It is a third draft: when two authors have each drafted this rule without seeing it, it is to be compared with their drafts. |

## Clauses

Each clause is one named condition or step of the rule. **Line** is how the clause appears in the rule below. A `bind` line finds a value that later lines use. A `test` line states a condition. A `note` line, where a rule has one, states something that always holds. The `done` line gives the result. **Needs** lists the clauses that must hold before this one is checked.

| Clause | Line | Kind | Needs | Statement | Sources |
|---|---|---|---|---|---|
| `ldind_stack` | bind | condition; **invalid** if it fails |  | the stack holds at least one item, addr | §III.3.42, Stack Transition<br>§III.1.8, paragraph 5 ("The verifiability section of each operation description…") |
| `ldind_address` | test | condition; **invalid** if it fails | `ldind_stack` | addr is a managed pointer or a native int | §III.3.42, Description, paragraph 1 |
| `ldind_managed` | bind | condition; **unverifiable** if it fails | `ldind_stack` | addr is a managed pointer, T& | §III.3.42, Verifiability, both paragraphs |
| `ldind_ref_not_generic` | test | condition; **invalid** if it fails | `ldind_stack`, `ldind_managed` | for ldind.ref, T is not a generic parameter | §III.3.42, Correctness, sentence 2 |
| `ldind_ref_reference` | test | condition; **unverifiable** if it fails | `ldind_stack`, `ldind_managed` | for ldind.ref, T is a reference type | §III.3.42, Verifiability, paragraph 1 |
| `ldind_assignable` | test | condition; **unverifiable** if it fails | `ldind_stack`, `ldind_managed` | for the other variants, T is assignable-to the type named by the instruction<br>**Left out.** The Correctness paragraph of §III.3.42 asks that ldind be used "in a manner consistent with the type of the pointer". No clause states that as a condition of validity: finding F-001 says why. The Description also asks that the address be aligned for the type; the state these rules read records no alignment, so no clause states that either. | §III.3.42, Verifiability, paragraph 2 |
| `ldind_result` | done | defines the result | `ldind_stack`, `ldind_managed` | addr is popped; ldind.ref pushes the verification type of T, and the other variants push the intermediate type of the type named by the instruction | §III.3.42, Stack Transition<br>§III.3.42, Verifiability, both paragraphs |

## Rule

Read the rule from the top, one clause to a line. The names the rule uses are defined in [the definitions](../definitions.md).

```lean
def ldindRule (type : IndType) (s : State Ty) : Rule (Succ Ty) ldindShape :=
  .bind .ldind_stack (top1 s.stack) fun (addr, rest) =>
  .test .ldind_address
    ((T.pointee addr).isSome = true ∨ T.kind addr = some (.num .nativeInt)) <|
  .bind .ldind_managed (T.pointee addr) fun t =>
  .test .ldind_ref_not_generic (type = .ref → T.isGenericParam t = false) <|
  .test .ldind_ref_reference (type = .ref → T.isReference t = true) <|
  .test .ldind_assignable (type ≠ .ref → T.AssignableTo t (T.ofInd type)) <|
  .done .ldind_result ⟨some ⟨ldindResult T type t :: rest⟩, []⟩
```

## When the instruction is rejected

This table is derived from the rule, not written separately. A condition is reported as failed when it does not hold and every clause it needs does hold. If any reported condition is marked *invalid* below, the verdict is *invalid*; if every reported condition is marked *unverifiable*, the verdict is *unverifiable*.

| Condition | If it fails | Reported only when these hold |
|---|---|---|
| `ldind_stack` | invalid | always |
| `ldind_address` | invalid | `ldind_stack` |
| `ldind_managed` | unverifiable | `ldind_stack` |
| `ldind_ref_not_generic` | invalid | `ldind_stack`, `ldind_managed` |
| `ldind_ref_reference` | unverifiable | `ldind_stack`, `ldind_managed` |
| `ldind_assignable` | unverifiable | `ldind_stack`, `ldind_managed` |

## Open points

Points raised against this rule that are not settled. The rule is a demonstration of the format and is to be replaced; each point is to be taken up when the rule is drafted again.

- The Correctness paragraph of §III.3.42 asks that ldind be used in a manner consistent with the type of the pointer. The rule states no such condition of validity. Finding F-001.
- The Description asks that the address be aligned for the type. The state the rule reads records no alignment, and no clause states the requirement.

## Open choices

A finding is an open question about how to read the sources. Its working choice is the answer the rules use until the question is ruled on. Clauses of this family's rule carry the working choices of the findings below. The list is made from the rule's lines and not from an outcome, so it can name a finding that a given accepted instruction does not depend on; section 14 of [the rule format](../../rule-format.md) lists the change that will mend this. Each entry lists the clauses that carry the choice:

- [F-001](../by-finding.md#f-001), through `ldind_address`, `ldind_assignable`
- [F-011](../by-finding.md#f-011), through `ldind_address`
