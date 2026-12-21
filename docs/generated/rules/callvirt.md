# callvirt

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

A worked rule, written to show [the rule format](../../rule-format.md). It is not yet the project's reading of this instruction.

| | |
|---|---|
| Forms covered | `callvirt method` |
| Parameterised by | the method token |
| Described in | §III.4.2, whole section |
| Written by | One author. It is a third draft: when two authors have each drafted this rule without seeing it, it is to be compared with their drafts. |

## Clauses

Each clause is one named condition or step of the rule. **Line** is how the clause appears in the rule below. A `bind` line finds a value that later lines use. A `test` line states a condition. A `note` line, where a rule has one, states something that always holds. The `done` line gives the result. **Needs** lists the clauses that must hold before this one is checked.

| Clause | Line | Kind | Needs | Statement | Sources |
|---|---|---|---|---|---|
| `callvirt_token` | bind | condition; **invalid** if it fails |  | method is a methoddef, methodref or methodspec token that refers to a method | §III.4.2, Description, paragraph beginning "method is a metadata token"<br>§III.4.2, Correctness, sentence 1 |
| `callvirt_has_this` | bind | condition; **invalid** if it fails | `callvirt_token` | the method takes a this pointer | §III.4.2, Description, paragraph beginning "The arguments are placed on the stack" ("The this pointer (always required for callvirt) shall be pushed first") |
| `callvirt_accessible` | test | condition; **unverifiable** if it fails | `callvirt_token`, `callvirt_has_this` | the method is accessible from the call site | §III.4.2, Verifiability, item (d) |
| `callvirt_no_byref_return` | test | condition; **unverifiable** if it fails | `callvirt_token`, `callvirt_has_this` | the method does not return a managed pointer | §III.1.8.1.2.1, paragraph after the table ("A method can be defined as returning a managed pointer, but calls upon such methods are not verifiable.") |
| `callvirt_stack` | bind | condition; **invalid** if it fails | `callvirt_token`, `callvirt_has_this` | the stack holds obj and one item for each parameter | §III.4.2, Stack Transition<br>§III.4.2, Correctness, sentence 1 |
| `callvirt_this` | test | condition; **unverifiable** if it fails | `callvirt_token`, `callvirt_has_this`, `callvirt_stack` | the type of obj is verifier-assignable-to the this type of the method's signature | §III.4.2, Verifiability, item (b) |
| `callvirt_args` | test | condition; **unverifiable** if it fails | `callvirt_token`, `callvirt_has_this`, `callvirt_stack` | the type of each argument on the stack is verifier-assignable-to the type of the corresponding parameter | §III.4.2, Verifiability, item (c)<br>§III.1.6, paragraph 2 |
| `callvirt_result` | done | defines the result | `callvirt_token`, `callvirt_has_this`, `callvirt_stack` | obj and the arguments are popped; if the method returns a value, the intermediate type of its return type is pushed | §III.4.2, Stack Transition<br>§III.4.2, Description, paragraph beginning "callvirt pops the object"<br>§III.4.2, Verifiability, paragraph after item (d) |

## Rule

Read the rule from the top, one clause to a line. The names the rule uses are defined in [the definitions](../definitions.md).

```lean
def callvirtRule (token : Nat) (s : State Ty) : Rule (Succ Ty) callvirtShape :=
  .bind .callvirt_token (M.callee token) fun m =>
  .bind .callvirt_has_this m.this fun thisType =>
  .test .callvirt_accessible (m.accessible = true) <|
  .test .callvirt_no_byref_return (NoByrefReturn T m) <|
  .bind .callvirt_stack (popCall m.params.length s.stack) fun (obj, args, rest) =>
  .test .callvirt_this (T.VerifierAssignableTo obj thisType) <|
  .test .callvirt_args (Forall₂ T.VerifierAssignableTo args m.params) <|
  .done .callvirt_result ⟨some ⟨(m.ret.map T.intermediate).toList ++ rest⟩, []⟩
```

## When the instruction is rejected

This table is derived from the rule, not written separately. A condition is reported as failed when it does not hold and every clause it needs does hold. If any reported condition is marked *invalid* below, the verdict is *invalid*; if every reported condition is marked *unverifiable*, the verdict is *unverifiable*.

| Condition | If it fails | Reported only when these hold |
|---|---|---|
| `callvirt_token` | invalid | always |
| `callvirt_has_this` | invalid | `callvirt_token` |
| `callvirt_accessible` | unverifiable | `callvirt_token`, `callvirt_has_this` |
| `callvirt_no_byref_return` | unverifiable | `callvirt_token`, `callvirt_has_this` |
| `callvirt_stack` | invalid | `callvirt_token`, `callvirt_has_this` |
| `callvirt_this` | unverifiable | `callvirt_token`, `callvirt_has_this`, `callvirt_stack` |
| `callvirt_args` | unverifiable | `callvirt_token`, `callvirt_has_this`, `callvirt_stack` |

## Open points

Points raised against this rule that are not settled. The rule is a demonstration of the format and is to be replaced; each point is to be taken up when the rule is drafted again.

- Partition II says that callvirt shall not be used with unboxed value types. The rule has no condition about value types. Finding F-018.
- §I.12.4.1.3 says that the method token shall refer to a virtual method on a class that is a direct ancestor of the class of the first argument. The rule does not require the method to be virtual. Finding F-019.
- The Correctness paragraph of §III.4.2 asks that the values on the stack correspond to the types of the parameters. The rule states no condition of validity on the type of an argument. Finding F-001.
- Family access, the kind of the this pointer and the direction of pointer arguments: as for call.
- §III.1.8.1.2.2 allows a controlled-mutability managed pointer only in certain operand positions and calls every other use invalid. The placeholder types do not tell such a pointer from another managed pointer, so the rule states no such condition.

## Open choices

A finding is an open question about how to read the sources. Its working choice is the answer the rules use until the question is ruled on. Clauses of this family's rule carry the working choices of the findings below. The list is made from the rule's lines and not from an outcome, so it can name a finding that a given accepted instruction does not depend on; section 14 of [the rule format](../../rule-format.md) lists the change that will mend this. Each entry lists the clauses that carry the choice:

- [F-001](../by-finding.md#f-001), through `callvirt_this`, `callvirt_args`
- [F-018](../by-finding.md#f-018), through `callvirt_this`
- [F-019](../by-finding.md#f-019), through `callvirt_token`
