# call

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

A worked rule, written to show [the rule format](../../rule-format.md). It is not yet the project's reading of this instruction.

| | |
|---|---|
| Forms covered | `call method` |
| Parameterised by | the method token |
| Described in | §III.3.19, whole section |

## Clauses

Each clause is one named condition or step of the rule. **Line** is how the clause appears in the rule below. A `bind` line finds a value that later lines use. A `test` line states a condition. A `note` line, where a rule has one, states something that always holds. The `done` line gives the result. **Needs** lists the clauses that must hold before this one is checked.

| Clause | Line | Kind | Needs | Statement | Sources |
|---|---|---|---|---|---|
| `call_token` | bind | condition; **invalid** if it fails |  | method is a methodref, methoddef or methodspec token that refers to a method | §III.3.19, Description, paragraph 1<br>§III.3.19, Verifiability, item (a)<br>Convention, not in the sources. Open question: Item (a) is listed among the things verification checks, which read alone would make a bad token unverifiable. This reading makes it invalid, because the Description defines call only for a token that names a method. Which is it? |
| `call_accessible` | test | condition; **unverifiable** if it fails | `call_token` | the method is accessible from the call site | §III.3.19, Verifiability, item (d) |
| `call_not_abstract` | test | condition; **unverifiable** if it fails | `call_token` | the method is not abstract | §III.3.19, Verifiability, item (e) |
| `call_no_byref_return` | test | condition; **unverifiable** if it fails | `call_token` | the method does not return a managed pointer | §III.1.8.1.2.1, paragraph after the table ("A method can be defined as returning a managed pointer, but calls upon such methods are not verifiable.") |
| `call_stack` | bind | condition; **invalid** if it fails | `call_token` | the stack holds the this pointer, if the method requires one, and one item for each parameter | §III.3.19, Stack Transition<br>§III.3.19, Correctness, sentence 1 |
| `call_this` | test | condition; **unverifiable** if it fails | `call_token`, `call_stack` | the type of the this pointer on the stack is verifier-assignable-to the this type of the method's signature | §III.3.19, Verifiability, item (b) |
| `call_args` | test | condition; **unverifiable** if it fails | `call_token`, `call_stack` | the type of each argument on the stack is verifier-assignable-to the type of the corresponding parameter | §III.3.19, Verifiability, item (c)<br>§III.1.6, paragraph 2 |
| `call_result` | done | defines the result | `call_token`, `call_stack` | the this pointer and the arguments are popped; if the method returns a value, the intermediate type of its return type is pushed | §III.3.19, Stack Transition<br>§III.3.19, Description, last paragraph<br>§III.3.19, Verifiability, paragraph after item (e) |

## Rule

Read the rule from the top, one clause to a line. The names the rule uses are defined in [the definitions](../definitions.md).

```lean
def callRule (token : Nat) (s : State Ty) : Rule (Succ Ty) callShape :=
  .bind .call_token (M.callee token) fun m =>
  .test .call_accessible (m.accessible = true) <|
  .test .call_not_abstract (m.abstract = false) <|
  .test .call_no_byref_return (NoByrefReturn T m) <|
  .bind .call_stack (popN m.arity s.stack) fun (actuals, rest) =>
  .test .call_this (ThisAssignable T m actuals) <|
  .test .call_args (Forall₂ T.VerifierAssignableTo (actuals.drop m.thisCount) m.params) <|
  .done .call_result ⟨some ⟨(m.ret.map T.intermediate).toList ++ rest⟩, []⟩
```

## When the instruction is rejected

This table is derived from the rule, not written separately. A condition is reported as failed when it does not hold and every clause it needs does hold. If any reported condition is marked *invalid* below, the verdict is *invalid*; if every reported condition is marked *unverifiable*, the verdict is *unverifiable*.

| Condition | If it fails | Reported only when these hold |
|---|---|---|
| `call_token` | invalid | always |
| `call_accessible` | unverifiable | `call_token` |
| `call_not_abstract` | unverifiable | `call_token` |
| `call_no_byref_return` | unverifiable | `call_token` |
| `call_stack` | invalid | `call_token` |
| `call_this` | unverifiable | `call_token`, `call_stack` |
| `call_args` | unverifiable | `call_token`, `call_stack` |

## Open choices

A finding is an open question about how to read the sources. Its working choice is the answer the rules use until the question is ruled on. An accepted instruction of this family rests on the working choices of these findings. Each entry lists the clauses that carry the choice:

- [F-001](../by-finding.md#f-001), through `call_this`, `call_args`
- [F-009](../by-finding.md#f-009), through `call_token`
