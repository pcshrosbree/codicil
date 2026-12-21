# call

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

A worked rule, written to show [the rule format](../../rule-format.md). It is not yet the project's reading of this instruction.

| | |
|---|---|
| Forms covered | `call method` |
| Parameterised by | the method token |
| Described in | §III.3.19, whole section |
| Written by | One author. It is a third draft: when two authors have each drafted this rule without seeing it, it is to be compared with their drafts. |

## Clauses

Each clause is one named condition or step of the rule. **Line** is how the clause appears in the rule below. A `bind` line finds a value that later lines use. A `test` line states a condition. A `note` line, where a rule has one, states something that always holds. The `done` line gives the result. **Needs** lists the clauses that must hold before this one is checked.

| Clause | Line | Kind | Needs | Statement | Sources |
|---|---|---|---|---|---|
| `call_token` | bind | condition; **invalid** if it fails |  | method is a methodref, methoddef or methodspec token that refers to a method | §III.3.19, Description, paragraph 1<br>§III.3.19, Verifiability, item (a)<br>A choice the sources do not make. Open question: Item (a) stands in the Verifiability paragraph, which states requirements of correct CIL as well as conditions of verification, and does not say which this is. This reading makes it a requirement of correct CIL, because the Description defines call only for a token that names a method. Finding F-009. Is that right? |
| `call_accessible` | test | condition; **unverifiable** if it fails | `call_token` | the method is accessible from the call site | §III.3.19, Verifiability, item (d) |
| `call_not_abstract` | test | condition; **invalid** if it fails | `call_token` | the method is not abstract | §II.15.2, the sentence beginning "Abstract virtual methods"<br>§II.3, the sentence beginning "Note that even if a program follows the syntax"<br>§III.3.19, Verifiability, item (e)<br>A choice the sources do not make. Open question: Item (e) stands in the Verifiability paragraph, which states requirements of correct CIL as well as conditions of verification, and does not say which this is. This reading makes it a requirement of correct CIL, because §II.15.2 says that an abstract virtual method shall be called only with callvirt. Finding F-017. Is that right? |
| `call_no_byref_return` | test | condition; **unverifiable** if it fails | `call_token` | the method does not return a managed pointer | §III.1.8.1.2.1, paragraph after the table ("A method can be defined as returning a managed pointer, but calls upon such methods are not verifiable.") |
| `call_stack` | bind | condition; **invalid** if it fails | `call_token` | the stack holds the this pointer, if the method requires one, and one item for each parameter | §III.3.19, Stack Transition<br>§III.3.19, Correctness, sentence 1 |
| `call_this` | test | condition; **unverifiable** if it fails | `call_token`, `call_stack` | the type of the this pointer on the stack is verifier-assignable-to the this type of the method's signature | §III.3.19, Verifiability, item (b) |
| `call_args` | test | condition; **unverifiable** if it fails | `call_token`, `call_stack` | the type of each argument on the stack is verifier-assignable-to the type of the corresponding parameter<br>**Left out.** The Correctness paragraph of §III.3.19 also asks for "the correct number and type of arguments". The number is the clause call_stack. No clause states what the correct type is as a condition of validity: finding F-001 says why. | §III.3.19, Verifiability, item (c)<br>§III.1.6, paragraph 2 |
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
| `call_not_abstract` | invalid | `call_token` |
| `call_no_byref_return` | unverifiable | `call_token` |
| `call_stack` | invalid | `call_token` |
| `call_this` | unverifiable | `call_token`, `call_stack` |
| `call_args` | unverifiable | `call_token`, `call_stack` |

## Open points

Points raised against this rule that are not settled. The rule is a demonstration of the format and is to be replaced; each point is to be taken up when the rule is drafted again.

- The Correctness paragraph of §III.3.19 asks for arguments of the correct type. The rule states no condition of validity on the type of an argument. Finding F-001 says why, and gives the reading under which a wrong argument type is invalid.
- §III.3.19 says that a global method shall be static. The rule does not read whether the method is global.
- The rule covers the typical use of call only. Constructors, the tail. prefix and the restriction on calling a non-final virtual method are not covered.
- Whether the method is accessible is read as one fact about the method. For family access, §I.8.5.3.2 adds a requirement for verifiable code on the item the member is accessed through, and the rule does not state it.
- §I.12.4.1.4 says that for a method on an object the this pointer is an object reference, and §I.12.3.2.1 that a managed pointer may not be passed where an unmanaged pointer is required. Table II.2 marks a call to an instance method of an interface invalid. The rule states none of these as a condition of validity. Finding F-001 records the first two.
- §III.1.8.1.2.2 allows a controlled-mutability managed pointer only in certain operand positions and calls every other use invalid. The placeholder types do not tell such a pointer from another managed pointer, so the rule states no such condition.

## Open choices

A finding is an open question about how to read the sources. Its working choice is the answer the rules use until the question is ruled on. Clauses of this family's rule carry the working choices of the findings below. The list is made from the rule's lines and not from an outcome, so it can name a finding that a given accepted instruction does not depend on; section 14 of [the rule format](../../rule-format.md) lists the change that will mend this. Each entry lists the clauses that carry the choice:

- [F-001](../by-finding.md#f-001), through `call_this`, `call_args`
- [F-009](../by-finding.md#f-009), through `call_token`
- [F-017](../by-finding.md#f-017), through `call_not_abstract`
