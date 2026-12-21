# constrained

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

A worked rule, written to show [the rule format](../../rule-format.md). It is not yet the project's reading of this instruction.

| | |
|---|---|
| Forms covered | `constrained. thisType callvirt method` |
| Parameterised by | the type token and the method token |
| Described in | §III.2.1, whole section |
| Written by | One author. It is a third draft: when two authors have each drafted this rule without seeing it, it is to be compared with their drafts. |

## Clauses

Each clause is one named condition or step of the rule. **Line** is how the clause appears in the rule below. A `bind` line finds a value that later lines use. A `test` line states a condition. A `note` line, where a rule has one, states something that always holds. The `done` line gives the result. **Needs** lists the clauses that must hold before this one is checked.

| Clause | Line | Kind | Needs | Statement | Sources |
|---|---|---|---|---|---|
| `constrained_follows` | bind | condition; **invalid** if it fails |  | the prefix is immediately followed by a callvirt instruction<br>**Left out.** This clause accepts only callvirt. Under the Static Interface Methods heading cited, the augments document replaces the two sentences of §III.2.1 cited here, and permits the prefix on call and ldftn as well as on callvirt. The call and ldftn forms apply to a virtual static method of an interface. Covering them needs the rules for call and ldftn as the augments document amends them, and the project has not written those rules yet. Until it has, constrained. call is rejected here as invalid, and that is not what the sources say. A constrained. ldftn cannot be written at all: ldftn is not among the instructions written so far. | §III.2.1, Correctness, sentence 1<br>§III.2.1, Description, sentence 1<br>Augments, Static Interface Methods, “III.2.1, constrained. - (prefix) invoke a member on a value of a variable type (page 316)”, amending §III.2.1 |
| `constrained_type_token` | bind | condition; **invalid** if it fails | `constrained_follows` | thisType is a typedef, typeref or typespec token that refers to a type | §III.2.1, Correctness, sentence 2 |
| `constrained_method` | bind | condition; **invalid** if it fails | `constrained_follows`, `constrained_type_token` | method is a methoddef, methodref or methodspec token that refers to a method | §III.4.2, Description, paragraph beginning "method is a metadata token"<br>§III.4.2, Correctness, sentence 1 |
| `constrained_has_this` | test | condition; **invalid** if it fails | `constrained_follows`, `constrained_type_token`, `constrained_method` | the method takes a this pointer | §III.4.2, Description, paragraph beginning "The arguments are placed on the stack" ("The this pointer (always required for callvirt) shall be pushed first") |
| `constrained_accessible` | test | condition; **unverifiable** if it fails | `constrained_follows`, `constrained_type_token`, `constrained_method` | the method is accessible from the call site | §III.4.2, Verifiability, item (d)<br>§III.2.1, Verifiability, sentence 2 |
| `constrained_no_byref_return` | test | condition; **unverifiable** if it fails | `constrained_follows`, `constrained_type_token`, `constrained_method` | the method does not return a managed pointer | §III.1.8.1.2.1, paragraph after the table ("A method can be defined as returning a managed pointer, but calls upon such methods are not verifiable.") |
| `constrained_this` | test | condition; **unverifiable** if it fails | `constrained_follows`, `constrained_type_token`, `constrained_method` | boxed thisType is verifier-assignable-to the type the method belongs to | §III.2.1, Verifiability, sentence 3 ("This is equivalent to requiring that a boxed thisType must be a subclass of the class which method belongs to.")<br>§III.2.1, Verifiability, sentence 2 |
| `constrained_stack` | bind | condition; **invalid** if it fails | `constrained_follows`, `constrained_type_token`, `constrained_method` | the stack holds ptr, in the position of the this pointer, and one item for each parameter | §III.2.1, Stack Transition<br>§III.4.2, Stack Transition |
| `constrained_args` | test | condition; **unverifiable** if it fails | `constrained_follows`, `constrained_type_token`, `constrained_method`, `constrained_stack` | the type of each argument on the stack is verifier-assignable-to the type of the corresponding parameter | §III.4.2, Verifiability, item (c)<br>§III.2.1, Verifiability, sentence 2 |
| `constrained_ptr_byref` | bind | condition; **invalid** if it fails | `constrained_follows`, `constrained_type_token`, `constrained_method`, `constrained_stack` | ptr is a managed pointer | §III.2.1, Description, sentence 2 |
| `constrained_ptr_type` | test | condition; **unverifiable** if it fails | `constrained_follows`, `constrained_type_token`, `constrained_method`, `constrained_stack`, `constrained_ptr_byref` | ptr is a managed pointer to thisType | §III.2.1, Verifiability, sentence 1<br>§III.2.1, Description, sentence 2 |
| `constrained_result` | done | defines the result | `constrained_follows`, `constrained_type_token`, `constrained_method`, `constrained_stack`, `constrained_ptr_byref` | ptr and the arguments are popped; if the method returns a value, the intermediate type of its return type is pushed | §III.2.1, Stack Transition<br>§III.4.2, Stack Transition<br>§III.4.2, Description, paragraph beginning "callvirt pops the object"<br>§III.4.2, Verifiability, paragraph after item (d) |

## Rule

Read the rule from the top, one clause to a line. The names the rule uses are defined in [the definitions](../definitions.md).

```lean
def constrainedRule [DecidableEq Ty] (i : Instr) (s : State Ty) :
    Rule (Succ Ty) constrainedShape :=
  .bind .constrained_follows i.constrainedCallvirt? fun (typeToken, token) =>
  .bind .constrained_type_token (M.typeOf typeToken) fun thisType =>
  .bind .constrained_method (M.callee token) fun m =>
  .test .constrained_has_this (m.this.isSome = true) <|
  .test .constrained_accessible (m.accessible = true) <|
  .test .constrained_no_byref_return (NoByrefReturn T m) <|
  .test .constrained_this (T.VerifierAssignableTo (T.boxed thisType) m.owner) <|
  .bind .constrained_stack (popCall m.params.length s.stack) fun (ptr, args, rest) =>
  .test .constrained_args (Forall₂ T.VerifierAssignableTo args m.params) <|
  .bind .constrained_ptr_byref (T.pointee ptr) fun pointee =>
  .test .constrained_ptr_type (pointee = thisType) <|
  .done .constrained_result ⟨some ⟨(m.ret.map T.intermediate).toList ++ rest⟩, []⟩
```

## When the instruction is rejected

This table is derived from the rule, not written separately. A condition is reported as failed when it does not hold and every clause it needs does hold. If any reported condition is marked *invalid* below, the verdict is *invalid*; if every reported condition is marked *unverifiable*, the verdict is *unverifiable*.

| Condition | If it fails | Reported only when these hold |
|---|---|---|
| `constrained_follows` | invalid | always |
| `constrained_type_token` | invalid | `constrained_follows` |
| `constrained_method` | invalid | `constrained_follows`, `constrained_type_token` |
| `constrained_has_this` | invalid | `constrained_follows`, `constrained_type_token`, `constrained_method` |
| `constrained_accessible` | unverifiable | `constrained_follows`, `constrained_type_token`, `constrained_method` |
| `constrained_no_byref_return` | unverifiable | `constrained_follows`, `constrained_type_token`, `constrained_method` |
| `constrained_this` | unverifiable | `constrained_follows`, `constrained_type_token`, `constrained_method` |
| `constrained_stack` | invalid | `constrained_follows`, `constrained_type_token`, `constrained_method` |
| `constrained_args` | unverifiable | `constrained_follows`, `constrained_type_token`, `constrained_method`, `constrained_stack` |
| `constrained_ptr_byref` | invalid | `constrained_follows`, `constrained_type_token`, `constrained_method`, `constrained_stack` |
| `constrained_ptr_type` | unverifiable | `constrained_follows`, `constrained_type_token`, `constrained_method`, `constrained_stack`, `constrained_ptr_byref` |

## Open points

Points raised against this rule that are not settled. The rule is a demonstration of the format and is to be replaced; each point is to be taken up when the rule is drafted again.

- The augments document also permits the prefix on call and ldftn, for a virtual static method of an interface. The rule covers the callvirt form only: it rejects constrained. call, which is wrong for such a method, and constrained. ldftn cannot be written, since ldftn is not among the instructions written so far.
- The points against callvirt about a virtual method (finding F-019) and about family access apply here too.
- The rule asks that the type ptr points to be the same type as thisType. Whether §III.2.1 means identity of types, identity of verification types or the standard's pointer-element-compatible-with relation is to be settled, and recorded as a finding, when the type definitions are written.
- §III.1.8.1.2.2 allows a controlled-mutability managed pointer only in certain operand positions and calls every other use invalid. The placeholder types do not tell such a pointer from another managed pointer, so the rule states no such condition.

## Open choices

A finding is an open question about how to read the sources. Its working choice is the answer the rules use until the question is ruled on. Clauses of this family's rule carry the working choices of the findings below. The list is made from the rule's lines and not from an outcome, so it can name a finding that a given accepted instruction does not depend on; section 14 of [the rule format](../../rule-format.md) lists the change that will mend this. Each entry lists the clauses that carry the choice:

- [F-001](../by-finding.md#f-001), through `constrained_ptr_byref`, `constrained_ptr_type`, `constrained_args`
- [F-013](../by-finding.md#f-013), through `constrained_this`
- [F-019](../by-finding.md#f-019), through `constrained_method`
