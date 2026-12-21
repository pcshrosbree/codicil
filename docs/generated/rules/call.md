# call

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

| | |
|---|---|
| Forms covered | `call method` |
| Parameterised by | the method token |
| Described in | §III.3.19, whole section |
| Written by | One author, so far. Two further authors are each to draft this rule without seeing it or each other's draft. This one is then compared with their two drafts, as a third draft with no more weight than either. |

This is a worked rule, written to show [the rule format](../../rule-format.md). It is not yet the project's reading of the instruction.

## Clauses

One row for each clause of the rule (a clause is one named condition or step), in the order of the rule. **Line** is how the clause stands in the rule: a `bind` line finds a value that later lines use, a `test` line states a condition, a `note` line states something that always holds, and the `done` line gives the result. **Needs** lists the clauses that must hold before this one is checked. If several conditions fail, the verdict is **invalid** if any of them is marked invalid, and **unverifiable** otherwise (section 5 of [the rule format](../../rule-format.md)). **Rests on** is the weakest ground among the clause's sources; a working choice is the reading the rules use while a finding is open, and findings are explained under **Findings** below. **Lean** is the line that states the clause; a clause shared with other rules is stated in its group.

| Clause | Line | Kind | Needs | Statement | Sources | Rests on | Lean |
|---|---|---|---|---|---|---|---|
| <a id="call.token"></a>`call.token` | bind | condition; **invalid** if it fails |  | method is a methodref, methoddef or methodspec token that refers to a method | §III.3.19, Description, paragraph 1 ([§III.3.19](../by-section.md#III.3.19))<br>§III.3.19, Verifiability, item (a) ([§III.3.19](../by-section.md#III.3.19))<br>Finding [F-009](../by-finding.md#f-009) | a working choice under an open finding | `.bind Clause.token callee fun m =>` |
| <a id="call.accessible"></a>`call.accessible` | test | condition; **unverifiable** if it fails | `call.token` | the method is accessible from the call site | §III.3.19, Verifiability, item (d) ([§III.3.19](../by-section.md#III.3.19)) | the text | `.test Clause.accessible (m.accessible = true) <\|` |
| <a id="call.notAbstract"></a>`call.notAbstract` | test | condition; **invalid** if it fails | `call.token` | the method is not abstract | §II.15.2, the sentence beginning "Abstract virtual methods" ([§II.15.2](../by-section.md#II.15.2))<br>§II.3, the sentence beginning "Note that even if a program follows the syntax" ([§II.3](../by-section.md#II.3))<br>§III.3.19, Verifiability, item (e) ([§III.3.19](../by-section.md#III.3.19))<br>Finding [F-017](../by-finding.md#f-017) | a working choice under an open finding | `.test Clause.notAbstract (m.abstract = false) <\|` |
| <a id="call.calls.noByrefReturn"></a>`call.calls.noByrefReturn` | test | condition; **unverifiable** if it fails | `call.token` | the method does not return a managed pointer | §III.1.8.1.2.1, paragraph after the table, sentence 1 ("A method can be defined as returning a managed pointer, but calls upon such methods are not verifiable.") ([§III.1.8.1.2.1](../by-section.md#III.1.8.1.2.1))<br>Finding [F-023](../by-finding.md#f-023) | a working choice under an open finding | `.test (emb .noByrefReturn) (NoByrefReturn pointee m) next` |
| <a id="call.stack"></a>`call.stack` | bind | condition; **invalid** if it fails | `call.token` | the stack holds the this pointer, if the method requires one, and one item for each parameter | §III.3.19, Stack Transition ([§III.3.19](../by-section.md#III.3.19))<br>§III.3.19, Correctness, sentence 1 ([§III.3.19](../by-section.md#III.3.19)) | the text | `.bind Clause.stack (popN (arity m) s.stack) fun (actuals, rest) =>` |
| <a id="call.this"></a>`call.this` | test | condition; **unverifiable** if it fails | `call.token`, `call.stack` | the type of the this pointer on the stack is verifier-assignable-to the this type of the method's signature | §III.3.19, Verifiability, item (b) ([§III.3.19](../by-section.md#III.3.19))<br>Finding [F-001](../by-finding.md#f-001) | a working choice under an open finding | `.test Clause.this (ThisAssignable VerifierAssignableTo m actuals) <\|` |
| <a id="call.args"></a>`call.args` | test | condition; **unverifiable** if it fails | `call.token`, `call.stack` | the type of each argument on the stack is verifier-assignable-to the type of the corresponding parameter<br>**Left out.** The Correctness paragraph of §III.3.19 also asks for "the correct number and type of arguments". The number is the clause on the stack. No clause states what the correct type is as a condition of validity: finding F-001 says why. The augments document says that implicit argument coercion as defined in §III.1.6 does not match existing practice. It gives one example and no replacement wording, so there is nothing to apply. | §III.3.19, Verifiability, item (c) ([§III.3.19](../by-section.md#III.3.19))<br>§III.1.6, paragraph 2 ([§III.1.6](../by-section.md#III.1.6))<br>Finding [F-001](../by-finding.md#f-001) | a working choice under an open finding | `.test Clause.args (Forall₂ VerifierAssignableTo (actuals.drop (thisCount m)) m.params) <\|` |
| <a id="call.result"></a>`call.result` | done | defines the result | `call.token`, `call.stack` | the this pointer and the arguments are popped; if the method returns a value, the intermediate type of its return type is pushed | §III.3.19, Stack Transition ([§III.3.19](../by-section.md#III.3.19))<br>§III.3.19, Description, last paragraph ([§III.3.19](../by-section.md#III.3.19))<br>§III.3.19, Verifiability, paragraph after item (e) ([§III.3.19](../by-section.md#III.3.19)) | the text | `.done Clause.result (.fallThrough (s.withStack ((m.ret.map intermediate).toList ++ rest)))` |

The limit on the depth of the stack (§III.1.7.4) is not a clause of this rule. It belongs to the judgment on a whole method, which is not yet written.

## The rule as written

Each row of the table is a line of this rule. Where the rule uses a group of shared clauses, one line below may stand for several rows: the group's own lines state them.

```lean
def rule {Ty : Type} (pointee : Ty → Option Ty) (VerifierAssignableTo : Ty → Ty → Prop)
    [DecidableRel VerifierAssignableTo] (intermediate : Ty → Ty) (callee : Option (Callee Ty))
    (s : State Ty) : Rule Clause (Succ Ty) shape :=
  .bind Clause.token callee fun m =>
  .test Clause.accessible (m.accessible = true) <|
  .test Clause.notAbstract (m.abstract = false) <|
  noByrefReturnLine Clause.calls pointee m <|
  .bind Clause.stack (popN (arity m) s.stack) fun (actuals, rest) =>
  .test Clause.this (ThisAssignable VerifierAssignableTo m actuals) <|
  .test Clause.args (Forall₂ VerifierAssignableTo (actuals.drop (thisCount m)) m.params) <|
  .done Clause.result (.fallThrough (s.withStack ((m.ret.map intermediate).toList ++ rest)))
```

## Definitions the rule uses

Found by following the rule's own references: [`Call.thisCount`](../definitions.md#Codicil.Call.thisCount), [`Call.arity`](../definitions.md#Codicil.Call.arity), [`Call.ThisAssignable`](../definitions.md#Codicil.Call.ThisAssignable), [`Call.thisAssignable`](../definitions.md#Codicil.Call.thisAssignable), [`Calls.Callee`](../definitions.md#Codicil.Calls.Callee), [`Calls.Forall₂`](../definitions.md#Codicil.Calls.Forall₂), [`Calls.all2`](../definitions.md#Codicil.Calls.all2), [`Calls.NoByrefReturn`](../definitions.md#Codicil.Calls.NoByrefReturn), [`Calls.noByrefReturn`](../definitions.md#Codicil.Calls.noByrefReturn), [`Calls.noByrefReturnLine`](../definitions.md#Codicil.Calls.noByrefReturnLine), [`popN`](../definitions.md#Codicil.popN), [`State`](../definitions.md#Codicil.State), [`State.withStack`](../definitions.md#Codicil.State.withStack), [`Succ`](../definitions.md#Codicil.Succ), [`Succ.fallThrough`](../definitions.md#Codicil.Succ.fallThrough).

## Open points

Points raised against this rule that are not settled. Each is to be taken up when the rule is drafted again.

- The Correctness paragraph of §III.3.19 asks for arguments of the correct type. The rule states no condition of validity on the type of an argument. Finding F-001 says why, and gives the reading under which a wrong argument type is invalid.
- §III.3.19 says that a global method shall be static. The rule does not read whether the method is global.
- The rule covers the typical use of call only. Constructors, the tail. prefix and the restriction on calling a non-final virtual method are not covered.
- Whether the method is accessible is read as one fact about the method. For family access, §I.8.5.3.2 adds a requirement for verifiable code on the item the member is accessed through, and the rule does not state it.
- §I.12.4.1.4 says that for a method on an object the this pointer is an object reference, and §I.12.3.2.1 that a managed pointer may not be passed where an unmanaged pointer is required. Table II.2 marks a call to an instance method of an interface invalid. The rule states none of these as a condition of validity. Finding F-001 records the first two.
- §III.1.8.1.2.2 allows a controlled-mutability managed pointer only in certain operand positions and calls every other use invalid. The placeholder types do not tell such a pointer from another managed pointer, so the rule states no such condition.

## Findings

A finding is an open question about how to read the sources. The clauses of this rule cite these findings. A rejection rests on the findings of the clauses that failed. An acceptance rests on those marked, which have a reading that would reject more.

- [F-009](../by-finding.md#f-009): A token that does not refer to a method makes the call invalid.
- [F-017](../by-finding.md#f-017): A call instruction whose method is abstract is invalid.
- [F-023](../by-finding.md#f-023): The first sentence after the table in §III.1.8.1.2.1 governs: a call to a method that returns a managed pointer is unverifiable.
- [F-001](../by-finding.md#f-001): A this pointer or an argument that is not verifier-assignable-to what the method's signature asks for makes the call unverifiable. The requirements on type that the Correctness paragraphs state in general words have no clause of their own, so such a call is reported as unverifiable even where the other reading of those paragraphs would make it invalid.
