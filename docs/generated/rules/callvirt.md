# callvirt

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

| | |
|---|---|
| Forms covered | `callvirt method` |
| Parameterised by | the method token |
| Described in | §III.4.2, whole section |
| Written by | One author, so far. Two further authors are each to draft this rule without seeing it or each other's draft. This one is then compared with their two drafts, as a third draft with no more weight than either. |

This is a worked rule, written to show [the rule format](../../rule-format.md). It is not yet the project's reading of the instruction.

## Clauses

One row for each clause of the rule (a clause is one named condition or step), in the order of the rule. **Line** is how the clause stands in the rule: a `bind` line finds a value that later lines use, a `test` line states a condition, a `note` line states something that always holds, and the `done` line gives the result. **Needs** lists the clauses that must hold before this one is checked. If several conditions fail, the verdict is **invalid** if any of them is marked invalid, and **unverifiable** otherwise (section 5 of [the rule format](../../rule-format.md)). **Rests on** is the weakest ground among the clause's sources; a working choice is the reading the rules use while a finding is open, and findings are explained under **Findings** below. **Lean** is the line that states the clause; a clause shared with other rules is stated in its group.

| Clause | Line | Kind | Needs | Statement | Sources | Rests on | Lean |
|---|---|---|---|---|---|---|---|
| <a id="callvirt.calls.method"></a>`callvirt.calls.method` | bind | condition; **invalid** if it fails |  | method is a methoddef, methodref or methodspec token that refers to a method | §III.4.2, Description, paragraph beginning "method is a metadata token" ([§III.4.2](../by-section.md#III.4.2))<br>§III.4.2, Correctness, sentence 1 ([§III.4.2](../by-section.md#III.4.2))<br>Finding [F-019](../by-finding.md#f-019) | a working choice under an open finding | `.bind (emb .method) callee fun m =>` |
| <a id="callvirt.calls.hasThis"></a>`callvirt.calls.hasThis` | bind | condition; **invalid** if it fails | `callvirt.calls.method` | the method takes a this pointer | §III.4.2, Description, paragraph beginning "The arguments are placed on the stack" ("The this pointer (always required for callvirt) shall be pushed first") ([§III.4.2](../by-section.md#III.4.2)) | the text | `.bind (emb .hasThis) m.this fun thisType =>` |
| <a id="callvirt.calls.accessible"></a>`callvirt.calls.accessible` | test | condition; **unverifiable** if it fails | `callvirt.calls.method`, `callvirt.calls.hasThis` | the method is accessible from the call site | §III.4.2, Verifiability, item (d) ([§III.4.2](../by-section.md#III.4.2)) | the text | `.test (emb .accessible) (m.accessible = true) <\|` |
| <a id="callvirt.calls.noByrefReturn"></a>`callvirt.calls.noByrefReturn` | test | condition; **unverifiable** if it fails | `callvirt.calls.method`, `callvirt.calls.hasThis` | the method does not return a managed pointer | §III.1.8.1.2.1, paragraph after the table, sentence 1 ("A method can be defined as returning a managed pointer, but calls upon such methods are not verifiable.") ([§III.1.8.1.2.1](../by-section.md#III.1.8.1.2.1))<br>Finding [F-023](../by-finding.md#f-023) | a working choice under an open finding | `.test (emb .noByrefReturn) (NoByrefReturn pointee m) <\|` |
| <a id="callvirt.stack"></a>`callvirt.stack` | bind | condition; **invalid** if it fails | `callvirt.calls.method`, `callvirt.calls.hasThis` | the stack holds obj and one item for each parameter | §III.4.2, Stack Transition ([§III.4.2](../by-section.md#III.4.2))<br>§III.4.2, Correctness, sentence 1 ([§III.4.2](../by-section.md#III.4.2)) | the text | `.bind Clause.stack (popCall m.params.length s.stack) fun (obj, args, rest) =>` |
| <a id="callvirt.this"></a>`callvirt.this` | test | condition; **unverifiable** if it fails | `callvirt.calls.method`, `callvirt.calls.hasThis`, `callvirt.stack` | the type of obj is verifier-assignable-to the this type of the method's signature | §III.4.2, Verifiability, item (b) ([§III.4.2](../by-section.md#III.4.2))<br>Finding [F-001](../by-finding.md#f-001)<br>Finding [F-018](../by-finding.md#f-018) | a working choice under an open finding | `.test Clause.this (VerifierAssignableTo obj thisType) <\|` |
| <a id="callvirt.calls.args"></a>`callvirt.calls.args` | test | condition; **unverifiable** if it fails | `callvirt.calls.method`, `callvirt.calls.hasThis`, `callvirt.stack` | the type of each argument on the stack is verifier-assignable-to the type of the corresponding parameter<br>**Left out.** The Correctness paragraph of §III.4.2 also asks that "the values on the stack correspond to the types of the parameters of the method being called". No clause states that as a condition of validity: finding F-001 says why. The augments document says that implicit argument coercion as defined in §III.1.6 does not match existing practice. It gives one example and no replacement wording, so there is nothing to apply. | §III.4.2, Verifiability, item (c) ([§III.4.2](../by-section.md#III.4.2))<br>§III.1.6, paragraph 2 ([§III.1.6](../by-section.md#III.1.6))<br>Finding [F-001](../by-finding.md#f-001) | a working choice under an open finding | `.test (emb .args) (Forall₂ VerifierAssignableTo args params) next` |
| <a id="callvirt.result"></a>`callvirt.result` | done | defines the result | `callvirt.calls.method`, `callvirt.calls.hasThis`, `callvirt.stack` | obj and the arguments are popped; if the method returns a value, the intermediate type of its return type is pushed | §III.4.2, Stack Transition ([§III.4.2](../by-section.md#III.4.2))<br>§III.4.2, Description, paragraph beginning "callvirt pops the object" ([§III.4.2](../by-section.md#III.4.2))<br>§III.4.2, Verifiability, paragraph after item (d) ([§III.4.2](../by-section.md#III.4.2)) | the text | `.done Clause.result (.fallThrough (s.withStack ((m.ret.map intermediate).toList ++ rest)))` |

The limit on the depth of the stack (§III.1.7.4) is not a clause of this rule. It belongs to the judgment on a whole method, which is not yet written.

## The rule as written

Each row of the table is a line of this rule. Where the rule uses a group of shared clauses, one line below may stand for several rows: the group's own lines state them.

```lean
def rule {Ty : Type} (pointee : Ty → Option Ty) (VerifierAssignableTo : Ty → Ty → Prop)
    [DecidableRel VerifierAssignableTo] (intermediate : Ty → Ty) (callee : Option (Callee Ty))
    (s : State Ty) : Rule Clause (Succ Ty) shape :=
  methodLines Clause.calls pointee callee fun m thisType =>
  .bind Clause.stack (popCall m.params.length s.stack) fun (obj, args, rest) =>
  .test Clause.this (VerifierAssignableTo obj thisType) <|
  argsLine Clause.calls VerifierAssignableTo args m.params <|
  .done Clause.result (.fallThrough (s.withStack ((m.ret.map intermediate).toList ++ rest)))
```

## Definitions the rule uses

Found by following the rule's own references: [`Calls.Callee`](../definitions.md#Codicil.Calls.Callee), [`Calls.Forall₂`](../definitions.md#Codicil.Calls.Forall₂), [`Calls.all2`](../definitions.md#Codicil.Calls.all2), [`Calls.NoByrefReturn`](../definitions.md#Codicil.Calls.NoByrefReturn), [`Calls.noByrefReturn`](../definitions.md#Codicil.Calls.noByrefReturn), [`Calls.methodLines`](../definitions.md#Codicil.Calls.methodLines), [`Calls.argsLine`](../definitions.md#Codicil.Calls.argsLine), [`top2`](../definitions.md#Codicil.top2), [`popN`](../definitions.md#Codicil.popN), [`popCall`](../definitions.md#Codicil.popCall), [`State`](../definitions.md#Codicil.State), [`State.withStack`](../definitions.md#Codicil.State.withStack), [`Succ`](../definitions.md#Codicil.Succ), [`Succ.fallThrough`](../definitions.md#Codicil.Succ.fallThrough).

## Open points

Points raised against this rule that are not settled. Each is to be taken up when the rule is drafted again.

- Partition II says that callvirt shall not be used with unboxed value types. The rule has no condition about value types. Finding F-018.
- §I.12.4.1.3 says that the method token shall refer to a virtual method on a class that is a direct ancestor of the class of the first argument. The rule does not require the method to be virtual. Finding F-019.
- The Correctness paragraph of §III.4.2 asks that the values on the stack correspond to the types of the parameters. The rule states no condition of validity on the type of an argument. Finding F-001.
- Family access, the kind of the this pointer and the direction of pointer arguments: as for call.
- §III.1.8.1.2.2 allows a controlled-mutability managed pointer only in certain operand positions and calls every other use invalid. The placeholder types do not tell such a pointer from another managed pointer, so the rule states no such condition.

## Findings

A finding is an open question about how to read the sources. The clauses of this rule cite these findings. A rejection rests on the findings of the clauses that failed. An acceptance rests on those marked, which have a reading that would reject more.

- [F-019](../by-finding.md#f-019) (an acceptance rests on it): §III.4.2 is followed: the method need not be virtual. Whether the method belongs to a type that the first argument's type derives from or implements is left to the condition on the type of obj.
- [F-023](../by-finding.md#f-023): The first sentence after the table in §III.1.8.1.2.1 governs: a call to a method that returns a managed pointer is unverifiable.
- [F-001](../by-finding.md#f-001): A this pointer or an argument that is not verifier-assignable-to what the method's signature asks for makes the call unverifiable. The requirements on type that the Correctness paragraphs state in general words have no clause of their own, so such a call is reported as unverifiable even where the other reading of those paragraphs would make it invalid.
- [F-018](../by-finding.md#f-018) (an acceptance rests on it): The rule for callvirt has no condition about value types. It accepts a call whose obj is verifier-assignable-to the this type of the method's signature, which the rule is given. §I.8.6.1.5 says what that type is for a method of a value type T whose signature does not state it: a managed pointer to T if the method is not virtual, and boxed T if it is. What the body of such a method is coded to expect is a separate matter. §II.13.3 says that it is a managed pointer to the unboxed value type, and that the CLI converts a boxed value type to such a pointer when it is passed as this to a virtual method that the value type implements.
