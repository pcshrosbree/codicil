# ldind

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

| | |
|---|---|
| Forms covered | `ldind.i1`, `ldind.u1`, `ldind.i2`, `ldind.u2`, `ldind.i4`, `ldind.u4`, `ldind.i8`, `ldind.u8`, `ldind.i`, `ldind.r4`, `ldind.r8`, `ldind.ref` |
| Parameterised by | the type named by the instruction |
| Described in | §III.3.42, whole section |
| Written by | One author, so far. Two further authors are each to draft this rule without seeing it or each other's draft. This one is then compared with their two drafts, as a third draft with no more weight than either. |

This is a worked rule, written to show [the rule format](../../rule-format.md). It is not yet the project's reading of the instruction.

## Clauses

One row for each clause of the rule (a clause is one named condition or step), in the order of the rule. **Line** is how the clause stands in the rule: a `bind` line finds a value that later lines use, a `test` line states a condition, a `note` line states something that always holds, and the `done` line gives the result. **Needs** lists the clauses that must hold before this one is checked. If several conditions fail, the verdict is **invalid** if any of them is marked invalid, and **unverifiable** otherwise (section 5 of [the rule format](../../rule-format.md)). **Rests on** is the weakest ground among the clause's sources; a working choice is the reading the rules use while a finding is open, and findings are explained under **Findings** below. **Lean** is the line that states the clause; a clause shared with other rules is stated in its group.

| Clause | Line | Kind | Needs | Statement | Sources | Rests on | Lean |
|---|---|---|---|---|---|---|---|
| <a id="ldind.stack"></a>`ldind.stack` | bind | condition; **invalid** if it fails |  | the stack holds at least one item, addr | §III.3.42, Stack Transition ([§III.3.42](../by-section.md#III.3.42))<br>§III.1.8, paragraph 5 ("Correct CIL generation always requires guaranteeing that the top items on the stack correspond to the types shown in the stack transition diagram.") ([§III.1.8](../by-section.md#III.1.8)) | the text | `.bind Clause.stack (top1 s.stack) fun (addr, rest) =>` |
| <a id="ldind.address"></a>`ldind.address` | test | condition; **invalid** if it fails | `ldind.stack` | addr is a managed pointer or a native int | §III.3.42, Description, paragraph 1 ([§III.3.42](../by-section.md#III.3.42))<br>Finding [F-011](../by-finding.md#f-011)<br>Finding [F-022](../by-finding.md#f-022) | a working choice under an open finding | `.test Clause.address (IsAddress R addr) <\|` |
| <a id="ldind.managed"></a>`ldind.managed` | bind | condition; **unverifiable** if it fails | `ldind.stack` | addr is a managed pointer, T& | §III.3.42, Verifiability, both paragraphs ([§III.3.42](../by-section.md#III.3.42)) | the text | `.bind Clause.managed (R.pointee addr) fun t =>` |
| <a id="ldind.refNotGeneric"></a>`ldind.refNotGeneric` | test | condition; **invalid** if it fails | `ldind.stack`, `ldind.managed` | for ldind.ref, T is not a generic parameter | §III.3.42, Correctness, sentence 2 ([§III.3.42](../by-section.md#III.3.42)) | the text | `.test Clause.refNotGeneric (type = .ref → R.isGenericParam t = false) <\|` |
| <a id="ldind.refReference"></a>`ldind.refReference` | test | condition; **unverifiable** if it fails | `ldind.stack`, `ldind.managed` | for ldind.ref, T is a reference type | §III.3.42, Verifiability, paragraph 1 ([§III.3.42](../by-section.md#III.3.42)) | the text | `.test Clause.refReference (type = .ref → R.isReference t = true) <\|` |
| <a id="ldind.assignable"></a>`ldind.assignable` | test | condition; **unverifiable** if it fails | `ldind.stack`, `ldind.managed` | for the other variants, T is assignable-to the type named by the instruction<br>**Left out.** The Correctness paragraph of §III.3.42 asks that ldind be used "in a manner consistent with the type of the pointer". No clause states that as a condition of validity: the standard gives no relation in which to state it, and the finding this clause cites records the question. The Description also asks that the address be aligned for the type; the state these rules read records no alignment, so no clause states that either. | §III.3.42, Verifiability, paragraph 2 ([§III.3.42](../by-section.md#III.3.42))<br>§III.3.42, Correctness, sentence 1 ([§III.3.42](../by-section.md#III.3.42))<br>Finding [F-027](../by-finding.md#f-027) | a working choice under an open finding | `.test Clause.assignable (type ≠ .ref → R.AssignableTo t (R.ofInd type)) <\|` |
| <a id="ldind.result"></a>`ldind.result` | done | defines the result | `ldind.stack`, `ldind.managed` | addr is popped; ldind.ref pushes the verification type of T, and the other variants push the intermediate type of the type named by the instruction | §III.3.42, Stack Transition ([§III.3.42](../by-section.md#III.3.42))<br>§III.3.42, Verifiability, both paragraphs ([§III.3.42](../by-section.md#III.3.42)) | the text | `.done Clause.result (.fallThrough (s.withStack (pushed R type t :: rest)))` |

The limit on the depth of the stack (§III.1.7.4) is not a clause of this rule. It belongs to the judgment on a whole method, which is not yet written.

## The rule as written

Each row of the table is a line of this rule. Where the rule uses a group of shared clauses, one line below may stand for several rows: the group's own lines state them.

```lean
def rule {Ty : Type} (R : Reads Ty) (type : IndType) (s : State Ty) :
    Rule Clause (Succ Ty) shape :=
  .bind Clause.stack (top1 s.stack) fun (addr, rest) =>
  .test Clause.address (IsAddress R addr) <|
  .bind Clause.managed (R.pointee addr) fun t =>
  .test Clause.refNotGeneric (type = .ref → R.isGenericParam t = false) <|
  .test Clause.refReference (type = .ref → R.isReference t = true) <|
  .test Clause.assignable (type ≠ .ref → R.AssignableTo t (R.ofInd type)) <|
  .done Clause.result (.fallThrough (s.withStack (pushed R type t :: rest)))
```

## Definitions the rule uses

Found by following the rule's own references: [`Ldind.IndType`](../definitions.md#Codicil.Ldind.IndType), [`Ldind.Reads`](../definitions.md#Codicil.Ldind.Reads), [`Ldind.IsAddress`](../definitions.md#Codicil.Ldind.IsAddress), [`Ldind.isAddress`](../definitions.md#Codicil.Ldind.isAddress), [`Ldind.pushed`](../definitions.md#Codicil.Ldind.pushed), [`top1`](../definitions.md#Codicil.top1), [`State`](../definitions.md#Codicil.State), [`State.withStack`](../definitions.md#Codicil.State.withStack), [`Succ`](../definitions.md#Codicil.Succ), [`Succ.fallThrough`](../definitions.md#Codicil.Succ.fallThrough).

## Where a validity clause needs a verifiability clause

If the verifiability clause fails, the validity clause is not checked, and the verdict is *unverifiable* although the instruction might also have been *invalid*. A theorem of the family's module proves that this list is complete.

- `ldind.refNotGeneric` needs `ldind.managed`.

One validity clause of this rule needs a verifiability clause. The condition that T is not a generic parameter is about T, the type addr points to. T exists only when addr is a managed pointer; for a native int address there is no T to test. So when addr is a native int the instruction is reported as unverifiable, and this condition is not checked.

## Open points

Points raised against this rule that are not settled. Each is to be taken up when the rule is drafted again.

- The Correctness paragraph of §III.3.42 asks that ldind be used in a manner consistent with the type of the pointer. The rule states no such condition of validity. Finding F-027.
- The Description asks that the address be aligned for the type. The state the rule reads records no alignment, and no clause states the requirement.

## Findings

A finding is an open question about how to read the sources. The clauses of this rule cite these findings. A rejection rests on the findings of the clauses that failed. An acceptance rests on those marked, which have a reading that would reject more.

- [F-011](../by-finding.md#f-011) (an acceptance rests on it): An unmanaged pointer on the stack has type native int, as stind says and as §I.12.1.1.1 and §I.8.7 together imply. ldind accepts as an address a managed pointer or a native int. Native int is the verification type of an unmanaged pointer type, and native int& is that of a managed pointer to one. The second of these follows a decision of the maintainer of 2026-12-21 on this working choice. Its ground: §I.12.1.1.1 translates an unmanaged pointer type into native unsigned int "for use by the VES"; rule 1 of the verification type (§I.8.7) gives native unsigned int the verification type native int; and rule 2 gives native int& for a managed pointer whose element has the reduced type native int. The letter of rule 2 does not give it. That rule is for "a managed pointer type S&" where the reduced type of S is one of the types it lists, and int32* is not one of them, so without the decision rule 3 applies, "Otherwise, the verification type is itself", and int32*& is its own verification type. The decision does not touch the reduced type, and so not the element type of an array. On the loads and stores: ldloca pushes a managed pointer to "the verification type (§I.8.7) of the local variable" (§III.3.44), which for a local variable of type int32* is native int&. That address may be stored to a local variable of type int32*& and to one of type native int&. ldarga and starg behave alike. A consequence of the decision: int32*& and int64*& have the same verification type, so a managed pointer to one unmanaged pointer type is pointer-element-compatible-with (§I.8.7.2) a managed pointer to any other (`unmanaged_byref_pointer`), and may be stored where the other is expected. The unmanaged pointer types themselves are related in the same way under this choice (`unmanaged_native_both`). The finding stays open for observation. Request OR-021 has cases on the stores, and request OR-016 has one on arithmetic. What follows about the other readings is said of a program in which no type is declared to implement, as an interface, an unmanaged pointer type or a managed pointer to one. The library's type of programs admits such a declaration, and no interface is such a type. There is one exception besides: where a generic parameter X is constrained to an unmanaged pointer type, or to a managed pointer to one, another reading may accept a store that this choice rejects. An example: take X whose only constraint is int32*, and a store of boxed X to a slot of type int32*. Under each other reading int32* is its own verification type, and rule 8 of verifier-assignable-to takes boxed X to it. Under this choice the slot has the verification type native int, and no rule takes boxed X to that (`boxed_param_unmanaged_constraint`). Whether a program may declare such a constraint is not settled; finding F-031 gives the passages of §II.9.11.
- [F-022](../by-finding.md#f-022): An addr that is neither a managed pointer nor a native int makes the instruction invalid: the Description names the types, among those tracked by the CLI, that the operand must have.
- [F-027](../by-finding.md#f-027) (an acceptance rests on it): A pointer to a type that is not assignable-to the type the instruction names makes ldind unverifiable. The requirement of the Correctness paragraph has no clause of its own, so such an ldind is reported as unverifiable even where another reading would call it invalid.
