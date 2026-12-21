# stloc

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

| | |
|---|---|
| Forms covered | `stloc indx`, `stloc.s indx`, `stloc.0`, `stloc.1`, `stloc.2`, `stloc.3` |
| Parameterised by | the index of the local variable |
| Described in | §III.3.63, whole section |
| Written by | One author, so far. Two further authors are each to draft this rule without seeing it or each other's draft. This one is then compared with their two drafts, as a third draft with no more weight than either. |

This is a worked rule, written to show [the rule format](../../rule-format.md). It is not yet the project's reading of the instruction.

## Clauses

One row for each clause of the rule (a clause is one named condition or step), in the order of the rule. **Line** is how the clause stands in the rule: a `bind` line finds a value that later lines use, a `test` line states a condition, a `note` line states something that always holds, and the `done` line gives the result. **Needs** lists the clauses that must hold before this one is checked. If several conditions fail, the verdict is **invalid** if any of them is marked invalid, and **unverifiable** otherwise (section 5 of [the rule format](../../rule-format.md)). **Rests on** is the weakest ground among the clause's sources; a working choice is the reading the rules use while a finding is open, and findings are explained under **Findings** below. **Lean** is the line that states the clause; a clause shared with other rules is stated in its group.

| Clause | Line | Kind | Needs | Statement | Sources | Rests on | Lean |
|---|---|---|---|---|---|---|---|
| <a id="stloc.range"></a>`stloc.range` | test | condition; **invalid** if it fails |  | indx is at most 65534 | §III.3.63, Correctness, sentence 2 ([§III.3.63](../by-section.md#III.3.63)) | the text | `.test Clause.range (indx ≤ 65534) <\|` |
| <a id="stloc.stack"></a>`stloc.stack` | bind | condition; **invalid** if it fails |  | the stack holds at least one item, value | §III.3.63, Stack Transition ([§III.3.63](../by-section.md#III.3.63))<br>§III.1.8, paragraph 5 ("Correct CIL generation always requires guaranteeing that the top items on the stack correspond to the types shown in the stack transition diagram.") ([§III.1.8](../by-section.md#III.1.8)) | the text | `.bind Clause.stack (top1 s.stack) fun (value, rest) =>` |
| <a id="stloc.index"></a>`stloc.index` | bind | condition; **invalid** if it fails | `stloc.stack` | indx is the index of a local variable of the method | §III.3.63, Correctness, sentence 1 ([§III.3.63](../by-section.md#III.3.63)) | the text | `.bind Clause.index locals[indx]? fun t =>` |
| <a id="stloc.assignable"></a>`stloc.assignable` | test | condition; **unverifiable** if it fails | `stloc.stack`, `stloc.index` | the type of value is verifier-assignable-to the type of the local variable | §III.3.63, Verifiability ([§III.3.63](../by-section.md#III.3.63))<br>Finding [F-021](../by-finding.md#f-021) | a working choice under an open finding | `.test Clause.assignable (VerifierAssignableTo value t) <\|` |
| <a id="stloc.result"></a>`stloc.result` | done | defines the result | `stloc.stack`, `stloc.index` | value is popped | §III.3.63, Stack Transition ([§III.3.63](../by-section.md#III.3.63)) | the text | `.done Clause.result (.fallThrough (s.withStack rest))` |

The limit on the depth of the stack (§III.1.7.4) is not a clause of this rule. It belongs to the judgment on a whole method, which is not yet written.

## The rule as written

Each row of the table is a line of this rule. Where the rule uses a group of shared clauses, one line below may stand for several rows: the group's own lines state them.

```lean
def rule {Ty : Type} (VerifierAssignableTo : Ty → Ty → Prop) [DecidableRel VerifierAssignableTo]
    (locals : List Ty) (indx : Nat) (s : State Ty) : Rule Clause (Succ Ty) shape :=
  .test Clause.range (indx ≤ 65534) <|
  .bind Clause.stack (top1 s.stack) fun (value, rest) =>
  .bind Clause.index locals[indx]? fun t =>
  .test Clause.assignable (VerifierAssignableTo value t) <|
  .done Clause.result (.fallThrough (s.withStack rest))
```

## Definitions the rule uses

Found by following the rule's own references: [`top1`](../definitions.md#Codicil.top1), [`State`](../definitions.md#Codicil.State), [`State.withStack`](../definitions.md#Codicil.State.withStack), [`Succ`](../definitions.md#Codicil.Succ), [`Succ.fallThrough`](../definitions.md#Codicil.Succ.fallThrough).

## Open points

Points raised against this rule that are not settled. Each is to be taken up when the rule is drafted again.

- §III.1.8.1.2.2 allows a controlled-mutability managed pointer only in certain operand positions and calls every other use invalid. The placeholder types do not tell such a pointer from another managed pointer, so the rule states no such condition.

## Findings

A finding is an open question about how to read the sources. The clauses of this rule cite these findings. A rejection rests on the findings of the clauses that failed. An acceptance rests on those marked, which have a reading that would reject more.

- [F-021](../by-finding.md#f-021) (an acceptance rests on it): "Shall match" creates no condition of validity. The only condition on the type of value is the one in the Verifiability paragraph, and a value that fails it makes the instruction unverifiable.
