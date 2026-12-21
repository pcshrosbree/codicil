# add

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

| | |
|---|---|
| Forms covered | `add` |
| Parameterised by | none |
| Described in | §III.3.1, whole section |
| Written by | One author, so far. Two further authors are each to draft this rule without seeing it or each other's draft. This one is then compared with their two drafts, as a third draft with no more weight than either. |

This is a worked rule, written to show [the rule format](../../rule-format.md). It is not yet the project's reading of the instruction.

## Clauses

One row for each clause of the rule (a clause is one named condition or step), in the order of the rule. **Line** is how the clause stands in the rule: a `bind` line finds a value that later lines use, a `test` line states a condition, a `note` line states something that always holds, and the `done` line gives the result. **Needs** lists the clauses that must hold before this one is checked. If several conditions fail, the verdict is **invalid** if any of them is marked invalid, and **unverifiable** otherwise (section 5 of [the rule format](../../rule-format.md)). **Rests on** is the weakest ground among the clause's sources; a working choice is the reading the rules use while a finding is open, and findings are explained under **Findings** below. **Lean** is the line that states the clause; a clause shared with other rules is stated in its group.

| Clause | Line | Kind | Needs | Statement | Sources | Rests on | Lean |
|---|---|---|---|---|---|---|---|
| <a id="add.stack"></a>`add.stack` | bind | condition; **invalid** if it fails |  | the stack holds at least two items, value1 and value2 | §III.3.1, Stack Transition ([§III.3.1](../by-section.md#III.3.1))<br>§III.1.8, paragraph 5 ("Correct CIL generation always requires guaranteeing that the top items on the stack correspond to the types shown in the stack transition diagram.") ([§III.1.8](../by-section.md#III.1.8)) | the text | `.bind Clause.stack (top2 s.stack) fun (value2, value1, rest) =>` |
| <a id="add.tracked"></a>`add.tracked` | bind | condition; **invalid** if it fails | `add.stack` | each operand has one of the six types tracked by the CLI | §III.1.5, paragraph 1 ([§III.1.5](../by-section.md#III.1.5))<br>§I.12.1, the sentence beginning "User-defined value types can appear" ([§I.12.1](../by-section.md#I.12.1))<br>Finding [F-007](../by-finding.md#f-007) | a working choice under an open finding | `.bind Clause.tracked (kinds kind value1 value2) fun (a, b) =>` |
| <a id="add.valid"></a>`add.valid` | bind | condition; **invalid** if it fails | `add.stack`, `add.tracked` | the cell of Table III.2 for the two operand types is not marked ✗, and is not restricted to instructions other than add | §III.3.1, Correctness and Verifiability ([§III.3.1](../by-section.md#III.3.1))<br>§III.1.5, Table III.2: Binary Numeric Operations ([§III.1.5](../by-section.md#III.1.5))<br>§III.1.5, paragraph 2 ("Boxes marked ✗ indicate an invalid CIL instruction.") ([§III.1.5](../by-section.md#III.1.5)) | the text | `.bind Clause.valid (addCell a b).valid? fun cell =>` |
| <a id="add.verifiable"></a>`add.verifiable` | bind | condition; **unverifiable** if it fails | `add.stack`, `add.tracked`, `add.valid` | the cell of Table III.2 for the two operand types is not shaded | §III.3.1, Correctness and Verifiability ([§III.3.1](../by-section.md#III.3.1))<br>§III.1.5, Table III.2: Binary Numeric Operations ([§III.1.5](../by-section.md#III.1.5))<br>§III.1.5, paragraph 2 ("Shaded boxes indicate a CIL instruction that is not verifiable.") ([§III.1.5](../by-section.md#III.1.5)) | the text | `.bind Clause.verifiable cell fun r =>` |
| <a id="add.result"></a>`add.result` | done | defines the result | `add.stack`, `add.tracked`, `add.valid`, `add.verifiable` | both operands are popped and the result type given by Table III.2 is pushed | §III.3.1, Stack Transition ([§III.3.1](../by-section.md#III.3.1))<br>§III.1.5, Table III.2: Binary Numeric Operations ([§III.1.5](../by-section.md#III.1.5)) | the text | `.done Clause.result (.fallThrough (s.withStack (ofNum r :: rest)))` |

The limit on the depth of the stack (§III.1.7.4) is not a clause of this rule. It belongs to the judgment on a whole method, which is not yet written.

## The rule as written

Each row of the table is a line of this rule. Where the rule uses a group of shared clauses, one line below may stand for several rows: the group's own lines state them.

```lean
def rule {Ty : Type} (kind : Ty → Option Kind) (ofNum : Num → Ty) (s : State Ty) :
    Rule Clause (Succ Ty) shape :=
  .bind Clause.stack (top2 s.stack) fun (value2, value1, rest) =>
  .bind Clause.tracked (kinds kind value1 value2) fun (a, b) =>
  .bind Clause.valid (addCell a b).valid? fun cell =>
  .bind Clause.verifiable cell fun r =>
  .done Clause.result (.fallThrough (s.withStack (ofNum r :: rest)))
```

## Definitions the rule uses

Found by following the rule's own references: [`Add.kinds`](../definitions.md#Codicil.Add.kinds), [`top2`](../definitions.md#Codicil.top2), [`State`](../definitions.md#Codicil.State), [`State.withStack`](../definitions.md#Codicil.State.withStack), [`Succ`](../definitions.md#Codicil.Succ), [`Succ.fallThrough`](../definitions.md#Codicil.Succ.fallThrough), [`Num`](../definitions.md#Codicil.Num), [`Kind`](../definitions.md#Codicil.Kind), [`Cell`](../definitions.md#Codicil.Cell), [`Cell.valid?`](../definitions.md#Codicil.Cell.valid?), [`addCell`](../definitions.md#Codicil.addCell).

## Open points

Points raised against this rule that are not settled. Each is to be taken up when the rule is drafted again.

- §III.1.8.1.2.2 allows a controlled-mutability managed pointer only in certain operand positions and calls every other use invalid. The placeholder types do not tell such a pointer from another managed pointer, so the rule states no such condition.

## Findings

A finding is an open question about how to read the sources. The clauses of this rule cite these findings. A rejection rests on the findings of the clauses that failed. An acceptance rests on those marked, which have a reading that would reject more.

- [F-007](../by-finding.md#f-007): An operand whose type has no row or column in the table makes the instruction invalid, like a cell marked ✗.
