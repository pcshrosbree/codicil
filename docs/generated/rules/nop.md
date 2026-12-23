# nop

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

| | |
|---|---|
| Forms covered | `nop` |
| Parameterised by | none |
| Described in | §III.3.51, whole section |
| Written by | Two blind authors: each drafted the rule from the sources without seeing the other's draft, and the two drafts were reconciled. |

## Clauses

One row for each clause of the rule (a clause is one named condition or step), in the order of the rule. **Line** is how the clause stands in the rule: a `bind` line finds a value that later lines use, a `test` line states a condition, a `note` line states something that always holds, and the `done` line gives the result. **Needs** lists the clauses that must hold before this one is checked. If several conditions fail, the verdict is **invalid** if any of them is marked invalid, and **unverifiable** otherwise (section 5 of [the rule format](../../rule-format.md)). **Rests on** is the weakest ground among the clause's sources; a working choice is the reading the rules use while a finding is open, and findings are explained under **Findings** below. **Lean** is the line that states the clause; a clause shared with other rules is stated in its group.

| Clause | Line | Kind | Needs | Statement | Sources | Rests on | Lean |
|---|---|---|---|---|---|---|---|
| <a id="nop.verifiable"></a>`nop.verifiable` | note | records what is accepted |  | the instruction is always verifiable | §III.3.51, Verifiability ("The nop instruction is always verifiable.") ([§III.3.51](../by-section.md#III.3.51)) | the text | `.note Clause.verifiable <\|` |
| <a id="nop.result"></a>`nop.result` | done | defines the result |  | the state is unchanged, and control falls through | §III.3.51, Stack Transition ([§III.3.51](../by-section.md#III.3.51))<br>§III.3.51, Description, sentence 1 ("The nop instruction does nothing.") ([§III.3.51](../by-section.md#III.3.51))<br>§III.1.8.1.1, the paragraph beginning "With the exception of the unconditional branch instructions", sentence 1 ([§III.1.8.1.1](../by-section.md#III.1.8.1.1)) | the text | `.done Clause.result (.fallThrough s)` |

The limit on the depth of the stack (§III.1.7.4) is not a clause of this rule. The judgment on control flow in a whole method states it, in its clause [`method-flow.maxStack`](../judgments/method-flow.md#method-flow.maxStack).

## The rule as written

Each row of the table is a line of this rule. Where the rule uses a group of shared clauses, one line below may stand for several rows: the group's own lines state them.

```lean
/-- `s`: the state before the instruction. -/
def rule (s : State Ty) : Rule Clause (Succ Ty) shape :=
  .note Clause.verifiable <|
  .done Clause.result (.fallThrough s)
```

## Definitions the rule uses

Found by following the rule's own references: [`State`](../definitions.md#Codicil.State), [`Succ`](../definitions.md#Codicil.Succ), [`Succ.fallThrough`](../definitions.md#Codicil.Succ.fallThrough), [`Types.Width`](../definitions.md#Codicil.Types.Width), [`Types.TypeKind`](../definitions.md#Codicil.Types.TypeKind), [`Types.ArrayShape`](../definitions.md#Codicil.Types.ArrayShape), [`Types.ConventionKey`](../definitions.md#Codicil.Types.ConventionKey), [`Types.Receiver`](../definitions.md#Codicil.Types.Receiver), [`Types.Ty`](../definitions.md#Codicil.Types.Ty), [`Types.Args`](../definitions.md#Codicil.Types.Args).

## Findings

No clause of this rule cites a finding.
