# leave

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

| | |
|---|---|
| Forms covered | `leave target`, `leave.s target` |
| Parameterised by | the target address |
| Described in | §III.3.46, whole section |
| Written by | One author, so far. Two further authors are each to draft this rule without seeing it or each other's draft. This one is then compared with their two drafts, as a third draft with no more weight than either. |

This is a worked rule, written to show [the rule format](../../rule-format.md). It is not yet the project's reading of the instruction.

## Clauses

One row for each clause of the rule (a clause is one named condition or step), in the order of the rule. **Line** is how the clause stands in the rule: a `bind` line finds a value that later lines use, a `test` line states a condition, a `note` line states something that always holds, and the `done` line gives the result. **Needs** lists the clauses that must hold before this one is checked. If several conditions fail, the verdict is **invalid** if any of them is marked invalid, and **unverifiable** otherwise (section 5 of [the rule format](../../rule-format.md)). **Rests on** is the weakest ground among the clause's sources; a working choice is the reading the rules use while a finding is open, and findings are explained under **Findings** below. **Lean** is the line that states the clause; a clause shared with other rules is stated in its group.

| Clause | Line | Kind | Needs | Statement | Sources | Rests on | Lean |
|---|---|---|---|---|---|---|---|
| <a id="leave.target"></a>`leave.target` | test | condition; **invalid** if it fails |  | target is the first byte of an instruction of the method | §III.3.46, Correctness ([§III.3.46](../by-section.md#III.3.46))<br>§III.1.7.6, whole section ([§III.1.7.6](../by-section.md#III.1.7.6))<br>§III.1.7.2, paragraph 1 ([§III.1.7.2](../by-section.md#III.1.7.2)) | the text | `.test Clause.target (isInstr target = true) <\|` |
| <a id="leave.srcSealed"></a>`leave.srcSealed` | test | condition; **invalid** if it fails |  | if the source is within a filter, fault handler or finally handler, the target is within the same one | §I.12.4.2.8.2.8, source, rule 1 ([§I.12.4.2.8.2.8](../by-section.md#I.12.4.2.8.2.8))<br>Finding [F-010](../by-finding.md#f-010)<br>Finding [F-020](../by-finding.md#f-020)<br>Finding [F-004](../by-finding.md#f-004) | a working choice under an open finding | `.test Clause.srcSealed (SrcSealed entries pc target) <\|` |
| <a id="leave.srcProtected"></a>`leave.srcProtected` | test | condition; **invalid** if it fails |  | if the source is within a protected block, the target is within the same protected block, within an enclosing protected block, the first instruction of a disjoint protected block, or not within any protected block | §I.12.4.2.8.2.8, source, rule 2 ([§I.12.4.2.8.2.8](../by-section.md#I.12.4.2.8.2.8))<br>Finding [F-005](../by-finding.md#f-005)<br>Finding [F-004](../by-finding.md#f-004) | a working choice under an open finding | `.test Clause.srcProtected (SrcProtected entries pc target) <\|` |
| <a id="leave.srcCatch"></a>`leave.srcCatch` | test | condition; **invalid** if it fails |  | if the source is within a catch handler or filtered handler, the target is within the same handler, within the associated protected block, within a protected block that encloses the handler, the first instruction of a disjoint protected block, or not within any protected block | §I.12.4.2.8.2.8, source, rule 3 ([§I.12.4.2.8.2.8](../by-section.md#I.12.4.2.8.2.8))<br>Finding [F-005](../by-finding.md#f-005)<br>Finding [F-004](../by-finding.md#f-004) | a working choice under an open finding | `.test Clause.srcCatch (SrcCatch entries pc target) <\|` |
| <a id="leave.tgtHandler"></a>`leave.tgtHandler` | test | condition; **invalid** if it fails |  | if the target is within a filter or handler, the source is within the same one | §I.12.4.2.8.2.8, target, rule 1 ([§I.12.4.2.8.2.8](../by-section.md#I.12.4.2.8.2.8))<br>Finding [F-004](../by-finding.md#f-004) | a working choice under an open finding | `.test Clause.tgtHandler (TgtHandler entries pc target) <\|` |
| <a id="leave.tgtProtected"></a>`leave.tgtProtected` | test | condition; **invalid** if it fails |  | if the target is within a protected block and is not its first instruction, the source is within the same protected block or within its associated catch handler or filtered handler | §I.12.4.2.8.2.8, target, rule 2 ([§I.12.4.2.8.2.8](../by-section.md#I.12.4.2.8.2.8))<br>Finding [F-004](../by-finding.md#f-004) | a working choice under an open finding | `.test Clause.tgtProtected (TgtProtected entries pc target) <\|` |
| <a id="leave.result"></a>`leave.result` | done | defines the result |  | control goes to target with an empty stack; there is no fall-through | §III.3.46, Description, paragraphs 1 and 2 ([§III.3.46](../by-section.md#III.3.46))<br>§I.12.4.2.8.1, the note beginning "Most instructions can allow control to fall through" ([§I.12.4.2.8.1](../by-section.md#I.12.4.2.8.1)) | the text | `.done Clause.result (.branchTo target (s.withStack []))` |

The limit on the depth of the stack (§III.1.7.4) is not a clause of this rule. It belongs to the judgment on a whole method, which is not yet written.

## The rule as written

Each row of the table is a line of this rule. Where the rule uses a group of shared clauses, one line below may stand for several rows: the group's own lines state them.

```lean
def rule {Ty : Type} (isInstr : Nat → Bool) (entries : List Entry) (pc target : Nat)
    (s : State Ty) : Rule Clause (Succ Ty) shape :=
  .test Clause.target (isInstr target = true) <|
  .test Clause.srcSealed (SrcSealed entries pc target) <|
  .test Clause.srcProtected (SrcProtected entries pc target) <|
  .test Clause.srcCatch (SrcCatch entries pc target) <|
  .test Clause.tgtHandler (TgtHandler entries pc target) <|
  .test Clause.tgtProtected (TgtProtected entries pc target) <|
  .done Clause.result (.branchTo target (s.withStack []))
```

## Definitions the rule uses

Found by following the rule's own references: [`Leave.Region`](../definitions.md#Codicil.Leave.Region), [`Leave.Region.has`](../definitions.md#Codicil.Leave.Region.has), [`Leave.Region.encloses`](../definitions.md#Codicil.Leave.Region.encloses), [`Leave.Region.disjoint`](../definitions.md#Codicil.Leave.Region.disjoint), [`Leave.HandlerKind`](../definitions.md#Codicil.Leave.HandlerKind), [`Leave.Entry`](../definitions.md#Codicil.Leave.Entry), [`Leave.Entry.catching`](../definitions.md#Codicil.Leave.Entry.catching), [`Leave.Entry.sealed`](../definitions.md#Codicil.Leave.Entry.sealed), [`Leave.Entry.filterAndHandler`](../definitions.md#Codicil.Leave.Entry.filterAndHandler), [`Leave.Entry.AssociatedWith`](../definitions.md#Codicil.Leave.Entry.AssociatedWith), [`Leave.Entry.associatedWith`](../definitions.md#Codicil.Leave.Entry.associatedWith), [`Leave.InNoProtected`](../definitions.md#Codicil.Leave.InNoProtected), [`Leave.SrcSealed`](../definitions.md#Codicil.Leave.SrcSealed), [`Leave.SrcProtected`](../definitions.md#Codicil.Leave.SrcProtected), [`Leave.SrcCatch`](../definitions.md#Codicil.Leave.SrcCatch), [`Leave.TgtHandler`](../definitions.md#Codicil.Leave.TgtHandler), [`Leave.TgtProtected`](../definitions.md#Codicil.Leave.TgtProtected), [`Leave.inNoProtected`](../definitions.md#Codicil.Leave.inNoProtected), [`Leave.srcSealed`](../definitions.md#Codicil.Leave.srcSealed), [`Leave.srcProtected`](../definitions.md#Codicil.Leave.srcProtected), [`Leave.srcCatch`](../definitions.md#Codicil.Leave.srcCatch), [`Leave.tgtHandler`](../definitions.md#Codicil.Leave.tgtHandler), [`Leave.tgtProtected`](../definitions.md#Codicil.Leave.tgtProtected), [`State`](../definitions.md#Codicil.State), [`State.withStack`](../definitions.md#Codicil.State.withStack), [`Succ`](../definitions.md#Codicil.Succ), [`Succ.branchTo`](../definitions.md#Codicil.Succ.branchTo).

## Open points

Points raised against this rule that are not settled. Each is to be taken up when the rule is drafted again.

- The descriptions of endfilter and endfinally say that it is not valid to execute a leave within a filter, a fault handler or a finally handler. The rule follows §I.12.4.2.8.2.8 alone and accepts such a leave when its target is within the same region. Finding F-020.
- Finding F-005 says that its readings of "disjoint" agree on every exception table that §I.12.4.2.7 allows. That is argued in the finding and is not proved in the library. The rule does not check the table against §I.12.4.2.7.

## Findings

A finding is an open question about how to read the sources. The clauses of this rule cite these findings. A rejection rests on the findings of the clauses that failed. An acceptance rests on those marked, which have a reading that would reject more.

- [F-010](../by-finding.md#f-010): Follow §I.12.4.2.8.2.8, which states the rule: leave cannot exit a filter.
- [F-020](../by-finding.md#f-020) (an acceptance rests on it): The rule written so far follows source rule 1 alone: it accepts a leave within a filter, fault handler or finally handler whose target is within the same one. That accepts what the descriptions of endfilter and endfinally call not valid.
- [F-004](../by-finding.md#f-004): Every condition of §I.12.4.2.8.2.8 is a validity condition; leave has no further verifiability condition.
- [F-005](../by-finding.md#f-005) (an acceptance rests on it): The protected block in that phrase is disjoint from the block that contains the source: in rule 2 the protected block that contains it, and in rule 3 the handler that contains it. Two blocks are disjoint when they share no address.
