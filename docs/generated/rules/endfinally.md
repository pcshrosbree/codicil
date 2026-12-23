# endfinally

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

| | |
|---|---|
| Forms covered | `endfinally`, `endfault` |
| Parameterised by | none |
| Described in | §III.3.35, whole section |
| Written by | Two blind authors: each drafted the rule from the sources without seeing the other's draft, and the two drafts were reconciled. |

## Clauses

One row for each clause of the rule (a clause is one named condition or step), in the order of the rule. **Line** is how the clause stands in the rule: a `bind` line finds a value that later lines use, a `test` line states a condition, a `note` line states something that always holds, and the `done` line gives the result. **Needs** lists the clauses that must hold before this one is checked. If several conditions fail, the verdict is **invalid** if any of them is marked invalid, and **unverifiable** otherwise (section 5 of [the rule format](../../rule-format.md)). **Rests on** is the weakest ground among the clause's sources; a working choice is the reading the rules use while a finding is open, and findings are explained under **Findings** below. **Lean** is the line that states the clause; a clause shared with other rules is stated in its group.

| Clause | Line | Kind | Needs | Statement | Sources | Rests on | Lean |
|---|---|---|---|---|---|---|---|
| <a id="endfinally.innermost"></a>`endfinally.innermost` | test | condition; **invalid** if it fails |  | the innermost protected block, filter or handler that holds the instruction is a finally handler or a fault handler<br>**Left out.** That control does not fall out of a finally or a fault handler (Description, paragraph 4) is a condition on the method, and not on this instruction. | §I.12.4.2.8.2.6, source, rule 1, and the note after it ("endfinally and endfault are aliases for the same CIL opcode.") ([§I.12.4.2.8.2.6](../by-section.md#I.12.4.2.8.2.6))<br>§III.3.35, Description, paragraph 3 ("An endfinally instruction can only appear lexically within a finally block."; "These same restrictions apply to the endfault instruction and the fault block, mutatis mutandis.") ([§III.3.35](../by-section.md#III.3.35))<br>§III.3.35, Correctness ("Correct CIL guarantees the control transfer restrictions specified above.") ([§III.3.35](../by-section.md#III.3.35))<br>Finding [F-075](../by-finding.md#f-075)<br>Finding [F-066](../by-finding.md#f-066) | a working choice under an open finding | `.test Clause.innermost (Exceptions.endfinallySource table address = true) <\|` |
| <a id="endfinally.result"></a>`endfinally.result` | done | defines the result |  | the stack is emptied, and control goes back to the exception mechanism; there is no fall through | §III.3.35, Stack Transition ([§III.3.35](../by-section.md#III.3.35))<br>§III.3.35, Description, last sentence ("endfinally empties the evaluation stack as a side-effect.") ([§III.3.35](../by-section.md#III.3.35))<br>§III.3.35, Description, paragraph 2, sentence 2 ("The endfinally or endfault instruction transfers control back to the CLI exception mechanism.") ([§III.3.35](../by-section.md#III.3.35))<br>§III.3.35, Verifiability ("There are no additional verification requirements.") ([§III.3.35](../by-section.md#III.3.35))<br>§I.12.4.2.8.2.6, target, rule 1 ([§I.12.4.2.8.2.6](../by-section.md#I.12.4.2.8.2.6))<br>§I.12.4.2.8.1, the note beginning "Most instructions can allow control to fall through" ([§I.12.4.2.8.1](../by-section.md#I.12.4.2.8.1))<br>Finding [F-217](../by-finding.md#f-217) | a working choice under an open finding | `.done Clause.result exits` |

The limit on the depth of the stack (§III.1.7.4) is not a clause of this rule. The judgment on control flow in a whole method states it, in its clause [`method-flow.maxStack`](../judgments/method-flow.md#method-flow.maxStack).

## The rule as written

Each row of the table is a line of this rule. Where the rule uses a group of shared clauses, one line below may stand for several rows: the group's own lines state them.

```lean
/-- `table`: the method's exception table; `address`: that of the instruction. The state is not
read. -/
def rule {Tok : Type} (table : Exceptions.Table Tok) (address : Nat) :
    Rule Clause (Succ Ty) shape :=
  .test Clause.innermost (Exceptions.endfinallySource table address = true) <|
  .done Clause.result exits
```

## Definitions the rule uses

Found by following the rule's own references: [`Exceptions.endfinallySource`](../definitions.md#Codicil.Exceptions.endfinallySource), [`Exceptions.Region`](../definitions.md#Codicil.Exceptions.Region), [`Exceptions.Region.stop`](../definitions.md#Codicil.Exceptions.Region.stop), [`Exceptions.Within`](../definitions.md#Codicil.Exceptions.Within), [`Exceptions.regionWithin`](../definitions.md#Codicil.Exceptions.regionWithin), [`Exceptions.Entry.tryRegion`](../definitions.md#Codicil.Exceptions.Entry.tryRegion), [`Exceptions.Entry.handlerRegion`](../definitions.md#Codicil.Exceptions.Entry.handlerRegion), [`Exceptions.Entry.filterRegion`](../definitions.md#Codicil.Exceptions.Entry.filterRegion), [`Exceptions.Entry.hasFilter`](../definitions.md#Codicil.Exceptions.Entry.hasFilter), [`Exceptions.BlockKind`](../definitions.md#Codicil.Exceptions.BlockKind), [`Exceptions.Block`](../definitions.md#Codicil.Exceptions.Block), [`Exceptions.Block.region`](../definitions.md#Codicil.Exceptions.Block.region), [`Exceptions.blocksFrom`](../definitions.md#Codicil.Exceptions.blocksFrom), [`Exceptions.Table.blocks`](../definitions.md#Codicil.Exceptions.Table.blocks), [`Exceptions.Block.IsHandlerOf`](../definitions.md#Codicil.Exceptions.Block.IsHandlerOf), [`Exceptions.Encloses`](../definitions.md#Codicil.Exceptions.Encloses), [`Exceptions.innermostEnclosing`](../definitions.md#Codicil.Exceptions.innermostEnclosing), [`Exceptions.HandlerKind`](../definitions.md#Codicil.Exceptions.HandlerKind), [`Exceptions.Handler`](../definitions.md#Codicil.Exceptions.Handler), [`Exceptions.Handler.kind`](../definitions.md#Codicil.Exceptions.Handler.kind), [`Exceptions.Handler.filterStart?`](../definitions.md#Codicil.Exceptions.Handler.filterStart?), [`Exceptions.Entry`](../definitions.md#Codicil.Exceptions.Entry), [`Exceptions.Table`](../definitions.md#Codicil.Exceptions.Table), [`Branches.exits`](../definitions.md#Codicil.Branches.exits), [`State`](../definitions.md#Codicil.State), [`Succ`](../definitions.md#Codicil.Succ), [`Types.Width`](../definitions.md#Codicil.Types.Width), [`Types.TypeKind`](../definitions.md#Codicil.Types.TypeKind), [`Types.ArrayShape`](../definitions.md#Codicil.Types.ArrayShape), [`Types.ConventionKey`](../definitions.md#Codicil.Types.ConventionKey), [`Types.Receiver`](../definitions.md#Codicil.Types.Receiver), [`Types.Ty`](../definitions.md#Codicil.Types.Ty), [`Types.Args`](../definitions.md#Codicil.Types.Args).

## Findings

A finding records a question about how to read the sources, with the reading used meanwhile and, where the maintainer has ruled, the ruling. The clauses of this rule cite these findings. A rejection rests on the findings of the clauses that failed. An acceptance rests on those marked, which have a reading that would reject more.

- [F-075](../by-finding.md#f-075): A block that encloses the address and whose region lies within the region of every block that encloses the address (a least block under inclusion of regions). Where no such block exists, there is no innermost block and the rule fails.
- [F-066](../by-finding.md#f-066) (an acceptance rests on it): An address is within a region from the region's start, inclusive, up to its end, exclusive. A region is within another when every address within the first is within the second, so the two may share their start, as the two protected blocks of Example 1 do, or their end, as the inner handler and the outer protected block of that example do.
- [F-217](../by-finding.md#f-217) (an acceptance rests on it): No. leave "unconditionally transfers control to target", so it is an unconditional branch; and the sections of endfilter and endfinally say that control goes back to the exception mechanism.
