# stloc

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

| | |
|---|---|
| Forms covered | `stloc indx`, `stloc.s indx`, `stloc.0`, `stloc.1`, `stloc.2`, `stloc.3` |
| Parameterised by | the index of the local variable |
| Described in | §III.3.63, whole section |
| Written by | Two blind authors: each drafted the rule from the sources without seeing the other's draft, and the two drafts were reconciled. |

## Clauses

One row for each clause of the rule (a clause is one named condition or step), in the order of the rule. **Line** is how the clause stands in the rule: a `bind` line finds a value that later lines use, a `test` line states a condition, a `note` line states something that always holds, and the `done` line gives the result. **Needs** lists the clauses that must hold before this one is checked. If several conditions fail, the verdict is **invalid** if any of them is marked invalid, and **unverifiable** otherwise (section 5 of [the rule format](../../rule-format.md)). **Rests on** is the weakest ground among the clause's sources; a working choice is the reading the rules use while a finding is open, and findings are explained under **Findings** below. **Lean** is the line that states the clause; a clause shared with other rules is stated in its group.

| Clause | Line | Kind | Needs | Statement | Sources | Rests on | Lean |
|---|---|---|---|---|---|---|---|
| <a id="stloc.range"></a>`stloc.range` | test | condition; **invalid** if it fails |  | indx is at most 65534 | §III.3.63, Correctness, sentence 2 ([§III.3.63](../by-section.md#III.3.63)) | the text | `.test Clause.range (indx ≤ 65534) <\|` |
| <a id="stloc.sourceThis"></a>`stloc.sourceThis` | test | condition; **unverifiable** if it fails |  | the value is not an uninitialized this<br>**Left out.** That the value is an uninitialized this is an input of the rule. The state does not carry it: a stack slot would have to be marked when ldarg loads one. | §III.1.8.1.4, paragraph 2 ("No operations can be performed on an uninitialized this except for storing into and loading from the object’s fields.") ([§III.1.8.1.4](../by-section.md#III.1.8.1.4))<br>Finding [F-110](../by-finding.md#f-110) | a working choice under an open finding | `.test Clause.sourceThis (s.stack = [] ∨ topIsUninitThis = false) <\|` |
| <a id="stloc.transport"></a>`stloc.transport` | note | records what is accepted |  | a byref or a typed reference may be stored to a local variable<br>**Left out.** What is done with the pointer in the end, and whether it outlives what it points to, would take a record of where each address came from, which the state does not carry. | §III.1.1.5.2, the item "Managed pointers can be passed as arguments and stored in local variables." ([§III.1.1.5.2](../by-section.md#III.1.1.5.2))<br>§I.12.4.1.5.2, last paragraph ([§I.12.4.1.5.2](../by-section.md#I.12.4.1.5.2))<br>§I.12.4.1.5.3, the paragraph beginning "Like a regular byref parameter" ([§I.12.4.1.5.3](../by-section.md#I.12.4.1.5.3))<br>Finding [F-111](../by-finding.md#f-111) | a working choice under an open finding | `.note Clause.transport <\|` |
| <a id="stloc.stack"></a>`stloc.stack` | bind | condition; **invalid** if it fails |  | the stack holds a value | §III.3.63, Stack Transition ([§III.3.63](../by-section.md#III.3.63))<br>§III.1.3, "This diagram indicates that the stack shall have at least two elements on it" ([§III.1.3](../by-section.md#III.1.3))<br>§III.1.8, paragraph 5 ("Correct CIL generation always requires guaranteeing that the top items on the stack correspond to the types shown in the stack transition diagram.") ([§III.1.8](../by-section.md#III.1.8)) | the text | `.bind Clause.stack s.stack.head?.attach fun ⟨v, hv⟩ =>` |
| <a id="stloc.notControlled"></a>`stloc.notControlled` | test | condition; **invalid** if it fails | `stloc.stack` | the value is not a controlled-mutability managed pointer | §III.1.8.1.2.2, paragraph 2, its list, and the sentence after the list ("All other operations (including stobj, stind.*, initobj, and mkrefany) are invalid.") ([§III.1.8.1.2.2](../by-section.md#III.1.8.1.2.2))<br>Finding [F-116](../by-finding.md#f-116) | a working choice under an open finding | `.test Clause.notControlled (controlled v = false) <\|` |
| <a id="stloc.index"></a>`stloc.index` | bind | condition; **invalid** if it fails | `stloc.stack` | indx is the index of a local variable of the method | §III.3.63, Correctness, sentence 1 ([§III.3.63](../by-section.md#III.3.63))<br>§III.3.63, Description, paragraph 1, sentence 1 ([§III.3.63](../by-section.md#III.3.63))<br>§I.12.3.2.2, paragraph 1 ("Both arrays start at 0") ([§I.12.3.2.2](../by-section.md#I.12.3.2.2)) | the text | `.bind Clause.index locals[indx]?.attach fun ⟨t, ht⟩ =>` |
| <a id="stloc.verifiable"></a>`stloc.verifiable` | test | condition; **unverifiable** if it fails | `stloc.stack`, `stloc.index` | the value's type is verifier-assignable-to the local variable's type | §III.3.63, Verifiability ([§III.3.63](../by-section.md#III.3.63))<br>§III.3.63, Description, paragraph 1, sentence 2 ([§III.3.63](../by-section.md#III.3.63))<br>§III.1.8.1.2.3, paragraph 2 and rules 1-9 ([§III.1.8.1.2.3](../by-section.md#III.1.8.1.2.3))<br>§I.12.3.2, the item "A local variable array" ("a particular slot shall be used in a type consistent way") ([§I.12.3.2](../by-section.md#I.12.3.2))<br>§I.8.3.1, sentence 1 ([§I.8.3.1](../by-section.md#I.8.3.1))<br>Finding [F-021](../by-finding.md#f-021) | a working choice under an open finding | `.test Clause.verifiable (VerifierIn p rd v t) <\|` |
| <a id="stloc.result"></a>`stloc.result` | done | defines the result | `stloc.stack`, `stloc.index` | the value is popped, and control falls through<br>**Left out.** The state does not record that the local variable has been assigned, which a definite-assignment analysis would need (finding F-006 of ldloc), where an address stored in it came from, or that it now holds this. The truncation and rounding of the value (Description, paragraph 2, and §III.1.1.1) are matters of execution, not of types. | §III.3.63, Stack Transition ([§III.3.63](../by-section.md#III.3.63))<br>§III.3.63, Description, paragraph 1, sentence 1 ([§III.3.63](../by-section.md#III.3.63))<br>§III.1.8.1.1, the paragraph beginning "With the exception of the unconditional branch instructions", sentence 1 ([§III.1.8.1.1](../by-section.md#III.1.8.1.1)) | the text | `.done Clause.result (.fallThrough (s.withStack s.stack.tail))` |

The limit on the depth of the stack (§III.1.7.4) is not a clause of this rule. It belongs to the judgment on a whole method, which is not yet written.

## The rule as written

Each row of the table is a line of this rule. Where the rule uses a group of shared clauses, one line below may stand for several rows: the group's own lines state them.

```lean
/-- `p`: the program; `rd`: the reading of the shared definitions in force; `locals`: the
types of the method's local variables; `indx`: the operand; `topIsUninitThis`: the value on
top of the stack is an uninitialized `this`; `s`: the state before the instruction; `d`: a
decision of verifier-assignable-to for the value and the local variable. -/
def rule (p : Program) (rd : Reading) (locals : List Ty) (indx : Nat)
    (topIsUninitThis : Bool) (s : State Ty) [d : Decision p rd s.stack.head? locals[indx]?] :
    Rule Clause (Succ Ty) shape :=
  .test Clause.range (indx ≤ 65534) <|
  .test Clause.sourceThis (s.stack = [] ∨ topIsUninitThis = false) <|
  .note Clause.transport <|
  .bind Clause.stack s.stack.head?.attach fun ⟨v, hv⟩ =>
  .test Clause.notControlled (controlled v = false) <|
  .bind Clause.index locals[indx]?.attach fun ⟨t, ht⟩ =>
  letI := d ⟨v, hv⟩ ⟨t, ht⟩
  .test Clause.verifiable (VerifierIn p rd v t) <|
  .done Clause.result (.fallThrough (s.withStack s.stack.tail))
```

## Definitions the rule uses

Found by following the rule's own references: [`LoadsStores.controlled`](../definitions.md#Codicil.LoadsStores.controlled), [`LoadsStores.Decision`](../definitions.md#Codicil.LoadsStores.Decision), [`State`](../definitions.md#Codicil.State), [`State.withStack`](../definitions.md#Codicil.State.withStack), [`Succ`](../definitions.md#Codicil.Succ), [`Succ.fallThrough`](../definitions.md#Codicil.Succ.fallThrough), [`Types.Underlying`](../definitions.md#Codicil.Types.Underlying), [`Types.underlying`](../definitions.md#Codicil.Types.underlying), [`Types.Reduced`](../definitions.md#Codicil.Types.Reduced), [`Types.reduced`](../definitions.md#Codicil.Types.reduced), [`Types.Scalar`](../definitions.md#Codicil.Types.Scalar), [`Types.scalar`](../definitions.md#Codicil.Types.scalar), [`Types.Verification`](../definitions.md#Codicil.Types.Verification), [`Types.verificationIn`](../definitions.md#Codicil.Types.verificationIn), [`Types.Intermediate`](../definitions.md#Codicil.Types.Intermediate), [`Types.intermediateIn`](../definitions.md#Codicil.Types.intermediateIn), [`Types.DirectBase`](../definitions.md#Codicil.Types.DirectBase), [`Types.directBase`](../definitions.md#Codicil.Types.directBase), [`Types.Interfaces`](../definitions.md#Codicil.Types.Interfaces), [`Types.interfaces`](../definitions.md#Codicil.Types.interfaces), [`Types.Reference`](../definitions.md#Codicil.Types.Reference), [`Types.reference`](../definitions.md#Codicil.Types.reference), [`Types.rank`](../definitions.md#Codicil.Types.rank), [`Types.Rule6Shapes`](../definitions.md#Codicil.Types.Rule6Shapes), [`Types.managed`](../definitions.md#Codicil.Types.managed), [`Types.Fact`](../definitions.md#Codicil.Types.Fact), [`Types.Holds`](../definitions.md#Codicil.Types.Holds), [`Types.VerifierIn`](../definitions.md#Codicil.Types.VerifierIn), [`Types.Width`](../definitions.md#Codicil.Types.Width), [`Types.TypeKind`](../definitions.md#Codicil.Types.TypeKind), [`Types.ArrayShape`](../definitions.md#Codicil.Types.ArrayShape), [`Types.ConventionKey`](../definitions.md#Codicil.Types.ConventionKey), [`Types.Receiver`](../definitions.md#Codicil.Types.Receiver), [`Types.Ty`](../definitions.md#Codicil.Types.Ty), [`Types.Args`](../definitions.md#Codicil.Types.Args), [`Types.Variance`](../definitions.md#Codicil.Types.Variance), [`Types.Program`](../definitions.md#Codicil.Types.Program), [`Types.ValueType`](../definitions.md#Codicil.Types.ValueType), [`Types.valueType`](../definitions.md#Codicil.Types.valueType), [`Types.BoxableValue`](../definitions.md#Codicil.Types.BoxableValue), [`Types.boxableValue`](../definitions.md#Codicil.Types.boxableValue), [`Types.UnmanagedReading`](../definitions.md#Codicil.Types.UnmanagedReading), [`Types.Reading`](../definitions.md#Codicil.Types.Reading).

## Open points

Points raised against this rule that are not settled. Each is to be taken up when the rule is drafted again.

- Whether an uninitialized this may be used here is not settled (finding F-110). The working choice follows the words "No operations can be performed" of §III.1.8.1.4. The state carries no mark for such a value: the rule takes the mark as an input, which the judgment on a whole method, not written yet, is to supply.
- Findings on the shared definitions of types bear on verifier-assignable-to: F-011, F-030 to F-033 and F-036 to F-051. No clause cites them, so they are not counted in what an outcome rests on.

## Findings

A finding is an open question about how to read the sources. The clauses of this rule cite these findings. A rejection rests on the findings of the clauses that failed. An acceptance rests on those marked, which have a reading that would reject more.

- [F-110](../by-finding.md#f-110): Storing an uninitialized this to an argument or a local variable is outside the operations §III.1.8.1.4 allows, and is unverifiable.
- [F-111](../by-finding.md#f-111) (an acceptance rests on it): Storing a byref or a typed reference within the method's own frame is allowed. The restriction is on what is done with the pointer in the end: passing it on or using what it points to.
- [F-116](../by-finding.md#f-116): As the text reads, dup, pop, starg and stloc are among the other operations: each of the four instructions is invalid when the value on top of the stack is a controlled-mutability managed pointer.
- [F-021](../by-finding.md#f-021) (an acceptance rests on it): "Shall match" creates no condition of validity. The only condition on the type of the value is the one in the Verifiability paragraph, and a value that fails it makes the instruction unverifiable.
