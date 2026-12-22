# starg

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

| | |
|---|---|
| Forms covered | `starg num`, `starg.s num` |
| Parameterised by | the index of the argument |
| Described in | §III.3.61, whole section |
| Written by | Two blind authors: each drafted the rule from the sources without seeing the other's draft, and the two drafts were reconciled. |

## Clauses

One row for each clause of the rule (a clause is one named condition or step), in the order of the rule. **Line** is how the clause stands in the rule: a `bind` line finds a value that later lines use, a `test` line states a condition, a `note` line states something that always holds, and the `done` line gives the result. **Needs** lists the clauses that must hold before this one is checked. If several conditions fail, the verdict is **invalid** if any of them is marked invalid, and **unverifiable** otherwise (section 5 of [the rule format](../../rule-format.md)). **Rests on** is the weakest ground among the clause's sources; a working choice is the reading the rules use while a finding is open, and findings are explained under **Findings** below. **Lean** is the line that states the clause; a clause shared with other rules is stated in its group.

| Clause | Line | Kind | Needs | Statement | Sources | Rests on | Lean |
|---|---|---|---|---|---|---|---|
| <a id="starg.early"></a>`starg.early` | test | condition; **unverifiable** if it fails |  | the argument stored to is not an uninitialized this<br>**Left out.** That argument 0 is an uninitialized this is an input of the rule. The state does not carry it: it would have to record, along each path of a constructor, whether the base class constructor has been called. | §III.1.8.1.4, paragraph 2 ("No operations can be performed on an uninitialized this except for storing into and loading from the object’s fields.") ([§III.1.8.1.4](../by-section.md#III.1.8.1.4))<br>Finding [F-108](../by-finding.md#f-108) | a working choice under an open finding | `.test Clause.early (num ≠ 0 ∨ uninitThis = false) <\|` |
| <a id="starg.sourceThis"></a>`starg.sourceThis` | test | condition; **unverifiable** if it fails |  | the value is not an uninitialized this<br>**Left out.** That the value is an uninitialized this is an input of the rule. The state does not carry it: a stack slot would have to be marked when ldarg loads one. | §III.1.8.1.4, paragraph 2 ("No operations can be performed on an uninitialized this except for storing into and loading from the object’s fields.") ([§III.1.8.1.4](../by-section.md#III.1.8.1.4))<br>Finding [F-110](../by-finding.md#f-110) | a working choice under an open finding | `.test Clause.sourceThis (s.stack = [] ∨ topIsUninitThis = false) <\|` |
| <a id="starg.transport"></a>`starg.transport` | note | records what is accepted |  | a byref or a typed reference may be stored to an argument of the same method<br>**Left out.** What is done with the pointer in the end, and whether it outlives what it points to, would take a record of where each address came from, which the state does not carry. | §III.1.1.5.2, the item "Managed pointers can be passed as arguments and stored in local variables." ([§III.1.1.5.2](../by-section.md#III.1.1.5.2))<br>§I.12.4.1.5.2, last paragraph ([§I.12.4.1.5.2](../by-section.md#I.12.4.1.5.2))<br>§I.12.4.1.5.3, the paragraph beginning "Like a regular byref parameter" ([§I.12.4.1.5.3](../by-section.md#I.12.4.1.5.3))<br>Finding [F-111](../by-finding.md#f-111) | a working choice under an open finding | `.note Clause.transport <\|` |
| <a id="starg.stack"></a>`starg.stack` | bind | condition; **invalid** if it fails |  | the stack holds a value | §III.3.61, Stack Transition ([§III.3.61](../by-section.md#III.3.61))<br>§III.1.3, "This diagram indicates that the stack shall have at least two elements on it" ([§III.1.3](../by-section.md#III.1.3))<br>§III.1.8, paragraph 5 ("Correct CIL generation always requires guaranteeing that the top items on the stack correspond to the types shown in the stack transition diagram.") ([§III.1.8](../by-section.md#III.1.8)) | the text | `.bind Clause.stack s.stack.head?.attach fun ⟨v, hv⟩ =>` |
| <a id="starg.notControlled"></a>`starg.notControlled` | test | condition; **invalid** if it fails | `starg.stack` | the value is not a controlled-mutability managed pointer | §III.1.8.1.2.2, paragraph 2, its list, and the sentence after the list ("All other operations (including stobj, stind.*, initobj, and mkrefany) are invalid.") ([§III.1.8.1.2.2](../by-section.md#III.1.8.1.2.2))<br>Finding [F-116](../by-finding.md#f-116) | a working choice under an open finding | `.test Clause.notControlled (controlled v = false) <\|` |
| <a id="starg.index"></a>`starg.index` | bind | condition; **invalid** if it fails | `starg.stack` | num is the index of an argument the method's signature declares, this first; in a method with a variable-length argument list, of one of the fixed arguments | §III.3.61, Correctness, sentence 1 ([§III.3.61](../by-section.md#III.3.61))<br>§III.3.61, Description, paragraph 2 ([§III.3.61](../by-section.md#III.3.61))<br>§III.3.19, Description, last paragraph ("the arg0 parameter/this pointer is accessed as argument 0") ([§III.3.19](../by-section.md#III.3.19))<br>§I.12.3.2.2, paragraph 1 ("Both arrays start at 0") ([§I.12.3.2.2](../by-section.md#I.12.3.2.2))<br>§I.12.3.2.3, last paragraph ("only these can be accessed directly using the ldarg, starg, and ldarga instructions") ([§I.12.3.2.3](../by-section.md#I.12.3.2.3))<br>§I.8.6.1.5, the note on argument numbering ([§I.8.6.1.5](../by-section.md#I.8.6.1.5))<br>Finding [F-101](../by-finding.md#f-101) | a working choice under an open finding | `.bind Clause.index args[num]?.attach fun ⟨t, ht⟩ =>` |
| <a id="starg.correct"></a>`starg.correct` | test | condition; **invalid** if it fails | `starg.stack`, `starg.index` | the value's type is verifier-assignable-to the argument's type, or the value is a native int and the argument's type is a managed pointer type<br>**Left out.** That the garbage collector then tracks the value is dynamic. | §III.3.61, Correctness, sentence 2 ([§III.3.61](../by-section.md#III.3.61))<br>§III.3.61, Description, paragraph 1, sentence 2 ([§III.3.61](../by-section.md#III.3.61))<br>§III.3.61, Verifiability ([§III.3.61](../by-section.md#III.3.61))<br>§III.1.6, paragraph 2 ("Correct CIL also allows a native int to be passed as a byref (&)") ([§III.1.6](../by-section.md#III.1.6))<br>§III.1.8.1.2.3, paragraph 2 and rules 1-9 ([§III.1.8.1.2.3](../by-section.md#III.1.8.1.2.3))<br>Finding [F-109](../by-finding.md#f-109)<br>Finding [F-112](../by-finding.md#f-112) | a working choice under an open finding | `.test Clause.correct (VerifierIn p rd v t ∨ (v = .integer .native false ∧ managed rd t = true)) <\|` |
| <a id="starg.verifiable"></a>`starg.verifiable` | test | condition; **unverifiable** if it fails | `starg.stack`, `starg.index` | the value's type is verifier-assignable-to the argument's type | §III.3.61, Verifiability ([§III.3.61](../by-section.md#III.3.61))<br>§III.3.61, Description, paragraph 1, sentence 2 ([§III.3.61](../by-section.md#III.3.61))<br>§III.1.6, paragraph 2 ("as with the starg (§III.3.61) instruction, is determined by the verifier-assignable-to relation") ([§III.1.6](../by-section.md#III.1.6))<br>§III.1.8.1.2.3, paragraph 2 and rules 1-9 ([§III.1.8.1.2.3](../by-section.md#III.1.8.1.2.3))<br>§I.8.3.1, sentence 1 ([§I.8.3.1](../by-section.md#I.8.3.1))<br>Finding [F-109](../by-finding.md#f-109)<br>Finding [F-112](../by-finding.md#f-112) | a working choice under an open finding | `.test Clause.verifiable (VerifierIn p rd v t) <\|` |
| <a id="starg.result"></a>`starg.result` | done | defines the result | `starg.stack`, `starg.index` | the value is popped, and control falls through<br>**Left out.** The state does not record that the argument was written, where an address stored in it came from, or that it now holds this. The Verifiability paragraph of call (§III.3.19) and item 6 of that of newobj for a delegate (§III.4.21) ask that the body "does not contain starg.s 0, starg 0 or ldarga.s 0, ldarga 0": that is a condition on a whole method. The truncation and rounding of the value (Description, paragraph 3, and §III.1.1.1) are dynamic. | §III.3.61, Stack Transition ([§III.3.61](../by-section.md#III.3.61))<br>§III.3.61, Description, paragraph 1, sentence 1 ([§III.3.61](../by-section.md#III.3.61))<br>§III.1.8.1.1, the paragraph beginning "With the exception of the unconditional branch instructions", sentence 1 ([§III.1.8.1.1](../by-section.md#III.1.8.1.1)) | the text | `.done Clause.result (.fallThrough (s.withStack s.stack.tail))` |

The limit on the depth of the stack (§III.1.7.4) is not a clause of this rule. It belongs to the judgment on a whole method, which is not yet written.

## The rule as written

Each row of the table is a line of this rule. Where the rule uses a group of shared clauses, one line below may stand for several rows: the group's own lines state them.

```lean
/-- `p`: the program; `rd`: the reading of the shared definitions in force; `args`: the types
of the method's arguments, `this` first for an instance method, the fixed arguments only;
`uninitThis`: argument 0 is an uninitialized `this` here; `num`: the operand;
`topIsUninitThis`: the value on top of the stack is one; `s`: the state before the
instruction; `d`: a decision of verifier-assignable-to for the value and the argument. "A
native int" is the stack type native int, and "a byref (&)" an argument whose type is a
managed pointer type (`managed`). -/
def rule (p : Program) (rd : Reading) (args : List Ty) (uninitThis : Bool) (num : Nat)
    (topIsUninitThis : Bool) (s : State Ty) [d : Decision p rd s.stack.head? args[num]?] :
    Rule Clause (Succ Ty) shape :=
  .test Clause.early (num ≠ 0 ∨ uninitThis = false) <|
  .test Clause.sourceThis (s.stack = [] ∨ topIsUninitThis = false) <|
  .note Clause.transport <|
  .bind Clause.stack s.stack.head?.attach fun ⟨v, hv⟩ =>
  .test Clause.notControlled (controlled v = false) <|
  .bind Clause.index args[num]?.attach fun ⟨t, ht⟩ =>
  letI := d ⟨v, hv⟩ ⟨t, ht⟩
  .test Clause.correct (VerifierIn p rd v t ∨ (v = .integer .native false ∧ managed rd t = true)) <|
  .test Clause.verifiable (VerifierIn p rd v t) <|
  .done Clause.result (.fallThrough (s.withStack s.stack.tail))
```

## Definitions the rule uses

Found by following the rule's own references: [`LoadsStores.controlled`](../definitions.md#Codicil.LoadsStores.controlled), [`LoadsStores.Decision`](../definitions.md#Codicil.LoadsStores.Decision), [`State`](../definitions.md#Codicil.State), [`State.withStack`](../definitions.md#Codicil.State.withStack), [`Succ`](../definitions.md#Codicil.Succ), [`Succ.fallThrough`](../definitions.md#Codicil.Succ.fallThrough), [`Types.Underlying`](../definitions.md#Codicil.Types.Underlying), [`Types.underlying`](../definitions.md#Codicil.Types.underlying), [`Types.Reduced`](../definitions.md#Codicil.Types.Reduced), [`Types.reduced`](../definitions.md#Codicil.Types.reduced), [`Types.Scalar`](../definitions.md#Codicil.Types.Scalar), [`Types.scalar`](../definitions.md#Codicil.Types.scalar), [`Types.Verification`](../definitions.md#Codicil.Types.Verification), [`Types.verificationIn`](../definitions.md#Codicil.Types.verificationIn), [`Types.Intermediate`](../definitions.md#Codicil.Types.Intermediate), [`Types.intermediateIn`](../definitions.md#Codicil.Types.intermediateIn), [`Types.DirectBase`](../definitions.md#Codicil.Types.DirectBase), [`Types.directBase`](../definitions.md#Codicil.Types.directBase), [`Types.Interfaces`](../definitions.md#Codicil.Types.Interfaces), [`Types.interfaces`](../definitions.md#Codicil.Types.interfaces), [`Types.Reference`](../definitions.md#Codicil.Types.Reference), [`Types.reference`](../definitions.md#Codicil.Types.reference), [`Types.rank`](../definitions.md#Codicil.Types.rank), [`Types.Rule6Shapes`](../definitions.md#Codicil.Types.Rule6Shapes), [`Types.managed`](../definitions.md#Codicil.Types.managed), [`Types.Fact`](../definitions.md#Codicil.Types.Fact), [`Types.Holds`](../definitions.md#Codicil.Types.Holds), [`Types.VerifierIn`](../definitions.md#Codicil.Types.VerifierIn), [`Types.Width`](../definitions.md#Codicil.Types.Width), [`Types.TypeKind`](../definitions.md#Codicil.Types.TypeKind), [`Types.ArrayShape`](../definitions.md#Codicil.Types.ArrayShape), [`Types.ConventionKey`](../definitions.md#Codicil.Types.ConventionKey), [`Types.Receiver`](../definitions.md#Codicil.Types.Receiver), [`Types.Ty`](../definitions.md#Codicil.Types.Ty), [`Types.Args`](../definitions.md#Codicil.Types.Args), [`Types.Variance`](../definitions.md#Codicil.Types.Variance), [`Types.Program`](../definitions.md#Codicil.Types.Program), [`Types.ValueType`](../definitions.md#Codicil.Types.ValueType), [`Types.valueType`](../definitions.md#Codicil.Types.valueType), [`Types.BoxableValue`](../definitions.md#Codicil.Types.BoxableValue), [`Types.boxableValue`](../definitions.md#Codicil.Types.boxableValue), [`Types.UnmanagedReading`](../definitions.md#Codicil.Types.UnmanagedReading), [`Types.Reading`](../definitions.md#Codicil.Types.Reading).

## Open points

Points raised against this rule that are not settled. Each is to be taken up when the rule is drafted again.

- Whether an uninitialized this may be used here is not settled (findings F-108 and F-110). The working choice follows the words "No operations can be performed" of §III.1.8.1.4. The state carries no mark for such a value: the rule takes the mark as an input, which the judgment on a whole method, not written yet, is to supply.
- The type of argument 0 in a virtual method of a value type is not settled: §I.8.6.1.5 and §I.8.9.7 contradict §II.13.3. The rule reads the type from its input, so no outcome is reported as resting on it. Finding F-102.
- The working choice of finding F-109, that a store starg's Correctness paragraph does not name is invalid, is the opposite of that of finding F-001 on the parallel sentence for call.
- Findings on the shared definitions of types bear on verifier-assignable-to: F-011, F-030 to F-033 and F-036 to F-051. No clause cites them, so they are not counted in what an outcome rests on.

## Findings

A finding is an open question about how to read the sources. The clauses of this rule cite these findings. A rejection rests on the findings of the clauses that failed. An acceptance rests on those marked, which have a reading that would reject more.

- [F-108](../by-finding.md#f-108): No. Replacing an uninitialized this is an operation outside those §III.1.8.1.4 allows, and is unverifiable.
- [F-110](../by-finding.md#f-110): No. The store is outside the operations §III.1.8.1.4 allows, and is unverifiable.
- [F-111](../by-finding.md#f-111) (an acceptance rests on it): Storing a byref or a typed reference within the method's own frame is allowed. The restriction is on what is done with the pointer in the end: passing it on or using what it points to.
- [F-116](../by-finding.md#f-116): Yes, as the text reads: each of the four instructions is invalid when the value on top of the stack is a controlled-mutability managed pointer.
- [F-101](../by-finding.md#f-101): A valid argument index is an index into the arguments that the method's signature declares, this first for an instance method: in a method with a variable-length argument list, the fixed arguments only. Any other index makes the instruction invalid.
- [F-109](../by-finding.md#f-109): It closes the set. A store is correct when the value's type is verifier-assignable-to the argument's type, or the value is a native int and the argument's type is a managed pointer type. Any other store is invalid. The store of a native int to a byref is correct and unverifiable.
- [F-112](../by-finding.md#f-112) (an acceptance rests on it): Yes. The table is informative, and the normative paragraph of starg governs.
