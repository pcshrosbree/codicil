# ldarg

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

| | |
|---|---|
| Forms covered | `ldarg num`, `ldarg.s num`, `ldarg.0`, `ldarg.1`, `ldarg.2`, `ldarg.3` |
| Parameterised by | the index of the argument |
| Described in | §III.3.38, whole section |
| Written by | Two blind authors: each drafted the rule from the sources without seeing the other's draft, and the two drafts were reconciled. |

## Clauses

One row for each clause of the rule (a clause is one named condition or step), in the order of the rule. **Line** is how the clause stands in the rule: a `bind` line finds a value that later lines use, a `test` line states a condition, a `note` line states something that always holds, and the `done` line gives the result. **Needs** lists the clauses that must hold before this one is checked. If several conditions fail, the verdict is **invalid** if any of them is marked invalid, and **unverifiable** otherwise (section 5 of [the rule format](../../rule-format.md)). **Rests on** is the weakest ground among the clause's sources; a working choice is the reading the rules use while a finding is open, and findings are explained under **Findings** below. **Lean** is the line that states the clause; a clause shared with other rules is stated in its group.

| Clause | Line | Kind | Needs | Statement | Sources | Rests on | Lean |
|---|---|---|---|---|---|---|---|
| <a id="ldarg.receiver"></a>`ldarg.receiver` | note | records what is accepted |  | an uninitialized this may be loaded<br>**Left out.** The value pushed is then an uninitialized this. The state has no mark for one, so the rule cannot record it. To check later uses, the state would have to carry the mark on a stack slot, and whether the base class constructor has been called on the path so far. | §III.1.8.1.4, paragraph 2 ("No operations can be performed on an uninitialized this except for storing into and loading from the object’s fields.") ([§III.1.8.1.4](../by-section.md#III.1.8.1.4))<br>Finding [F-103](../by-finding.md#f-103) | a working choice under an open finding | `.note Clause.receiver <\|` |
| <a id="ldarg.index"></a>`ldarg.index` | bind | condition; **invalid** if it fails |  | num is the index of an argument the method's signature declares, this first; in a method with a variable-length argument list, of one of the fixed arguments | §III.3.38, Correctness ([§III.3.38](../by-section.md#III.3.38))<br>§III.3.38, Description, paragraph 1, sentence 1, and paragraph 3 ([§III.3.38](../by-section.md#III.3.38))<br>§III.3.19, Description, last paragraph ("the arg0 parameter/this pointer is accessed as argument 0") ([§III.3.19](../by-section.md#III.3.19))<br>§I.12.3.2.2, paragraph 1 ("Both arrays start at 0") ([§I.12.3.2.2](../by-section.md#I.12.3.2.2))<br>§I.12.3.2.3, last paragraph ("only these can be accessed directly using the ldarg, starg, and ldarga instructions") ([§I.12.3.2.3](../by-section.md#I.12.3.2.3))<br>§I.8.6.1.5, the note on argument numbering ([§I.8.6.1.5](../by-section.md#I.8.6.1.5))<br>Finding [F-101](../by-finding.md#f-101) | a working choice under an open finding | `.bind Clause.index args[num]? fun t =>` |
| <a id="ldarg.result"></a>`ldarg.result` | done | defines the result | `ldarg.index` | the intermediate type of the argument's type is pushed, and control falls through<br>**Left out.** The state does not record that the value came from argument 0. The Verifiability paragraph of call (§III.3.19) and item 6 of that of newobj for a delegate (§III.4.21) ask whether an instance reference "is the result of ldarg.s 0, ldarg 0 or ldarg.0". Nor does it record where an address came from or how long it lives. The conversion of the value to its intermediate type is a matter of execution, not of types. | §III.3.38, Stack Transition ([§III.3.38](../by-section.md#III.3.38))<br>§III.3.38, Description, paragraph 1, sentence 2, and paragraph 4 ([§III.3.38](../by-section.md#III.3.38))<br>§III.3.38, Verifiability ([§III.3.38](../by-section.md#III.3.38))<br>§I.8.7, Definitions, "The intermediate type of a type T" ([§I.8.7](../by-section.md#I.8.7))<br>§III.1.8.1.1, the paragraph beginning "With the exception of the unconditional branch instructions", sentence 1 ([§III.1.8.1.1](../by-section.md#III.1.8.1.1))<br>Finding [F-011](../by-finding.md#f-011)<br>Finding [F-037](../by-finding.md#f-037) | a working choice under an open finding | `.done Clause.result (.fallThrough (s.push (intermediateIn rd t)))` |

The limit on the depth of the stack (§III.1.7.4) is not a clause of this rule. It belongs to the judgment on a whole method, which is not yet written.

## The rule as written

Each row of the table is a line of this rule. Where the rule uses a group of shared clauses, one line below may stand for several rows: the group's own lines state them.

```lean
/-- `rd`: the reading of the shared definitions in force; `args`: the types of the method's
arguments, `this` first for an instance method, the fixed arguments only; `num`: the
operand; `s`: the state before the instruction. -/
def rule (rd : Reading) (args : List Ty) (num : Nat) (s : State Ty) :
    Rule Clause (Succ Ty) shape :=
  .note Clause.receiver <|
  .bind Clause.index args[num]? fun t =>
  .done Clause.result (.fallThrough (s.push (intermediateIn rd t)))
```

## Definitions the rule uses

Found by following the rule's own references: [`State`](../definitions.md#Codicil.State), [`State.push`](../definitions.md#Codicil.State.push), [`Succ`](../definitions.md#Codicil.Succ), [`Succ.fallThrough`](../definitions.md#Codicil.Succ.fallThrough), [`Types.Underlying`](../definitions.md#Codicil.Types.Underlying), [`Types.underlying`](../definitions.md#Codicil.Types.underlying), [`Types.Reduced`](../definitions.md#Codicil.Types.Reduced), [`Types.reduced`](../definitions.md#Codicil.Types.reduced), [`Types.Scalar`](../definitions.md#Codicil.Types.Scalar), [`Types.scalar`](../definitions.md#Codicil.Types.scalar), [`Types.Pointee`](../definitions.md#Codicil.Types.Pointee), [`Types.pointee`](../definitions.md#Codicil.Types.pointee), [`Types.Verification`](../definitions.md#Codicil.Types.Verification), [`Types.verificationIn`](../definitions.md#Codicil.Types.verificationIn), [`Types.Intermediate`](../definitions.md#Codicil.Types.Intermediate), [`Types.intermediateIn`](../definitions.md#Codicil.Types.intermediateIn), [`Types.Width`](../definitions.md#Codicil.Types.Width), [`Types.TypeKind`](../definitions.md#Codicil.Types.TypeKind), [`Types.ArrayShape`](../definitions.md#Codicil.Types.ArrayShape), [`Types.ConventionKey`](../definitions.md#Codicil.Types.ConventionKey), [`Types.Receiver`](../definitions.md#Codicil.Types.Receiver), [`Types.Ty`](../definitions.md#Codicil.Types.Ty), [`Types.Args`](../definitions.md#Codicil.Types.Args), [`Types.UnmanagedReading`](../definitions.md#Codicil.Types.UnmanagedReading), [`Types.Reading`](../definitions.md#Codicil.Types.Reading).

## Open points

Points raised against this rule that are not settled. Each is to be taken up when the rule is drafted again.

- Whether an uninitialized this may be used here is not settled (finding F-103). The working choice follows the words "No operations can be performed" of §III.1.8.1.4. The state carries no mark for such a value, so ldarg does not say that it pushes one. The judgment on a whole method, not written yet, is to supply the mark to the rules that read it.
- The type of argument 0 in a virtual method of a value type is not settled: §I.8.6.1.5 and §I.8.9.7 contradict §II.13.3 and §I.12.1.6.2.4. The rule reads the type from its input, so no outcome is reported as resting on it. Finding F-102.

## Findings

A finding is an open question about how to read the sources. The clauses of this rule cite these findings. A rejection rests on the findings of the clauses that failed. An acceptance rests on those marked, which have a reading that would reject more.

- [F-103](../by-finding.md#f-103) (an acceptance rests on it): ldarg may load an uninitialized this: the load is not itself an operation on it. The restriction falls on what is then done with the value.
- [F-101](../by-finding.md#f-101): A valid argument index is an index into the arguments that the method's signature declares, this first for an instance method: in a method with a variable-length argument list, the fixed arguments only. Any other index makes the instruction invalid.
- [F-011](../by-finding.md#f-011) (an acceptance rests on it): An unmanaged pointer on the stack has type native int, as stind says and as §I.12.1.1.1 and §I.8.7 together imply. ldind accepts as an address a managed pointer or a native int. Native int is the verification type of an unmanaged pointer type, and native int& is that of a managed pointer to one. The second of these follows a decision of the maintainer of 2026-12-21 on this working choice. Its ground: §I.12.1.1.1 translates an unmanaged pointer type into native unsigned int "for use by the VES"; rule 1 of the verification type (§I.8.7) gives native unsigned int the verification type native int; and rule 2 gives native int& for a managed pointer whose element has the reduced type native int. The letter of rule 2 does not give it. That rule is for "a managed pointer type S&" where the reduced type of S is one of the types it lists, and int32* is not one of them, so without the decision rule 3 applies, "Otherwise, the verification type is itself", and int32*& is its own verification type. The decision does not touch the reduced type, and so not the element type of an array. On the loads and stores: ldloca pushes a managed pointer to "the verification type (§I.8.7) of the local variable" (§III.3.44), which for a local variable of type int32* is native int&. That address may be stored to a local variable of type int32*& and to one of type native int&. ldarga and starg behave alike. A consequence of the decision: int32*& and int64*& have the same verification type, so a managed pointer to one unmanaged pointer type is pointer-element-compatible-with (§I.8.7.2) a managed pointer to any other (`unmanaged_byref_pointer`), and may be stored where the other is expected. The unmanaged pointer types themselves are related in the same way under this choice (`unmanaged_native_both`). The finding stays open for observation. Request OR-021 has cases on the stores, and request OR-016 has one on arithmetic. One exception to what follows about the other readings: each accepts a store that this choice rejects if a generic parameter X is constrained to an unmanaged pointer type, or to a managed pointer to one. Take X constrained to int32*, and a store of boxed X to a slot of type int32*. Under each other reading int32* is its own verification type, and rule 8 of verifier-assignable-to takes boxed X to it. Under this choice the slot has the verification type native int, and no rule takes boxed X to that (`boxed_param_unmanaged_constraint`). Whether a program may declare such a constraint is not settled; finding F-031 gives the passages of §II.9.11.
- [F-037](../by-finding.md#f-037) (an acceptance rests on it): "Itself" is the underlying type of T (`Reduced`): an enumeration over bool or char reduces to bool or char, and its verification type is int8 or int16.
