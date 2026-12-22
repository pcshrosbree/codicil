# ldarga

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

| | |
|---|---|
| Forms covered | `ldarga argNum`, `ldarga.s argNum` |
| Parameterised by | the index of the argument |
| Described in | §III.3.39, whole section |
| Written by | Two blind authors: each drafted the rule from the sources without seeing the other's draft, and the two drafts were reconciled. |

## Clauses

One row for each clause of the rule (a clause is one named condition or step), in the order of the rule. **Line** is how the clause stands in the rule: a `bind` line finds a value that later lines use, a `test` line states a condition, a `note` line states something that always holds, and the `done` line gives the result. **Needs** lists the clauses that must hold before this one is checked. If several conditions fail, the verdict is **invalid** if any of them is marked invalid, and **unverifiable** otherwise (section 5 of [the rule format](../../rule-format.md)). **Rests on** is the weakest ground among the clause's sources; a working choice is the reading the rules use while a finding is open, and findings are explained under **Findings** below. **Lean** is the line that states the clause; a clause shared with other rules is stated in its group.

| Clause | Line | Kind | Needs | Statement | Sources | Rests on | Lean |
|---|---|---|---|---|---|---|---|
| <a id="ldarga.early"></a>`ldarga.early` | test | condition; **unverifiable** if it fails |  | the argument is not an uninitialized this<br>**Left out.** That argument 0 is an uninitialized this is an input of the rule. The state does not carry it: it would have to record, along each path of a constructor, whether the base class constructor has been called. | §III.1.8.1.4, paragraph 2 ("No operations can be performed on an uninitialized this except for storing into and loading from the object’s fields.") ([§III.1.8.1.4](../by-section.md#III.1.8.1.4))<br>Finding [F-104](../by-finding.md#f-104) | a working choice under an open finding | `.test Clause.early (argNum ≠ 0 ∨ uninitThis = false) <\|` |
| <a id="ldarga.method"></a>`ldarga.method` | note | records what is accepted |  | the address of an argument of method pointer type may be loaded | §III.3.39, Verifiability ([§III.3.39](../by-section.md#III.3.39))<br>Finding [F-106](../by-finding.md#f-106) | a working choice under an open finding | `.note Clause.method <\|` |
| <a id="ldarga.typed"></a>`ldarga.typed` | note | records what is accepted |  | the address of an argument of type typedref may be loaded | Augments, Ref Fields, “I.8.2.1.1 Managed pointers and related types”, amending §I.8.2.1.1 ([§I.8.2.1.1](../by-section.md#I.8.2.1.1))<br>§I.8.6.1.2, the list of location constraints, to which the augments document adds the byref constraint ([§I.8.6.1.2](../by-section.md#I.8.6.1.2))<br>Augments, Ref Fields, “I.8.6.1.2”, amending §I.8.6.1.2 ([§I.8.6.1.2](../by-section.md#I.8.6.1.2))<br>Finding [F-107](../by-finding.md#f-107) | a working choice under an open finding | `.note Clause.typed <\|` |
| <a id="ldarga.index"></a>`ldarga.index` | bind | condition; **invalid** if it fails |  | argNum is the index of an argument the method's signature declares, this first; in a method with a variable-length argument list, of one of the fixed arguments | §III.3.39, Correctness ([§III.3.39](../by-section.md#III.3.39))<br>§III.3.39, Description, paragraph 1, sentence 1, and paragraph 2 ([§III.3.39](../by-section.md#III.3.39))<br>§III.3.19, Description, last paragraph ("the arg0 parameter/this pointer is accessed as argument 0") ([§III.3.19](../by-section.md#III.3.19))<br>§I.12.3.2.2, paragraph 1 ("Both arrays start at 0") ([§I.12.3.2.2](../by-section.md#I.12.3.2.2))<br>§I.12.3.2.3, last paragraph ("only these can be accessed directly using the ldarg, starg, and ldarga instructions") ([§I.12.3.2.3](../by-section.md#I.12.3.2.3))<br>§I.8.6.1.5, the note on argument numbering ([§I.8.6.1.5](../by-section.md#I.8.6.1.5))<br>Finding [F-101](../by-finding.md#f-101) | a working choice under an open finding | `.bind Clause.index args[argNum]? fun t =>` |
| <a id="ldarga.notPointer"></a>`ldarga.notPointer` | test | condition; **invalid** if it fails | `ldarga.index` | the argument's type is not a managed pointer type | §III.1.1.5.2, the item "A managed pointer cannot point to another managed pointer, but it can point to an object reference or a value type." ([§III.1.1.5.2](../by-section.md#III.1.1.5.2))<br>§I.8.6.1.2, the list of location constraints, to which the augments document adds the byref constraint ([§I.8.6.1.2](../by-section.md#I.8.6.1.2))<br>Augments, Ref Fields, “I.8.6.1.2”, amending §I.8.6.1.2 ([§I.8.6.1.2](../by-section.md#I.8.6.1.2))<br>§I.12.1.6.1, Table I.8, row Argument ([§I.12.1.6.1](../by-section.md#I.12.1.6.1))<br>Finding [F-105](../by-finding.md#f-105) | a working choice under an open finding | `.test Clause.notPointer (managed rd t = false) <\|` |
| <a id="ldarga.result"></a>`ldarga.result` | done | defines the result | `ldarga.index` | a managed pointer to the verification type of the argument's type is pushed, and control falls through<br>**Left out.** The state does not record which slot the address points to, or that it is not to be used after the method returns. The Verifiability paragraph of call (§III.3.19) and item 6 of that of newobj for a delegate (§III.4.21) ask that the body "does not contain starg.s 0, starg 0 or ldarga.s 0, ldarga 0": that is a condition on a whole method. That the address is aligned, and can be converted without pinning, concerns execution. | §III.3.39, Stack Transition ([§III.3.39](../by-section.md#III.3.39))<br>§III.3.39, Description, paragraph 1, last sentence ("The result is a managed pointer (type &).") ([§III.3.39](../by-section.md#III.3.39))<br>§III.3.39, Verifiability ([§III.3.39](../by-section.md#III.3.39))<br>§I.8.7, Definitions, "The verification type" ([§I.8.7](../by-section.md#I.8.7))<br>Augments, Transient pointers, “Transient pointers”, amending §III.3.39 ([§III.3.39](../by-section.md#III.3.39))<br>Augments, Transient pointers, “Transient pointers”, amending §I.12.3.2.1 ([§I.12.3.2.1](../by-section.md#I.12.3.2.1))<br>§III.1.8.1.1, the paragraph beginning "With the exception of the unconditional branch instructions", sentence 1 ([§III.1.8.1.1](../by-section.md#III.1.8.1.1))<br>Finding [F-011](../by-finding.md#f-011)<br>Finding [F-037](../by-finding.md#f-037) | a working choice under an open finding | `.done Clause.result (.fallThrough (s.push (.byref (verificationIn rd t))))` |

The limit on the depth of the stack (§III.1.7.4) is not a clause of this rule. It belongs to the judgment on a whole method, which is not yet written.

## The rule as written

Each row of the table is a line of this rule. Where the rule uses a group of shared clauses, one line below may stand for several rows: the group's own lines state them.

```lean
/-- `rd`: the reading of the shared definitions in force; `args`: the types of the method's
arguments, `this` first for an instance method, the fixed arguments only; `uninitThis`:
argument 0 is an uninitialized `this` here; `argNum`: the operand; `s`: the state before
the instruction. -/
def rule (rd : Reading) (args : List Ty) (uninitThis : Bool) (argNum : Nat) (s : State Ty) :
    Rule Clause (Succ Ty) shape :=
  .test Clause.early (argNum ≠ 0 ∨ uninitThis = false) <|
  .note Clause.method <|
  .note Clause.typed <|
  .bind Clause.index args[argNum]? fun t =>
  .test Clause.notPointer (managed rd t = false) <|
  .done Clause.result (.fallThrough (s.push (.byref (verificationIn rd t))))
```

## Definitions the rule uses

Found by following the rule's own references: [`State`](../definitions.md#Codicil.State), [`State.push`](../definitions.md#Codicil.State.push), [`Succ`](../definitions.md#Codicil.Succ), [`Succ.fallThrough`](../definitions.md#Codicil.Succ.fallThrough), [`Types.Underlying`](../definitions.md#Codicil.Types.Underlying), [`Types.underlying`](../definitions.md#Codicil.Types.underlying), [`Types.Reduced`](../definitions.md#Codicil.Types.Reduced), [`Types.reduced`](../definitions.md#Codicil.Types.reduced), [`Types.Scalar`](../definitions.md#Codicil.Types.Scalar), [`Types.scalar`](../definitions.md#Codicil.Types.scalar), [`Types.Verification`](../definitions.md#Codicil.Types.Verification), [`Types.verificationIn`](../definitions.md#Codicil.Types.verificationIn), [`Types.managed`](../definitions.md#Codicil.Types.managed), [`Types.Width`](../definitions.md#Codicil.Types.Width), [`Types.TypeKind`](../definitions.md#Codicil.Types.TypeKind), [`Types.ArrayShape`](../definitions.md#Codicil.Types.ArrayShape), [`Types.ConventionKey`](../definitions.md#Codicil.Types.ConventionKey), [`Types.Receiver`](../definitions.md#Codicil.Types.Receiver), [`Types.Ty`](../definitions.md#Codicil.Types.Ty), [`Types.Args`](../definitions.md#Codicil.Types.Args), [`Types.UnmanagedReading`](../definitions.md#Codicil.Types.UnmanagedReading), [`Types.Reading`](../definitions.md#Codicil.Types.Reading).

## Open points

Points raised against this rule that are not settled. Each is to be taken up when the rule is drafted again.

- Whether an uninitialized this may be used here is not settled (finding F-104). The working choice follows the words "No operations can be performed" of §III.1.8.1.4. The state carries no mark for such a value: the rule takes the mark as an input, which the judgment on a whole method, not written yet, is to supply.
- The type of argument 0 in a virtual method of a value type is not settled: §I.8.6.1.5 and §I.8.9.7 contradict §II.13.3 and §I.12.1.6.2.4. The rule reads the type from its input, so no outcome is reported as resting on it. Finding F-102.
- Whether the translation of unmanaged pointer types into native unsigned int (§I.12.1.1.1) reaches the element of a managed pointer type is not settled. Under the working choice of finding F-011 it does not. The address of an argument of type int32* is then a native int&, which starg does not accept in an argument of type int32*&.

## Findings

A finding is an open question about how to read the sources. The clauses of this rule cite these findings. A rejection rests on the findings of the clauses that failed. An acceptance rests on those marked, which have a reading that would reject more.

- [F-104](../by-finding.md#f-104): Taking the address of the argument slot that holds an uninitialized this is outside the uses that §III.1.8.1.4 allows, and is unverifiable.
- [F-106](../by-finding.md#f-106) (an acceptance rests on it): The address of a slot of method-pointer type may be taken. The normative paragraphs state no exception, and a method pointer is not a managed pointer.
- [F-107](../by-finding.md#f-107) (an acceptance rests on it): The address of a slot of type typedref may be taken. The amended text permits a managed pointer to a byref-like type, and a typed reference is one.
- [F-101](../by-finding.md#f-101): A valid argument index is an index into the arguments that the method's signature declares, this first for an instance method: in a method with a variable-length argument list, the fixed arguments only. Any other index makes the instruction invalid.
- [F-105](../by-finding.md#f-105): The type the instruction would push is one the standard says cannot exist, so the standard gives the use no meaning, and the instruction is invalid.
- [F-011](../by-finding.md#f-011) (an acceptance rests on it): An unmanaged pointer on the stack has type native int, as stind says and as §I.12.1.1.1 and §I.8.7 together imply. ldind accepts as an address a managed pointer or a native int. Under this choice native int is the verification type of an unmanaged pointer type. The choice has a consequence for managed pointers to such a type. Rule 2 of the verification type (§I.8.7) is for "a managed pointer type S&" where the reduced type of S is one of the types it lists, and int32* is not one of them. So rule 3 applies, "Otherwise, the verification type is itself", and int32*& is its own verification type. But ldloca pushes a managed pointer to "the verification type (§I.8.7) of the local variable" (§III.3.44), which for a local variable of type int32* is native int&. So with local variable 0 of type int32* and local variable 1 of type int32*&, ldloca 0 followed by stloc 1 is unverifiable under this choice, and both other readings accept it. The same address stored to a local variable of type native int& is accepted under this choice only. ldarga and starg behave alike, except that starg makes the rejected store invalid. Whether the translation of §I.12.1.1.1 reaches the element of a managed pointer type is not settled.
- [F-037](../by-finding.md#f-037) (an acceptance rests on it): "Itself" is the underlying type of T (`Reduced`): an enumeration over bool or char reduces to bool or char, and its verification type is int8 or int16.
