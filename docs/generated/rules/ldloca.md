# ldloca

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

| | |
|---|---|
| Forms covered | `ldloca indx`, `ldloca.s indx` |
| Parameterised by | the index of the local variable |
| Described in | §III.3.44, whole section |
| Written by | Two blind authors: each drafted the rule from the sources without seeing the other's draft, and the two drafts were reconciled. |

## Clauses

One row for each clause of the rule (a clause is one named condition or step), in the order of the rule. **Line** is how the clause stands in the rule: a `bind` line finds a value that later lines use, a `test` line states a condition, a `note` line states something that always holds, and the `done` line gives the result. **Needs** lists the clauses that must hold before this one is checked. If several conditions fail, the verdict is **invalid** if any of them is marked invalid, and **unverifiable** otherwise (section 5 of [the rule format](../../rule-format.md)). **Rests on** is the weakest ground among the clause's sources; a working choice is the reading the rules use while a finding is open, and findings are explained under **Findings** below. **Lean** is the line that states the clause; a clause shared with other rules is stated in its group.

| Clause | Line | Kind | Needs | Statement | Sources | Rests on | Lean |
|---|---|---|---|---|---|---|---|
| <a id="ldloca.range"></a>`ldloca.range` | test | condition; **invalid** if it fails |  | indx is at most 65534 | §III.3.44, Correctness, sentence 2 ([§III.3.44](../by-section.md#III.3.44)) | the text | `.test Clause.range (indx ≤ 65534) <\|` |
| <a id="ldloca.init"></a>`ldloca.init` | test | condition; **unverifiable** if it fails |  | the method's localsinit flag is set<br>**Left out.** The Verifiability paragraph also accepts an initialization "by previous instructions (where the CLI performs definite-assignment analysis)". The rule makes no such analysis, and the state does not record which local variables have been assigned. | §III.3.44, Verifiability, sentence 2 ([§III.3.44](../by-section.md#III.3.44))<br>§III.3.44, Exceptions ([§III.3.44](../by-section.md#III.3.44))<br>§III.1.8.1.1, paragraph 2 ("verifiable methods shall have the localsinit bit set") ([§III.1.8.1.1](../by-section.md#III.1.8.1.1))<br>Finding [F-006](../by-finding.md#f-006)<br>Finding [F-114](../by-finding.md#f-114) | a working choice under an open finding | `.test Clause.init (localsInit = true) <\|` |
| <a id="ldloca.method"></a>`ldloca.method` | note | records what is accepted |  | the address of a local variable of method pointer type may be loaded | §III.3.44, Verifiability, sentence 1 ([§III.3.44](../by-section.md#III.3.44))<br>Finding [F-106](../by-finding.md#f-106) | a working choice under an open finding | `.note Clause.method <\|` |
| <a id="ldloca.typed"></a>`ldloca.typed` | note | records what is accepted |  | the address of a local variable of type typedref may be loaded | Augments, Ref Fields, “I.8.2.1.1 Managed pointers and related types”, amending §I.8.2.1.1 ([§I.8.2.1.1](../by-section.md#I.8.2.1.1))<br>§I.8.6.1.2, the list of location constraints, to which the augments document adds the byref constraint ([§I.8.6.1.2](../by-section.md#I.8.6.1.2))<br>Augments, Ref Fields, “I.8.6.1.2”, amending §I.8.6.1.2 ([§I.8.6.1.2](../by-section.md#I.8.6.1.2))<br>Finding [F-107](../by-finding.md#f-107) | a working choice under an open finding | `.note Clause.typed <\|` |
| <a id="ldloca.index"></a>`ldloca.index` | bind | condition; **invalid** if it fails |  | indx is the index of a local variable of the method | §III.3.44, Correctness, sentence 1 ([§III.3.44](../by-section.md#III.3.44))<br>§III.3.44, Description, paragraph 1, sentence 1 ([§III.3.44](../by-section.md#III.3.44))<br>§I.12.3.2.2, paragraph 1 ("Both arrays start at 0") ([§I.12.3.2.2](../by-section.md#I.12.3.2.2)) | the text | `.bind Clause.index locals[indx]? fun t =>` |
| <a id="ldloca.notPointer"></a>`ldloca.notPointer` | test | condition; **invalid** if it fails | `ldloca.index` | the local variable's type is not a managed pointer type | §III.1.1.5.2, the item "A managed pointer cannot point to another managed pointer, but it can point to an object reference or a value type." ([§III.1.1.5.2](../by-section.md#III.1.1.5.2))<br>§I.8.6.1.2, the list of location constraints, to which the augments document adds the byref constraint ([§I.8.6.1.2](../by-section.md#I.8.6.1.2))<br>Augments, Ref Fields, “I.8.6.1.2”, amending §I.8.6.1.2 ([§I.8.6.1.2](../by-section.md#I.8.6.1.2))<br>§I.12.1.6.1, Table I.8, row Local Variable ([§I.12.1.6.1](../by-section.md#I.12.1.6.1))<br>Finding [F-105](../by-finding.md#f-105) | a working choice under an open finding | `.test Clause.notPointer (managed rd t = false) <\|` |
| <a id="ldloca.result"></a>`ldloca.result` | done | defines the result | `ldloca.index` | a managed pointer to the verification type of the local variable's type is pushed, and control falls through<br>**Left out.** The state does not record which slot the address points to, or that it is not to be used after the method returns. That the address is aligned, and can be converted without pinning, concerns execution. | §III.3.44, Stack Transition ([§III.3.44](../by-section.md#III.3.44))<br>§III.3.44, Description, paragraph 1, sentence 3 ("The result is a managed pointer (type &).") ([§III.3.44](../by-section.md#III.3.44))<br>§III.3.44, Verifiability, sentence 1 ([§III.3.44](../by-section.md#III.3.44))<br>§I.8.7, Definitions, "The verification type" ([§I.8.7](../by-section.md#I.8.7))<br>Augments, Transient pointers, “Transient pointers”, amending §III.3.44 ([§III.3.44](../by-section.md#III.3.44))<br>Augments, Transient pointers, “Transient pointers”, amending §I.12.3.2.1 ([§I.12.3.2.1](../by-section.md#I.12.3.2.1))<br>§III.1.8.1.1, the paragraph beginning "With the exception of the unconditional branch instructions", sentence 1 ([§III.1.8.1.1](../by-section.md#III.1.8.1.1))<br>Finding [F-011](../by-finding.md#f-011)<br>Finding [F-037](../by-finding.md#f-037) | a working choice under an open finding | `.done Clause.result (.fallThrough (s.push (.byref (verificationIn rd t))))` |

The limit on the depth of the stack (§III.1.7.4) is not a clause of this rule. It belongs to the judgment on a whole method, which is not yet written.

## The rule as written

Each row of the table is a line of this rule. Where the rule uses a group of shared clauses, one line below may stand for several rows: the group's own lines state them.

```lean
/-- `rd`: the reading of the shared definitions in force; `locals`: the types of the method's
local variables; `localsInit`: its `localsinit` flag; `indx`: the operand; `s`: the state
before the instruction. -/
def rule (rd : Reading) (locals : List Ty) (localsInit : Bool) (indx : Nat) (s : State Ty) :
    Rule Clause (Succ Ty) shape :=
  .test Clause.range (indx ≤ 65534) <|
  .test Clause.init (localsInit = true) <|
  .note Clause.method <|
  .note Clause.typed <|
  .bind Clause.index locals[indx]? fun t =>
  .test Clause.notPointer (managed rd t = false) <|
  .done Clause.result (.fallThrough (s.push (.byref (verificationIn rd t))))
```

## Definitions the rule uses

Found by following the rule's own references: [`State`](../definitions.md#Codicil.State), [`State.push`](../definitions.md#Codicil.State.push), [`Succ`](../definitions.md#Codicil.Succ), [`Succ.fallThrough`](../definitions.md#Codicil.Succ.fallThrough), [`Types.Underlying`](../definitions.md#Codicil.Types.Underlying), [`Types.underlying`](../definitions.md#Codicil.Types.underlying), [`Types.Reduced`](../definitions.md#Codicil.Types.Reduced), [`Types.reduced`](../definitions.md#Codicil.Types.reduced), [`Types.Scalar`](../definitions.md#Codicil.Types.Scalar), [`Types.scalar`](../definitions.md#Codicil.Types.scalar), [`Types.Verification`](../definitions.md#Codicil.Types.Verification), [`Types.verificationIn`](../definitions.md#Codicil.Types.verificationIn), [`Types.managed`](../definitions.md#Codicil.Types.managed), [`Types.Width`](../definitions.md#Codicil.Types.Width), [`Types.TypeKind`](../definitions.md#Codicil.Types.TypeKind), [`Types.ArrayShape`](../definitions.md#Codicil.Types.ArrayShape), [`Types.ConventionKey`](../definitions.md#Codicil.Types.ConventionKey), [`Types.Receiver`](../definitions.md#Codicil.Types.Receiver), [`Types.Ty`](../definitions.md#Codicil.Types.Ty), [`Types.Args`](../definitions.md#Codicil.Types.Args), [`Types.UnmanagedReading`](../definitions.md#Codicil.Types.UnmanagedReading), [`Types.Reading`](../definitions.md#Codicil.Types.Reading).

## Open points

Points raised against this rule that are not settled. Each is to be taken up when the rule is drafted again.

- Whether the translation of unmanaged pointer types into native unsigned int (§I.12.1.1.1) reaches the element of a managed pointer type is not settled. Under the working choice of finding F-011 it does not. The address of a local variable of type int32* is then a native int&, which stloc does not accept in a local variable of type int32*&.

## Findings

A finding is an open question about how to read the sources. The clauses of this rule cite these findings. A rejection rests on the findings of the clauses that failed. An acceptance rests on those marked, which have a reading that would reject more.

- [F-006](../by-finding.md#f-006): No definite-assignment analysis is made. Without localsinit, ldloc is unverifiable.
- [F-114](../by-finding.md#f-114) (an acceptance rests on it): The localsinit flag suffices for a local variable of value type too. With localsinit set, ldloca of a local variable of any type loads the address of an initialized value.
- [F-106](../by-finding.md#f-106) (an acceptance rests on it): The address of a slot of method-pointer type may be taken. The normative paragraphs state no exception, and a method pointer is not a managed pointer.
- [F-107](../by-finding.md#f-107) (an acceptance rests on it): The address of a slot of type typedref may be taken. The amended text permits a managed pointer to a byref-like type, and a typed reference is one.
- [F-105](../by-finding.md#f-105): The type the instruction would push is one the standard says cannot exist, so the standard gives the use no meaning, and the instruction is invalid.
- [F-011](../by-finding.md#f-011) (an acceptance rests on it): An unmanaged pointer on the stack has type native int, as stind says and as §I.12.1.1.1 and §I.8.7 together imply. ldind accepts as an address a managed pointer or a native int. Under this choice native int is the verification type of an unmanaged pointer type. The choice has a consequence for managed pointers to such a type. Rule 2 of the verification type (§I.8.7) is for "a managed pointer type S&" where the reduced type of S is one of the types it lists, and int32* is not one of them. So rule 3 applies, "Otherwise, the verification type is itself", and int32*& is its own verification type. But ldloca pushes a managed pointer to "the verification type (§I.8.7) of the local variable" (§III.3.44), which for a local variable of type int32* is native int&. So with local variable 0 of type int32* and local variable 1 of type int32*&, ldloca 0 followed by stloc 1 is unverifiable under this choice, and both other readings accept it. The same address stored to a local variable of type native int& is accepted under this choice only. ldarga and starg behave alike, except that starg makes the rejected store invalid. Whether the translation of §I.12.1.1.1 reaches the element of a managed pointer type is not settled.
- [F-037](../by-finding.md#f-037) (an acceptance rests on it): "Itself" is the underlying type of T (`Reduced`): an enumeration over bool or char reduces to bool or char, and its verification type is int8 or int16.
