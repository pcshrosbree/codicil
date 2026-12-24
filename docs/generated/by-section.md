# The rules, by section of the standard

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

Each section that a family, a group of shared clauses, a judgment on a whole method or a shared definition cites, with what cites it, the headings of the [augments document](augments.md) that amend it, a section within it or a section containing it, and the note that says why an amendment is not cited. In **Cited by**, a name such as `call` is a family, the forms of an instruction that one rule covers; `prefixes` and `calls` are groups of shared clauses; `method-flow` is the [judgment on control flow in a whole method](judgments/method-flow.md), and `method-marks` the [judgment on what is kept of `this` along its paths](judgments/method-marks.md); a name that begins `Codicil.` is a shared definition, listed on [the definitions page](definitions.md). Each note under a heading begins with the family, group, judgment or definition it is about. Where a heading has no note for a name under **Cited by**, that name cites the heading itself. The findings the notes name are listed in [the index by finding](by-finding.md).

<a id="I.4.2"></a>

## §I.4.2

Cited by: Codicil.Exceptions.RethrowNotInEmbeddedHandler.


<a id="I.8.2.1.1"></a>

## §I.8.2.1.1

Cited by: newarr, ret, calls, Codicil.Types.Ty, Codicil.Ret.HoldsAddress, Codicil.Calls.ThisCorrect.

- Augments, line 1000, Ref Fields, “I.8.2.1.1 Managed pointers and related types”.

<a id="I.8.2.2"></a>

## §I.8.2.2

Cited by: ldstr, Codicil.Types.Ty, Codicil.Types.ValueType.


<a id="I.8.2.3"></a>

## §I.8.2.3

Cited by: Codicil.Types.ObjectType.


<a id="I.8.2.4"></a>

## §I.8.2.4

Cited by: ceq, conv, box, isinst, ldflda, stfld, stelem, brfalse, brtrue, beq, bge, bge.un, bgt, bgt.un, ble, ble.un, blt, blt.un, bne.un, throw, callvirt, Codicil.Numeric.KindOf, Codicil.Objects.Parameter, Codicil.Types.BoxableValue, Codicil.Types.ValueType, Codicil.Types.DirectBase, Codicil.Types.Verifier, Codicil.Types.ObjectType, Codicil.Types.typedref_no_boxed_form.


<a id="I.8.3.1"></a>

## §I.8.3.1

Cited by: stloc, starg.


<a id="I.8.5.3"></a>

## §I.8.5.3

Cited by: ldflda, ldsfld, stfld, newobj, calls.

- Augments, line 434, Default Interface Methods, “Proposed specification change”.
  - ldflda, ldsfld, stfld, newobj: For §I.8.5.3.2 the text widens which types count as supporting the type of a member with family access, to types that implement it as an interface. What makes a member accessible is input here.

<a id="I.8.5.3.2"></a>

## §I.8.5.3.2

Cited by: calls.

- Augments, line 434, Default Interface Methods, “Proposed specification change”.

<a id="I.8.6.1.1"></a>

## §I.8.6.1.1

Cited by: Codicil.Types.BoxableValue, Codicil.Types.ValueType, Codicil.Types.typedref_no_boxed_form.

- Augments, line 1006, Ref Fields, “I.8.6.1.1”.

<a id="I.8.6.1.2"></a>

## §I.8.6.1.2

Cited by: ldloca, ldarga, ldtoken.

- Augments, line 1011, Ref Fields, “I.8.6.1.2”.
  - ldtoken: The text under this heading adds the byref constraint to the list of location constraints. What is cited here of §I.8.6.1.2 is the item on the literal constraint, which the text leaves as it is.

<a id="I.8.6.1.3"></a>

## §I.8.6.1.3

Cited by: Codicil.Types.BoxableValue, Codicil.Types.ValueType, Codicil.Types.typedref_no_boxed_form.

- Augments, line 1015, Ref Fields, “I.8.6.1.3”.

<a id="I.8.6.1.5"></a>

## §I.8.6.1.5

Cited by: ldarg, ldarga, starg, calls, Codicil.Calls.ThisSig.


<a id="I.8.7"></a>

## §I.8.7

Cited by: ldloc, ldloca, ldarg, ldarga, add, sub, mul, and, or, xor, shl, ceq, conv, initobj, ldflda, ldsfld, stfld, ldobj, newarr, stelem, brfalse, brtrue, beq, bge, bge.un, bgt, bgt.un, ble, ble.un, blt, blt.un, bne.un, switch, throw, endfilter, ldind, Codicil.Numeric.KindOf, Codicil.Types.Ty, Codicil.Types.ArityOk, Codicil.Types.Reading, Codicil.Types.Underlying, Codicil.Types.Reduced, Codicil.Types.Pointee, Codicil.Types.Verification, Codicil.Types.Intermediate, Codicil.Types.DirectBase, Codicil.Types.Interfaces, Codicil.Types.Reference, Codicil.Types.Compatible, Codicil.Types.Assignable, Codicil.Types.Verifier, Codicil.Types.Closest, Codicil.Types.verifier_refl, Codicil.Types.unmanaged_loaded_as, Codicil.Types.unmanaged_byref_verification, Codicil.Types.verifier_working_of_other, Codicil.Types.controlled_assignable_differs, Codicil.Types.Vectors.array_not_least, Codicil.Method.Flow.SlotKindOf.

- Augments, line 892, Covariant Return Types, “I.8.7.1 Assignment compatibility for signature types”.
  - ldloc, ldloca, ldarg, ldarga: The text under this heading adds a relation, covariant-return-compatible-with, that governs the overriding of methods. The rule cites the definitions of the verification type and the intermediate type, which the text leaves as they are.
  - add, sub, mul, and, or, xor, shl, ceq, conv, brfalse, brtrue, beq, bge, bge.un, bgt, bgt.un, ble, ble.un, blt, blt.un, bne.un, switch, throw, endfilter, Codicil.Numeric.KindOf: The text under this heading adds a relation, covariant-return-compatible-with, that governs the overriding of methods. The definitions of the underlying type, the intermediate type and a reference type, which are what is cited here, stay as they are.
  - initobj, ldflda, ldsfld, stfld, ldobj, newarr, stelem, ldind: The text under this heading adds a relation, covariant-return-compatible-with, that governs the overriding of methods. The definitions of §I.8.7 and the relations of §I.8.7.1 that are cited here stay as they are.
  - Codicil.Types.Ty, Codicil.Types.ArityOk, Codicil.Types.Reading, Codicil.Types.Underlying, Codicil.Types.Reduced, Codicil.Types.Pointee, Codicil.Types.Verification, Codicil.Types.Intermediate, Codicil.Types.DirectBase, Codicil.Types.Interfaces, Codicil.Types.Reference, Codicil.Types.Assignable, Codicil.Types.Verifier, Codicil.Types.Closest, Codicil.Types.verifier_refl, Codicil.Types.unmanaged_loaded_as, Codicil.Types.unmanaged_byref_verification, Codicil.Types.verifier_working_of_other, Codicil.Types.controlled_assignable_differs, Codicil.Types.Vectors.array_not_least: The text under this heading adds a relation, covariant-return-compatible-with, that governs the overriding of methods. It changes no rule of the relations of §I.8.7.1, and no definition under `Codicil/Types/` uses the new relation, which the library does not define.
  - Codicil.Method.Flow.SlotKindOf: The text under this heading adds a relation, covariant-return-compatible-with, that governs the overriding of methods. The definition of the intermediate type, which is what is cited here, stays as it is.
- Augments, line 955, Function Pointer Type Identity, “I.8.7 Assignment compatibility”.
  - ldloc, ldloca, ldarg, ldarga: The text under this heading changes which part of a calling convention belongs to a function pointer type. It does not change the definitions of the verification type and the intermediate type, which the rule cites.
  - add, sub, mul, and, or, xor, shl, ceq, conv, brfalse, brtrue, beq, bge, bge.un, bgt, bgt.un, ble, ble.un, blt, blt.un, bne.un, switch, throw, endfilter, Codicil.Numeric.KindOf: The text under this heading changes which part of a calling convention belongs to a function pointer type. It does not change the definitions of the underlying type, the intermediate type and a reference type, which are what is cited here.
  - initobj, ldflda, ldsfld, stfld, ldobj, newarr, stelem, ldind: The text under this heading changes which part of a calling convention belongs to a function pointer type, which the library's relations take into account (finding F-044). It does not change the definitions of §I.8.7 that are cited here, nor what is said there of void and of literal fields.
  - Codicil.Types.ArityOk, Codicil.Types.Reading, Codicil.Types.Underlying, Codicil.Types.Reduced, Codicil.Types.Pointee, Codicil.Types.Verification, Codicil.Types.Intermediate, Codicil.Types.DirectBase, Codicil.Types.Interfaces, Codicil.Types.Reference, Codicil.Types.Assignable, Codicil.Types.Verifier, Codicil.Types.Closest, Codicil.Types.verifier_refl, Codicil.Types.unmanaged_loaded_as, Codicil.Types.unmanaged_byref_verification, Codicil.Types.verifier_working_of_other, Codicil.Types.controlled_assignable_differs, Codicil.Types.Vectors.array_not_least: The text under this heading changes item iv of the list on determining a type from a signature: only whether a calling convention is managed or unmanaged is part of a function pointer type. The model of method signature types (`Codicil.Types.Ty`) and the rules of compatible-with (`Codicil.Types.Compatible`, finding F-044) cite it. This definition takes method signature types as that model gives them, and the text changes nothing else that §I.8.7 defines.
- Augments, line 1019, Ref Fields, “I.8.7”.
  - ldloc, ldloca, ldarg, ldarga: The text under this heading changes only the section from which the byref constraint is referenced. It does not change the definitions of the verification type and the intermediate type, which the rule cites.
  - add, sub, mul, and, or, xor, shl, ceq, conv, brfalse, brtrue, beq, bge, bge.un, bgt, bgt.un, ble, ble.un, blt, blt.un, bne.un, switch, throw, endfilter, Codicil.Numeric.KindOf: The text under this heading changes only the section from which the byref constraint is referenced. It does not change the definitions of the underlying type, the intermediate type and a reference type, which are what is cited here.
  - initobj, ldflda, ldsfld, stfld, ldobj, newarr, stelem, ldind: The text under this heading changes only the section from which the byref constraint is referenced. It does not change the definitions of §I.8.7 that are cited here, nor what is said there of void and of literal fields.
  - Codicil.Types.ArityOk, Codicil.Types.Reading, Codicil.Types.Underlying, Codicil.Types.Reduced, Codicil.Types.Pointee, Codicil.Types.Verification, Codicil.Types.Intermediate, Codicil.Types.DirectBase, Codicil.Types.Interfaces, Codicil.Types.Reference, Codicil.Types.Compatible, Codicil.Types.Assignable, Codicil.Types.Verifier, Codicil.Types.Closest, Codicil.Types.verifier_refl, Codicil.Types.unmanaged_loaded_as, Codicil.Types.unmanaged_byref_verification, Codicil.Types.verifier_working_of_other, Codicil.Types.controlled_assignable_differs, Codicil.Types.Vectors.array_not_least: The text under this heading changes only the section from which the byref constraint is referenced, in the list on determining a type from a signature. It changes no definition of §I.8.7.

<a id="I.8.7.1"></a>

## §I.8.7.1

Cited by: ldflda, stelem, Codicil.Types.Ty, Codicil.Types.Reading, Codicil.Types.Compatible, Codicil.Types.certificate_iff, Codicil.Types.compatible_refl, Codicil.Types.vector_not_compatible_general, Codicil.Types.region_list, Codicil.Types.Decide.decide, Codicil.Types.Decide.Universe.judge, Codicil.Types.Decide.Local.answer, Codicil.Types.Decide.Local.test, Codicil.Types.Decide.Universe.UniverseCloses, Codicil.Types.Decide.Universe.Suffices, Codicil.Types.Decide.Universe.GoalsClose, Codicil.Types.Decide.Universe.UpsFlat, Codicil.Types.Decide.Local.Adequate, Codicil.Types.Decide.Local.conclusive, Codicil.Types.Decide.verifierApart, Codicil.Types.Decide.Apart.region_all, Codicil.Types.Decide.Apart.Rows.

- Augments, line 892, Covariant Return Types, “I.8.7.1 Assignment compatibility for signature types”.
  - ldflda, stelem: The text under this heading adds a relation, covariant-return-compatible-with, that governs the overriding of methods. The definitions of §I.8.7 and the relations of §I.8.7.1 that are cited here stay as they are.
  - Codicil.Types.Ty, Codicil.Types.Reading, Codicil.Types.certificate_iff, Codicil.Types.compatible_refl, Codicil.Types.vector_not_compatible_general, Codicil.Types.region_list, Codicil.Types.Decide.decide, Codicil.Types.Decide.Universe.judge, Codicil.Types.Decide.Local.answer, Codicil.Types.Decide.Local.test, Codicil.Types.Decide.Universe.UniverseCloses, Codicil.Types.Decide.Universe.Suffices, Codicil.Types.Decide.Universe.GoalsClose, Codicil.Types.Decide.Universe.UpsFlat, Codicil.Types.Decide.Local.Adequate, Codicil.Types.Decide.Local.conclusive, Codicil.Types.Decide.verifierApart, Codicil.Types.Decide.Apart.region_all, Codicil.Types.Decide.Apart.Rows: The text under this heading adds a relation, covariant-return-compatible-with, that governs the overriding of methods. It changes no rule of the relations of §I.8.7.1, and no definition under `Codicil/Types/` uses the new relation, which the library does not define.
- Augments, line 955, Function Pointer Type Identity, “I.8.7 Assignment compatibility”.
  - ldflda, stelem: The text under this heading changes which part of a calling convention belongs to a function pointer type, which the library's relations take into account (finding F-044). It does not change the definitions of §I.8.7 that are cited here, nor what is said there of void and of literal fields.
  - Codicil.Types.Reading, Codicil.Types.certificate_iff, Codicil.Types.compatible_refl, Codicil.Types.vector_not_compatible_general, Codicil.Types.region_list, Codicil.Types.Decide.decide, Codicil.Types.Decide.Universe.judge, Codicil.Types.Decide.Local.answer, Codicil.Types.Decide.Local.test, Codicil.Types.Decide.Universe.UniverseCloses, Codicil.Types.Decide.Universe.Suffices, Codicil.Types.Decide.Universe.GoalsClose, Codicil.Types.Decide.Universe.UpsFlat, Codicil.Types.Decide.Local.Adequate, Codicil.Types.Decide.Local.conclusive, Codicil.Types.Decide.verifierApart, Codicil.Types.Decide.Apart.region_all, Codicil.Types.Decide.Apart.Rows: The text under this heading changes item iv of the list on determining a type from a signature: only whether a calling convention is managed or unmanaged is part of a function pointer type. The model of method signature types (`Codicil.Types.Ty`) and the rules of compatible-with (`Codicil.Types.Compatible`, finding F-044) cite it. This definition takes method signature types as that model gives them, and the text changes nothing else that §I.8.7 defines.
- Augments, line 1019, Ref Fields, “I.8.7”.
  - ldflda, stelem: The text under this heading changes only the section from which the byref constraint is referenced. It does not change the definitions of §I.8.7 that are cited here, nor what is said there of void and of literal fields.
  - Codicil.Types.Reading, Codicil.Types.Compatible, Codicil.Types.certificate_iff, Codicil.Types.compatible_refl, Codicil.Types.vector_not_compatible_general, Codicil.Types.region_list, Codicil.Types.Decide.decide, Codicil.Types.Decide.Universe.judge, Codicil.Types.Decide.Local.answer, Codicil.Types.Decide.Local.test, Codicil.Types.Decide.Universe.UniverseCloses, Codicil.Types.Decide.Universe.Suffices, Codicil.Types.Decide.Universe.GoalsClose, Codicil.Types.Decide.Universe.UpsFlat, Codicil.Types.Decide.Local.Adequate, Codicil.Types.Decide.Local.conclusive, Codicil.Types.Decide.verifierApart, Codicil.Types.Decide.Apart.region_all, Codicil.Types.Decide.Apart.Rows: The text under this heading changes only the section from which the byref constraint is referenced, in the list on determining a type from a signature. It changes no definition of §I.8.7.

<a id="I.8.7.2"></a>

## §I.8.7.2

Cited by: callvirt, Codicil.Types.Reading, Codicil.Types.Location, Codicil.Types.certificate_iff, Codicil.Types.location_refl, Codicil.Types.location_not_refl_controlledAsOrdinary, Codicil.Types.unmanaged_byref_pointer, Codicil.Types.Decide.decide, Codicil.Types.Decide.Universe.judge, Codicil.Types.Decide.Local.answer, Codicil.Types.Decide.Local.test, Codicil.Types.Decide.Universe.UpsFlat, Codicil.Types.Decide.Local.conclusive, Codicil.Types.Decide.verifierApart, Codicil.Types.Decide.Apart.region_all, Codicil.Types.Decide.Apart.Rows.

- Augments, line 955, Function Pointer Type Identity, “I.8.7 Assignment compatibility”.
  - callvirt: The text under this heading changes which part of a calling convention belongs to a function pointer type, which the library's relations take into account (finding F-044). It does not change the relations of §I.8.7.2 and §I.8.7.3, which are what is cited here.
  - Codicil.Types.Reading, Codicil.Types.Location, Codicil.Types.certificate_iff, Codicil.Types.location_refl, Codicil.Types.location_not_refl_controlledAsOrdinary, Codicil.Types.unmanaged_byref_pointer, Codicil.Types.Decide.decide, Codicil.Types.Decide.Universe.judge, Codicil.Types.Decide.Local.answer, Codicil.Types.Decide.Local.test, Codicil.Types.Decide.Universe.UpsFlat, Codicil.Types.Decide.Local.conclusive, Codicil.Types.Decide.verifierApart, Codicil.Types.Decide.Apart.region_all, Codicil.Types.Decide.Apart.Rows: The text under this heading changes item iv of the list on determining a type from a signature: only whether a calling convention is managed or unmanaged is part of a function pointer type. The model of method signature types (`Codicil.Types.Ty`) and the rules of compatible-with (`Codicil.Types.Compatible`, finding F-044) cite it. This definition takes method signature types as that model gives them, and the text changes nothing else that §I.8.7 defines.
- Augments, line 1019, Ref Fields, “I.8.7”.
  - callvirt: The text under this heading changes only the section from which the byref constraint is referenced. It does not change the relations of §I.8.7.2 and §I.8.7.3, which are what is cited here.
  - Codicil.Types.Reading, Codicil.Types.Location, Codicil.Types.certificate_iff, Codicil.Types.location_refl, Codicil.Types.location_not_refl_controlledAsOrdinary, Codicil.Types.unmanaged_byref_pointer, Codicil.Types.Decide.decide, Codicil.Types.Decide.Universe.judge, Codicil.Types.Decide.Local.answer, Codicil.Types.Decide.Local.test, Codicil.Types.Decide.Universe.UpsFlat, Codicil.Types.Decide.Local.conclusive, Codicil.Types.Decide.verifierApart, Codicil.Types.Decide.Apart.region_all, Codicil.Types.Decide.Apart.Rows: The text under this heading changes only the section from which the byref constraint is referenced, in the list on determining a type from a signature. It changes no definition of §I.8.7.

<a id="I.8.7.3"></a>

## §I.8.7.3

Cited by: initobj, ldobj, stind, ldind, calls, Codicil.Types.Assignable, Codicil.Types.certificate_iff, Codicil.Types.assignable_refl, Codicil.Types.int32_native_both, Codicil.Types.unmanaged_native_both, Codicil.Types.controlled_assignable_differs, Codicil.Types.region_list, Codicil.Types.Decide.decide, Codicil.Types.Decide.Universe.judge, Codicil.Types.Decide.Local.answer, Codicil.Types.Decide.Local.test, Codicil.Types.Decide.Universe.UniverseCloses, Codicil.Types.Decide.Universe.Suffices, Codicil.Types.Decide.Universe.GoalsClose, Codicil.Types.Decide.Universe.UpsFlat, Codicil.Types.Decide.Local.Adequate, Codicil.Types.Decide.Local.conclusive, Codicil.Types.Decide.verifierApart, Codicil.Types.Decide.Apart.region_all, Codicil.Types.Decide.Apart.Rows, Codicil.Method.merge_int32_native.

- Augments, line 955, Function Pointer Type Identity, “I.8.7 Assignment compatibility”.
  - initobj, ldobj, stind, ldind: The text under this heading changes which part of a calling convention belongs to a function pointer type, which the library's relations take into account (finding F-044). It does not change the definitions of §I.8.7 that are cited here, nor what is said there of void and of literal fields.
  - calls: The text under this heading changes which part of a calling convention belongs to a function pointer type, which the library's relations take into account (finding F-044). It does not change the relations of §I.8.7.2 and §I.8.7.3, which are what is cited here.
  - Codicil.Types.Assignable, Codicil.Types.certificate_iff, Codicil.Types.assignable_refl, Codicil.Types.int32_native_both, Codicil.Types.unmanaged_native_both, Codicil.Types.controlled_assignable_differs, Codicil.Types.region_list, Codicil.Types.Decide.decide, Codicil.Types.Decide.Universe.judge, Codicil.Types.Decide.Local.answer, Codicil.Types.Decide.Local.test, Codicil.Types.Decide.Universe.UniverseCloses, Codicil.Types.Decide.Universe.Suffices, Codicil.Types.Decide.Universe.GoalsClose, Codicil.Types.Decide.Universe.UpsFlat, Codicil.Types.Decide.Local.Adequate, Codicil.Types.Decide.Local.conclusive, Codicil.Types.Decide.verifierApart, Codicil.Types.Decide.Apart.region_all, Codicil.Types.Decide.Apart.Rows, Codicil.Method.merge_int32_native: The text under this heading changes item iv of the list on determining a type from a signature: only whether a calling convention is managed or unmanaged is part of a function pointer type. The model of method signature types (`Codicil.Types.Ty`) and the rules of compatible-with (`Codicil.Types.Compatible`, finding F-044) cite it. This definition takes method signature types as that model gives them, and the text changes nothing else that §I.8.7 defines.
- Augments, line 1019, Ref Fields, “I.8.7”.
  - initobj, ldobj, stind, ldind: The text under this heading changes only the section from which the byref constraint is referenced. It does not change the definitions of §I.8.7 that are cited here, nor what is said there of void and of literal fields.
  - calls: The text under this heading changes only the section from which the byref constraint is referenced. It does not change the relations of §I.8.7.2 and §I.8.7.3, which are what is cited here.
  - Codicil.Types.Assignable, Codicil.Types.certificate_iff, Codicil.Types.assignable_refl, Codicil.Types.int32_native_both, Codicil.Types.unmanaged_native_both, Codicil.Types.controlled_assignable_differs, Codicil.Types.region_list, Codicil.Types.Decide.decide, Codicil.Types.Decide.Universe.judge, Codicil.Types.Decide.Local.answer, Codicil.Types.Decide.Local.test, Codicil.Types.Decide.Universe.UniverseCloses, Codicil.Types.Decide.Universe.Suffices, Codicil.Types.Decide.Universe.GoalsClose, Codicil.Types.Decide.Universe.UpsFlat, Codicil.Types.Decide.Local.Adequate, Codicil.Types.Decide.Local.conclusive, Codicil.Types.Decide.verifierApart, Codicil.Types.Decide.Apart.region_all, Codicil.Types.Decide.Apart.Rows, Codicil.Method.merge_int32_native: The text under this heading changes only the section from which the byref constraint is referenced, in the list on determining a type from a signature. It changes no definition of §I.8.7.

<a id="I.8.8"></a>

## §I.8.8

Cited by: ldflda, ldsfld, stfld.


<a id="I.8.9"></a>

## §I.8.9

Cited by: method-flow, Codicil.Numeric.KindOf, Codicil.Types.ValueType, Codicil.Types.ObjectType, Codicil.Method.Flow.CatchTypesSuit.

- Augments, line 434, Default Interface Methods, “Proposed specification change”.
  - method-flow: In §III.2.1 the text under this heading extends the paragraph on the boxing that the constrained. prefix does, and for §I.8.9.5 it changes when a type initializer runs. What is cited here is the opening paragraph of §III.2, on branches to what follows a prefix, and the note of §I.8.9 on which types are object types, both of which the text leaves as they are.
  - Codicil.Numeric.KindOf, Codicil.Method.Flow.CatchTypesSuit: For §I.8.9.5 the text changes when a type initializer runs. It does not bear on which types are object types.
  - Codicil.Types.ValueType, Codicil.Types.ObjectType: For §I.8.9.5 the text changes when a type initializer runs. It does not bear on which types are value types or object types.
- Augments, line 1022, Ref Fields, “I.8.9.2”.
  - method-flow, Codicil.Numeric.KindOf, Codicil.Method.Flow.CatchTypesSuit: The text under this heading adds that an unmanaged pointer type cannot point to a managed pointer. It does not bear on which types are object types.
  - Codicil.Types.ValueType, Codicil.Types.ObjectType: The text under this heading adds that an unmanaged pointer type cannot point to a managed pointer. It does not bear on which types are value types or object types.

<a id="I.8.9.1"></a>

## §I.8.9.1

Cited by: Codicil.Types.Ty, Codicil.Types.Compatible.


<a id="I.8.9.2"></a>

## §I.8.9.2

Cited by: Codicil.Types.Ty.

- Augments, line 1022, Ref Fields, “I.8.9.2”.

<a id="I.8.9.7"></a>

## §I.8.9.7

Cited by: Codicil.Types.DirectBase, Codicil.Calls.ThisSig.


<a id="I.8.9.9"></a>

## §I.8.9.9

Cited by: Codicil.Types.ObjectType, Codicil.Types.Closest, Codicil.Method.merge_upper, Codicil.Method.managed_base_breaks_upper, Codicil.Method.classes_orders_agree.


<a id="I.8.9.10"></a>

## §I.8.9.10

Cited by: Codicil.Types.DirectBase, Codicil.Types.Verifier.


<a id="I.8.9.11"></a>

## §I.8.9.11

Cited by: Codicil.Types.Closest, Codicil.Types.Siblings.typeCounterexample, Codicil.Method.classes_orders_agree.


<a id="I.8.10.1"></a>

## §I.8.10.1

Cited by: ldflda, stfld, Codicil.Objects.Holder.


<a id="I.12.1"></a>

## §I.12.1

Cited by: add, sub, mul, and, or, xor, shl, ceq, conv, brfalse, brtrue, beq, bge, bge.un, bgt, bgt.un, ble, ble.un, blt, blt.un, bne.un, switch, throw, endfilter, Codicil.Numeric.KindOf.


<a id="I.12.1.1.1"></a>

## §I.12.1.1.1

Cited by: add, sub, mul, and, or, xor, shl, ceq, conv, initobj, ldflda, stfld, ldobj, stind, newarr, stelem, brfalse, brtrue, beq, bge, bge.un, bgt, bgt.un, ble, ble.un, blt, blt.un, bne.un, switch, throw, endfilter, ldind, calls, Codicil.Numeric.KindOf, Codicil.Types.Reading, Codicil.Types.Pointee, Codicil.Types.Verification, Codicil.Types.Intermediate, Codicil.Types.unmanaged_native_both, Codicil.Types.unmanaged_loaded_as, Codicil.Types.unmanaged_byref_verification.


<a id="I.12.1.1.2"></a>

## §I.12.1.1.2

Cited by: ceq, conv, brfalse, brtrue, beq, bge, bge.un, bgt, bgt.un, ble, ble.un, blt, blt.un, bne.un, throw, Codicil.Numeric.KindOf.


<a id="I.12.1.4"></a>

## §I.12.1.4

Cited by: Codicil.Numeric.ComparisonTable.


<a id="I.12.1.6.1"></a>

## §I.12.1.6.1

Cited by: ldloca, ldarga.


<a id="I.12.1.6.2.4"></a>

## §I.12.1.6.2.4

Cited by: calls, Codicil.Calls.ThisSig.


<a id="I.12.3.2"></a>

## §I.12.3.2

Cited by: ldloc, stloc.

- Augments, line 1163, Transient pointers, “Transient pointers”.
  - ldloc, stloc: The text deletes what §I.12.3.2.1 says of transient pointers. The rule cites §I.12.3.2 for its item on the local variable array, which the text leaves as it is.

<a id="I.12.3.2.1"></a>

## §I.12.3.2.1

Cited by: add, sub, mul, and, or, xor, shl, ceq, conv, brfalse, brtrue, beq, bge, bge.un, bgt, bgt.un, ble, ble.un, blt, blt.un, bne.un, switch, throw, endfilter, method-flow, Codicil.Numeric.KindOf, Codicil.Types.Verification, Codicil.Method.Flow.SlotKindOf.

- Augments, line 1163, Transient pointers, “Transient pointers”.

<a id="I.12.3.2.2"></a>

## §I.12.3.2.2

Cited by: ldloc, ldloca, stloc, ldarg, ldarga, starg.


<a id="I.12.3.2.3"></a>

## §I.12.3.2.3

Cited by: ldarg, ldarga, starg.


<a id="I.12.4"></a>

## §I.12.4

Cited by: ret, method-flow, Codicil.Exceptions.NoFallThroughIntoFilterOrHandler, Codicil.Exceptions.BranchTarget2, Codicil.Exceptions.LeaveTarget1, Codicil.Method.Flow.EndsPath, Codicil.Method.Flow.EmptyAfterTransfer, Codicil.Method.Flow.SlotKindOf.


<a id="I.12.4.1"></a>

## §I.12.4.1

Cited by: method-flow, method-marks.


<a id="I.12.4.1.2"></a>

## §I.12.4.1.2

Cited by: callvirt, Codicil.Method.Flow.FallClassOf.


<a id="I.12.4.1.4"></a>

## §I.12.4.1.4

Cited by: calls, Codicil.Calls.ThisSig, Codicil.Calls.Pops.


<a id="I.12.4.1.5.2"></a>

## §I.12.4.1.5.2

Cited by: stloc, starg, initobj, ldflda, stfld, ldobj.


<a id="I.12.4.1.5.3"></a>

## §I.12.4.1.5.3

Cited by: stloc, starg, calls.


<a id="I.12.4.2"></a>

## §I.12.4.2

Cited by: method-flow, Codicil.Exceptions.HandlerKind, Codicil.Exceptions.Table, Codicil.Method.Flow.CatchTypesSuit, Codicil.Method.Flow.CaughtAs.


<a id="I.12.4.2.1"></a>

## §I.12.4.2.1

Cited by: method-flow.


<a id="I.12.4.2.5"></a>

## §I.12.4.2.5

Cited by: method-flow, method-marks, Codicil.Exceptions.HandlerKind, Codicil.Exceptions.Table, Codicil.Exceptions.InnerTryBlocksFirst, Codicil.Exceptions.WellFormed, Codicil.Method.Flow.CaughtAs, Codicil.Method.Flow.ExceptionArrival, Codicil.Method.Marks.IntoHandler.


<a id="I.12.4.2.6"></a>

## §I.12.4.2.6

Cited by: method-flow, Codicil.Method.Flow.FinallyArrival.


<a id="I.12.4.2.7"></a>

## §I.12.4.2.7

Cited by: method-flow, Codicil.Exceptions.HandlerKind, Codicil.Exceptions.Entry, Codicil.Exceptions.Table, Codicil.Exceptions.Region, Codicil.Exceptions.Within, Codicil.Exceptions.Overlap, Codicil.Exceptions.Entry.tryRegion, Codicil.Exceptions.BlockKind, Codicil.Exceptions.Block.associatedProtected, Codicil.Exceptions.IsFirstInstruction, Codicil.Exceptions.BeginsOnInstruction, Codicil.Exceptions.EndsOnBoundary, Codicil.Exceptions.NonEmpty, Codicil.Exceptions.FilterPrecedesHandler, Codicil.Exceptions.FilterEndsWithEndfilter, Codicil.Exceptions.RegionsOfEntryDisjoint, Codicil.Exceptions.NestsWithin, Codicil.Exceptions.InnerTryBlocksFirst, Codicil.Exceptions.WellFormed, Codicil.Method.Flow.Completes, Codicil.Method.Flow.FilteredArrival.


<a id="I.12.4.2.8.1"></a>

## §I.12.4.2.8.1

Cited by: br, ret, throw, rethrow, endfilter, endfinally, leave, method-flow, Codicil.Exceptions.FallThroughClass, Codicil.Exceptions.NoFilterOrHandlerAtMethodStart, Codicil.Exceptions.NoFallThroughIntoFilterOrHandler, Codicil.Exceptions.FallThroughEntryStackEmpty, Codicil.Exceptions.NoFallThroughExit, Codicil.Exceptions.FallThroughAllowed, Codicil.Branches.exits, Codicil.Method.Flow.FallClassOf, Codicil.Method.Flow.FallsIntoTryEmpty.


<a id="I.12.4.2.8.2"></a>

## §I.12.4.2.8.2

Cited by: br, brfalse, brtrue, beq, bge, bge.un, bgt, bgt.un, ble, ble.un, blt, blt.un, bne.un, switch, Codicil.Exceptions.Within, Codicil.Exceptions.Encloses, Codicil.Exceptions.BranchSource, Codicil.Exceptions.BranchTarget1, Codicil.Exceptions.BranchTarget2, Codicil.Exceptions.BranchAllowed, Codicil.Exceptions.LeaveTarget1, Codicil.Exceptions.LeaveTarget2, Codicil.Exceptions.LeaveAllowed, Codicil.Exceptions.LeaveNotInFilterFinallyOrFault.


<a id="I.12.4.2.8.2.1"></a>

## §I.12.4.2.8.2.1

Cited by: throw, Codicil.Exceptions.ThrowSource.


<a id="I.12.4.2.8.2.2"></a>

## §I.12.4.2.8.2.2

Cited by: rethrow, Codicil.Exceptions.RethrowSource, Codicil.Exceptions.RethrowAllowed.


<a id="I.12.4.2.8.2.3"></a>

## §I.12.4.2.8.2.3

Cited by: ret, calls, method-flow, Codicil.Exceptions.Encloses, Codicil.Exceptions.RetSource, Codicil.Exceptions.TailCallSource.


<a id="I.12.4.2.8.2.4"></a>

## §I.12.4.2.8.2.4

Cited by: Codicil.Exceptions.JmpSource.


<a id="I.12.4.2.8.2.5"></a>

## §I.12.4.2.8.2.5

Cited by: endfilter, method-flow, Codicil.Exceptions.InnermostEnclosing, Codicil.Exceptions.EndfilterSource.


<a id="I.12.4.2.8.2.6"></a>

## §I.12.4.2.8.2.6

Cited by: endfinally, method-flow, Codicil.Exceptions.InnermostEnclosing, Codicil.Exceptions.EndfinallySource, Codicil.Exceptions.HandlerEndsNormally, Codicil.Method.Flow.Completes.


<a id="I.12.4.2.8.2.7"></a>

## §I.12.4.2.8.2.7

Cited by: br, brfalse, brtrue, beq, bge, bge.un, bgt, bgt.un, ble, ble.un, blt, blt.un, bne.un, switch, method-flow, Codicil.Exceptions.IsFirstInstruction, Codicil.Exceptions.FallThroughAllowed, Codicil.Exceptions.BranchSource, Codicil.Exceptions.BranchTarget1, Codicil.Exceptions.BranchTarget2, Codicil.Exceptions.BranchAllowed.


<a id="I.12.4.2.8.2.8"></a>

## §I.12.4.2.8.2.8

Cited by: leave, Codicil.Exceptions.Encloses, Codicil.Exceptions.Block.associatedProtected, Codicil.Exceptions.EnclosingProtected, Codicil.Exceptions.DisjointProtected, Codicil.Exceptions.LeaveSource1, Codicil.Exceptions.LeaveOutward, Codicil.Exceptions.LeaveSource3, Codicil.Exceptions.LeaveTarget1, Codicil.Exceptions.LeaveTarget2, Codicil.Exceptions.LeaveAllowed.


<a id="I.12.4.2.8.2.9"></a>

## §I.12.4.2.8.2.9

Cited by: br, brfalse, brtrue, beq, bge, bge.un, bgt, bgt.un, ble, ble.un, blt, blt.un, bne.un, switch, leave, Codicil.Exceptions.Within, Codicil.Exceptions.DisjointProtected, Codicil.Exceptions.BranchTarget1, Codicil.Exceptions.LeaveOutward, Codicil.Exceptions.LeaveSource3, Codicil.Exceptions.LeaveTarget2.


<a id="II.3"></a>

## §II.3

Cited by: call.


<a id="II.9.5"></a>

## §II.9.5

Cited by: Codicil.Types.Ty, Codicil.Types.Compatible.


<a id="II.10.1.4"></a>

## §II.10.1.4

Cited by: newobj.

- Augments, line 1183, Extended Layout, “Extended Layout”.
  - newobj: The text under this heading adds a way to lay out a type. What is cited here of §II.10.1 is the sentence on the attribute abstract, which the text leaves as it is.

<a id="II.10.1.7"></a>

## §II.10.1.7

Cited by: box, newarr, ret.

- Augments, line 1066, ByRefLike types in generics, “II.10.1.7”.
- Augments, line 1183, Extended Layout, “Extended Layout”.
  - box, newarr: The text under this heading adds a way to lay out a type. What is cited here of §II.10.1 is its section on generic parameters, §II.10.1.7, which the text leaves as it is.
  - ret: The text under this heading adds a kind of layout for types, and changes §II.10.1 for the attribute that names it. It does not bear on the constraints of a generic parameter (§II.10.1.7), which are what is cited here.

<a id="II.10.5.1"></a>

## §II.10.5.1

Cited by: newobj, call.


<a id="II.11"></a>

## §II.11

Cited by: newobj.


<a id="II.13.3"></a>

## §II.13.3

Cited by: call, calls, Codicil.Calls.ThisSig, Codicil.Call.Bound.


<a id="II.14.2"></a>

## §II.14.2

Cited by: calls.


<a id="II.14.3"></a>

## §II.14.3

Cited by: initobj, Codicil.Types.Ty, Codicil.Types.Underlying, Codicil.Types.Interfaces.


<a id="II.14.4"></a>

## §II.14.4

Cited by: add, sub.

- Augments, line 1025, Ref Fields, “II.14.4.2”.
  - add, sub: The text under this heading changes what §II.14.4.2 says a managed pointer may point to, and permits a null managed pointer. The rule cites the list of arithmetic operations of §II.14.4, which the text leaves as it is.

<a id="II.14.6"></a>

## §II.14.6

Cited by: newobj, Codicil.Newobj.DelegateType.


<a id="II.14.6.1"></a>

## §II.14.6.1

Cited by: newobj, Codicil.Newobj.Each, Codicil.Newobj.DelegateType.


<a id="II.14.6.3.1"></a>

## §II.14.6.3.1

Cited by: call.


<a id="II.14.6.3.2"></a>

## §II.14.6.3.2

Cited by: calls.


<a id="II.15.1.3"></a>

## §II.15.1.3

Cited by: calls.


<a id="II.15.2"></a>

## §II.15.2

Cited by: call, calls, Codicil.Calls.ThisSig.

- Augments, line 771, Static Interface Methods, “II.15.2 Static, Instance and Virtual Methods (page 177)”.
  - calls, Codicil.Calls.ThisSig: The text under this heading replaces the first paragraph of §II.15.2, on static methods. What is cited here is the paragraph on instance methods and the type of this, which the text leaves as it is.

<a id="II.15.4.1.3"></a>

## §II.15.4.1.3

Cited by: ldloc.


<a id="II.15.4.5"></a>

## §II.15.4.5

Cited by: calls.


<a id="II.16.1.2"></a>

## §II.16.1.2

Cited by: initobj, ldflda, ldsfld, stfld, stind.


<a id="II.19"></a>

## §II.19

Cited by: method-flow, Codicil.Exceptions.Table, Codicil.Exceptions.InnermostEnclosing, Codicil.Exceptions.Block.associatedProtected, Codicil.Exceptions.HandlerStartsDistinct, Codicil.Exceptions.WellFormed, Codicil.Method.Flow.ExceptionArrival.


<a id="II.19.1"></a>

## §II.19.1

Cited by: Codicil.Exceptions.Region.


<a id="II.19.2"></a>

## §II.19.2

Cited by: Codicil.Exceptions.Region.


<a id="II.19.3"></a>

## §II.19.3

Cited by: method-flow, Codicil.Exceptions.HandlerKind, Codicil.Method.Flow.CatchTokensNamed, Codicil.Method.Flow.CaughtAs.


<a id="II.19.4"></a>

## §II.19.4

Cited by: method-flow, method-marks, Codicil.Exceptions.HandlerKind, Codicil.Exceptions.Entry.tryRegion, Codicil.Exceptions.FilterPrecedesHandler.


<a id="II.19.5"></a>

## §II.19.5

Cited by: method-flow, Codicil.Exceptions.HandlerEndsNormally, Codicil.Method.Flow.Completes.


<a id="II.19.6"></a>

## §II.19.6

Cited by: method-flow, Codicil.Exceptions.HandlerEndsNormally, Codicil.Method.Flow.Completes.


<a id="II.22.23"></a>

## §II.22.23

Cited by: Codicil.Method.DeclaredClass.needed.

- Augments, line 358, Metadata logical format, “Metadata logical format”.
  - Codicil.Method.DeclaredClass.needed: The text under this heading deletes the requirement that the InterfaceImpl table be sorted by its Interface column. It does not bear on what a row of the table may name.

<a id="II.23.2.6"></a>

## §II.23.2.6

Cited by: ldloc.

- Augments, line 192, Signatures, “3. Custom modifiers can go in more places than specified › Proposed specification change”.
  - ldloc: The text under this heading replaces the diagram of a locals signature, so that a custom modifier may stand in more places. The rule cites the sentence that the signature captures the type of all the local variables, which the text leaves as it is, and takes those types without custom modifiers.

<a id="II.23.2.14"></a>

## §II.23.2.14

Cited by: box, initobj, isinst, ldobj, newarr.

- Augments, line 78, Signatures, “1. `(CLASS | VALUETYPE)` cannot be followed by TypeSpec in practice › Proposed specification change”.
  - box, initobj, isinst, ldobj, newarr: The text under this heading changes how the definition of a generic type is encoded in the grammars of Type and TypeSpec, and says that at least one type argument follows. What is cited here is which types the grammar of §II.23.2.14 has a production for, which the text leaves as it is.
- Augments, line 192, Signatures, “3. Custom modifiers can go in more places than specified › Proposed specification change”.
  - box, initobj, isinst, ldobj, newarr: The text under this heading changes where custom modifiers stand in the signature grammars. What is cited here is which types the grammar of §II.23.2.14 has a production for, which the text leaves as it is.
- Augments, line 291, Signatures, “5. TypeSpecs can encode more than specified”.

<a id="II.24.2.4"></a>

## §II.24.2.4

Cited by: ldstr.


<a id="II.25.4.3"></a>

## §II.25.4.3

Cited by: ldloc, method-flow.


<a id="II.25.4.4"></a>

## §II.25.4.4

Cited by: ldloc, method-flow.


<a id="II.25.4.6"></a>

## §II.25.4.6

Cited by: method-flow, Codicil.Method.Flow.CatchTokensNamed.


<a id="III.1.1"></a>

## §III.1.1

Cited by: add, sub, mul, and, or, xor, shl, ceq, conv, initobj, isinst, ldflda, stfld, ldobj, stind, newarr, stelem, brfalse, brtrue, beq, bge, bge.un, bgt, bgt.un, ble, ble.un, blt, blt.un, bne.un, switch, throw, endfilter, ldind, calls, method-flow, Codicil.Numeric.KindOf, Codicil.Types.Verification, Codicil.Method.Flow.SlotKindOf.

- Augments, line 1039, Ref Fields, “III.1.1.5.2”.
  - add, sub, mul, and, or, xor, shl, ceq, Codicil.Numeric.KindOf: The text under this heading changes what a managed pointer may point to, and permits a null managed pointer. A null managed pointer is still a managed pointer. The text leaves the list of basic CLI types (§III.1.1) and what §III.1.1.5 says of arithmetic on pointers as they are.
  - isinst, ldflda, newarr, stelem: The text under this heading changes what a managed pointer may point to, and permits a null managed pointer. It leaves the list of basic CLI types (§III.1.1) as it is, and the item of §III.1.1.5.2 that a managed pointer cannot point to another managed pointer.
  - brfalse, brtrue, beq, bge, bge.un, bgt, bgt.un, ble, ble.un, blt, blt.un, bne.un, switch, throw, endfilter, method-flow, Codicil.Method.Flow.SlotKindOf: The text under this heading changes what a managed pointer may point to, and permits a null managed pointer. A null managed pointer is still a managed pointer. The text leaves the list of basic CLI types (§III.1.1) as it is.
  - calls: The text under this heading changes what a managed pointer may point to, and permits a null managed pointer. It leaves the list of basic CLI types (§III.1.1) as it is.
  - Codicil.Types.Verification: The text under this heading changes what a managed pointer may point to, and permits a null managed pointer. It does not bear on the verification type or the intermediate type of any type, or on the arithmetic on pointers that §III.1.1.5 lists.

<a id="III.1.1.1"></a>

## §III.1.1.1

Cited by: add, sub, mul, and, or, xor, shl, ceq, conv, brfalse, brtrue, beq, bge, bge.un, bgt, bgt.un, ble, ble.un, blt, blt.un, bne.un, switch, throw, endfilter, Codicil.Numeric.KindOf.


<a id="III.1.1.4"></a>

## §III.1.1.4

Cited by: add, sub, ceq, conv, beq, bge, bge.un, bgt, bgt.un, ble, ble.un, blt, blt.un, bne.un.


<a id="III.1.1.5"></a>

## §III.1.1.5

Cited by: add, sub, Codicil.Types.unmanaged_loaded_as.

- Augments, line 1039, Ref Fields, “III.1.1.5.2”.
  - add, sub: The text under this heading changes what a managed pointer may point to, and permits a null managed pointer. A null managed pointer is still a managed pointer. The text leaves the list of basic CLI types (§III.1.1) and what §III.1.1.5 says of arithmetic on pointers as they are.
  - Codicil.Types.unmanaged_loaded_as: The text under this heading changes what a managed pointer may point to, and permits a null managed pointer. It does not bear on the verification type or the intermediate type of any type, or on the arithmetic on pointers that §III.1.1.5 lists.

<a id="III.1.1.5.1"></a>

## §III.1.1.5.1

Cited by: add, sub, mul, and, or, xor, shl, ceq, conv, initobj, ldobj, stind, brfalse, brtrue, beq, bge, bge.un, bgt, bgt.un, ble, ble.un, blt, blt.un, bne.un, switch, throw, endfilter, ldind, calls, Codicil.Numeric.KindOf, Codicil.Numeric.ExplicitAddress, Codicil.Types.Verification.


<a id="III.1.1.5.2"></a>

## §III.1.1.5.2

Cited by: ldloca, stloc, ldarga, starg, conv, ldflda.

- Augments, line 1039, Ref Fields, “III.1.1.5.2”.
  - ldloca, stloc, ldarga, starg: The text under this heading changes what a managed pointer may point to by adding addresses past the end of a field, and permits a null managed pointer. It leaves the item the rule cites as it is.
  - ldflda: The text under this heading changes what a managed pointer may point to, and permits a null managed pointer. It leaves the list of basic CLI types (§III.1.1) as it is, and the item of §III.1.1.5.2 that a managed pointer cannot point to another managed pointer.

<a id="III.1.3"></a>

## §III.1.3

Cited by: stloc, starg, dup, pop, add, sub, mul, and, or, xor, shl, ceq, conv, box, initobj, isinst, ldflda, stfld, ldobj, stind, newarr, newobj, stelem, brfalse, brtrue, beq, bge, bge.un, bgt, bgt.un, ble, ble.un, blt, blt.un, bne.un, switch, throw, endfilter, ldind, calls.


<a id="III.1.5"></a>

## §III.1.5

Cited by: add, sub, mul, and, or, xor, shl, ceq, conv, brfalse, brtrue, beq, bge, bge.un, bgt, bgt.un, ble, ble.un, blt, blt.un, bne.un, switch, throw, endfilter, method-flow, Codicil.Numeric.BinaryTable, Codicil.Numeric.ComparisonTable, Codicil.Numeric.IntegerTable, Codicil.Numeric.ShiftTable, Codicil.Numeric.ConversionTable, Codicil.Numeric.KindOf, Codicil.Numeric.White, Codicil.Conv.Destination, Codicil.Method.Flow.SlotKindOf.


<a id="III.1.6"></a>

## §III.1.6

Cited by: starg, stfld, newobj, calls, Codicil.Objects.SignatureRow, Codicil.Newobj.DelegateType.

- Augments, line 1224, Implict argument coercion rules, “Implict argument coercion rules”.
  - starg: The text under this heading says that implicit argument coercion as defined in §III.1.6 does not match existing practice. It gives one example and no replacement wording, so there is nothing to apply. Findings F-109 and F-112 cite it.
  - stfld, newobj, Codicil.Newobj.DelegateType: The text under this heading says that implicit argument coercion as defined in §III.1.6 does not match existing practice. It gives one example, on how an int32 is widened to a native unsigned int, and no replacement wording, so there is nothing to apply. The table of §III.1.6 is transcribed as printed, with the example beside it.
  - calls: The text under this heading says that implicit argument coercion as defined in §III.1.6 does not match existing practice. It gives one example and no replacement wording, so there is nothing to apply. The doubt it casts on §III.1.6 is recorded in finding F-001.

<a id="III.1.7.1"></a>

## §III.1.7.1

Cited by: br, brfalse, brtrue, beq, bge, bge.un, bgt, bgt.un, ble, ble.un, blt, blt.un, bne.un, switch, leave, prefixes, method-flow, Codicil.Exceptions.Code, Codicil.Exceptions.NoFilterOrHandlerAtMethodStart, Codicil.Branches.ValidTarget, Codicil.Method.Flow.CodeComplete.


<a id="III.1.7.2"></a>

## §III.1.7.2

Cited by: br, brfalse, brtrue, beq, bge, bge.un, bgt, bgt.un, ble, ble.un, blt, blt.un, bne.un, switch, leave, method-flow, Codicil.Exceptions.Code, Codicil.Exceptions.BeginsOnInstruction, Codicil.Branches.ValidTarget, Codicil.Branches.Fits.


<a id="III.1.7.3"></a>

## §III.1.7.3

Cited by: method-flow, Codicil.Exceptions.BeginsOnInstruction, Codicil.Exceptions.EndsOnBoundary, Codicil.Exceptions.NonEmpty, Codicil.Exceptions.WellFormed.


<a id="III.1.7.4"></a>

## §III.1.7.4

Cited by: method-flow.


<a id="III.1.7.5"></a>

## §III.1.7.5

Cited by: method-flow, Codicil.Method.Flow.EmptyAfterTransfer.

- Augments, line 1159, Backward branch constraints, “Backward branch constraints”.

<a id="III.1.7.6"></a>

## §III.1.7.6

Cited by: br, brfalse, brtrue, beq, bge, bge.un, bgt, bgt.un, ble, ble.un, blt, blt.un, bne.un, switch, leave, method-flow.


<a id="III.1.8"></a>

## §III.1.8

Cited by: stloc, starg, dup, pop, add, sub, mul, and, or, xor, shl, ceq, conv, box, initobj, isinst, ldflda, stfld, ldobj, stind, newarr, newobj, stelem, brfalse, brtrue, beq, bge, bge.un, bgt, bgt.un, ble, ble.un, blt, blt.un, bne.un, switch, ret, throw, endfilter, ldind, calls.


<a id="III.1.8.1"></a>

## §III.1.8.1

Cited by: ldloc.


<a id="III.1.8.1.1"></a>

## §III.1.8.1.1

Cited by: ldloc, ldloca, stloc, ldarg, ldarga, starg, ldc.i4, ldc.i8, ldnull, ldstr, dup, pop, nop, add, sub, mul, and, or, xor, shl, ceq, conv, box, initobj, isinst, ldflda, ldsfld, stfld, ldobj, stind, newarr, newobj, stelem, ldtoken, br, brfalse, brtrue, beq, bge, bge.un, bgt, bgt.un, ble, ble.un, blt, blt.un, bne.un, switch, ret, throw, rethrow, endfilter, callvirt, ldind, calls, method-flow, method-marks, Codicil.Numeric.KindOf, Codicil.Types.Ty, Codicil.Types.ValueType, Codicil.Types.BoxedConstraintRule, Codicil.Types.ObjectType, Codicil.Types.StackMerge, Codicil.Types.boxed_param_not_assignable, Codicil.Exceptions.FallThroughClass, Codicil.Branches.exits, Codicil.Callvirt.Compared, Codicil.Method.Flow.ExceptionArrival, Codicil.Method.Flow.ArrivesFrom, Codicil.Method.Marks.AtEntry, Codicil.Method.Marks.AfterInstruction.


<a id="III.1.8.1.2"></a>

## §III.1.8.1.2

Cited by: Codicil.Types.Merge.


<a id="III.1.8.1.2.1"></a>

## §III.1.8.1.2.1

Cited by: ldnull, add, sub, mul, and, or, xor, shl, ceq, conv, isinst, ldflda, stfld, stelem, brfalse, brtrue, beq, bge, bge.un, bgt, bgt.un, ble, ble.un, blt, blt.un, bne.un, switch, ret, throw, endfilter, calls, Codicil.Numeric.KindOf, Codicil.Objects.Holder, Codicil.Types.Ty, Codicil.Types.Verification, Codicil.Types.Intermediate.


<a id="III.1.8.1.2.2"></a>

## §III.1.8.1.2.2

Cited by: stloc, starg, dup, pop, add, sub, mul, and, or, xor, shl, ceq, conv, box, initobj, ldflda, stfld, ldobj, stind, newobj, brfalse, brtrue, beq, bge, bge.un, bgt, bgt.un, ble, ble.un, blt, blt.un, bne.un, ret, callvirt, ldind, calls, Codicil.Numeric.KindOf, Codicil.Objects.Points, Codicil.Types.Ty, Codicil.Types.Reading, Codicil.Types.Verification, Codicil.Types.Location, Codicil.Types.Verifier, Codicil.Types.location_refl, Codicil.Types.controlled_not_verifier_byref, Codicil.LoadsStores.Controlled, Codicil.Calls.ThisCorrect.


<a id="III.1.8.1.2.3"></a>

## §III.1.8.1.2.3

Cited by: stloc, starg, box, stfld, stind, newobj, ret, calls, Codicil.Types.DirectBase, Codicil.Types.Verifier, Codicil.Types.certificate_iff, Codicil.Types.Merge, Codicil.Types.verifier_refl, Codicil.Types.verifier_working_of_other, Codicil.Types.boxed_param_unmanaged_constraint, Codicil.Types.typedref_no_boxed_form, Codicil.Types.boxed_param_not_assignable, Codicil.Types.controlled_merge, Codicil.Types.region_list, Codicil.Types.Decide.decide, Codicil.Types.Decide.Universe.judge, Codicil.Types.Decide.Local.answer, Codicil.Types.Decide.Local.test, Codicil.Types.Decide.Universe.UniverseCloses, Codicil.Types.Decide.Universe.Suffices, Codicil.Types.Decide.Universe.GoalsClose, Codicil.Types.Decide.Local.Adequate, Codicil.Types.Decide.Local.conclusive, Codicil.Types.Decide.verifierApart, Codicil.Types.Decide.Apart.region_all, Codicil.Types.Decide.Apart.Rows, Codicil.Method.verifier_line, Codicil.Method.merge_self.


<a id="III.1.8.1.3"></a>

## §III.1.8.1.3

Cited by: method-flow, method-marks, Codicil.Types.ObjectType, Codicil.Types.Closest, Codicil.Types.Merge, Codicil.Types.StackMerge, Codicil.Types.controlled_merge, Codicil.Types.comparable_least, Codicil.Types.mergeLeast_isLUB, Codicil.Types.Siblings.typeCounterexample, Codicil.Types.Siblings.mergedLeast, Codicil.Types.merge_not_complete, Codicil.Types.Vectors.array_not_least, Codicil.Method.merge_keeps_iff, Codicil.Method.merge_upper, Codicil.Method.managed_base_breaks_upper, Codicil.Method.verifier_line, Codicil.Method.merge_self, Codicil.Method.merge_int32_native, Codicil.Method.StoreAll, Codicil.Method.storeAll_upper, Codicil.Method.Orders.order_decides_success, Codicil.Method.Orders.order_decides_result, Codicil.Method.mergeLeast_orders_agree, Codicil.Method.classes_orders_agree, Codicil.Method.DeclaredClass.needed, Codicil.Method.Marks.Combined.


<a id="III.1.8.1.4"></a>

## §III.1.8.1.4

Cited by: stloc, ldarg, ldarga, starg, dup, pop, add, sub, mul, and, or, xor, shl, ceq, conv, box, isinst, ldflda, stfld, stind, newobj, stelem, brfalse, brtrue, beq, bne.un, ret, throw, call, callvirt, calls, method-marks, Codicil.Method.Marks.Tracked, Codicil.Method.Marks.AtEntry, Codicil.Method.Marks.Constructs, Codicil.Method.Marks.AfterInstruction, Codicil.Method.Marks.Combined, Codicil.Method.Marks.IntoHandler, Codicil.Method.Marks.ArgumentIsUninitThis.


<a id="III.1.8.1.5"></a>

## §III.1.8.1.5

Cited by: newobj, br, brfalse, brtrue, beq, bge, bge.un, bgt, bgt.un, ble, ble.un, blt, blt.un, bne.un, switch, leave.


<a id="III.1.9"></a>

## §III.1.9

Cited by: ldstr, box, initobj, isinst, ldobj, newarr, newobj, ldtoken, calls.


<a id="III.2"></a>

## §III.2

Cited by: br, brfalse, brtrue, beq, bge, bge.un, bgt, bgt.un, ble, ble.un, blt, blt.un, bne.un, switch, leave, prefixes, method-flow, Codicil.Prefixes.Together.

- Augments, line 434, Default Interface Methods, “Proposed specification change”.
  - br, brfalse, brtrue, beq, bge, bge.un, bgt, bgt.un, ble, ble.un, blt, blt.un, bne.un, switch, leave: In §III.2.1 the text under this heading extends the paragraph on the boxing that the constrained. prefix does. The rule cites the opening paragraph of §III.2, on branches to what follows a prefix, which the text leaves as it is.
  - prefixes, Codicil.Prefixes.Together: In §III.2.1 the text under this heading extends the paragraph on the case where ptr, the managed pointer operand of constrained., is boxed. It changes nothing about which instruction a prefix may precede, about how prefixes combine, or about the operands of a prefix.
  - method-flow: In §III.2.1 the text under this heading extends the paragraph on the boxing that the constrained. prefix does, and for §I.8.9.5 it changes when a type initializer runs. What is cited here is the opening paragraph of §III.2, on branches to what follows a prefix, and the note of §I.8.9 on which types are object types, both of which the text leaves as they are.
- Augments, line 802, Static Interface Methods, “III.2.1, constrained. - (prefix) invoke a member on a value of a variable type (page 316)”.
  - br, brfalse, brtrue, beq, bge, bge.un, bgt, bgt.un, ble, ble.un, blt, blt.un, bne.un, switch, leave: The text under this heading permits the constrained. prefix on call and ldftn. The rule cites the opening paragraph of §III.2, on branches to what follows a prefix, which holds for every prefix and which the text leaves as it is.
  - method-flow: The text under this heading permits the constrained. prefix on call and ldftn. What is cited here is the opening paragraph of §III.2, on branches to what follows a prefix, which holds for every prefix and which the text leaves as it is.
  - Codicil.Prefixes.Together: The text under this heading permits constrained. on call and ldftn. What is cited here is the opening paragraph of §III.2, on what follows a prefix, and that the operand of constrained. is a valid token, both of which the text leaves as they are.
- Augments, line 1078, ByRefLike types in generics, “III.2.1”.
  - br, brfalse, brtrue, beq, bge, bge.un, bgt, bgt.un, ble, ble.un, blt, blt.un, bne.un, switch, leave: The text under this heading adds a case to what a call with the constrained. prefix does when it runs. The rule cites the opening paragraph of §III.2, on branches to what follows a prefix, which the text leaves as it is.
  - prefixes, Codicil.Prefixes.Together: The text under this heading adds a case to what a call with the constrained. prefix does when it runs. It changes nothing about which instruction a prefix may precede, about how prefixes combine, about the operands of a prefix, or about what the stack holds.
  - method-flow: The text under this heading adds a case to what a call with the constrained. prefix does when it runs. What is cited here is the opening paragraph of §III.2, on branches to what follows a prefix, which the text leaves as it is.

<a id="III.2.1"></a>

## §III.2.1

Cited by: callvirt, prefixes, calls, Codicil.Prefixes.MayPrecede, Codicil.Prefixes.record, Codicil.Callvirt.Compared.

- Augments, line 434, Default Interface Methods, “Proposed specification change”.
  - prefixes, Codicil.Prefixes.MayPrecede, Codicil.Prefixes.record: In §III.2.1 the text under this heading extends the paragraph on the case where ptr, the managed pointer operand of constrained., is boxed. It changes nothing about which instruction a prefix may precede, about how prefixes combine, or about the operands of a prefix.
  - Codicil.Callvirt.Compared: In §III.2.1 the text under this heading extends the case in which a value type is boxed to a method whose implementation an interface provides. What is compared after constrained. is the boxed form of the value type in that case as in the others.
- Augments, line 802, Static Interface Methods, “III.2.1, constrained. - (prefix) invoke a member on a value of a variable type (page 316)”.
  - Codicil.Prefixes.record: The text under this heading permits constrained. on call and ldftn. What is cited here is the opening paragraph of §III.2, on what follows a prefix, and that the operand of constrained. is a valid token, both of which the text leaves as they are.
- Augments, line 1078, ByRefLike types in generics, “III.2.1”.
  - prefixes, calls, Codicil.Prefixes.MayPrecede, Codicil.Prefixes.record: The text under this heading adds a case to what a call with the constrained. prefix does when it runs. It changes nothing about which instruction a prefix may precede, about how prefixes combine, about the operands of a prefix, or about what the stack holds.
  - Codicil.Callvirt.Compared: The text under this heading adds an exception that is thrown when the program runs, where thisType is byref-like and does not implement the method. It states no condition of verification, and what is compared with the class of the method stays the same.

<a id="III.2.2"></a>

## §III.2.2

Cited by: prefixes, Codicil.Prefixes.MayPrecede, Codicil.Prefixes.record.


<a id="III.2.3"></a>

## §III.2.3

Cited by: prefixes, calls, Codicil.Prefixes.MayPrecede, Codicil.Prefixes.record, Codicil.Calls.Pushed.


<a id="III.2.4"></a>

## §III.2.4

Cited by: prefixes, calls, method-flow, Codicil.Exceptions.TailCallSource, Codicil.Prefixes.MayPrecede, Codicil.Prefixes.record.


<a id="III.2.5"></a>

## §III.2.5

Cited by: prefixes, Codicil.Prefixes.MayPrecede, Codicil.Prefixes.Together, Codicil.Prefixes.record.


<a id="III.2.6"></a>

## §III.2.6

Cited by: prefixes, Codicil.Prefixes.MayPrecede, Codicil.Prefixes.Together.


<a id="III.3.1"></a>

## §III.3.1

Cited by: add.


<a id="III.3.3"></a>

## §III.3.3

Cited by: and.


<a id="III.3.5"></a>

## §III.3.5

Cited by: brtrue, beq.


<a id="III.3.6"></a>

## §III.3.6

Cited by: bge.


<a id="III.3.7"></a>

## §III.3.7

Cited by: bge.un.


<a id="III.3.8"></a>

## §III.3.8

Cited by: bgt.


<a id="III.3.9"></a>

## §III.3.9

Cited by: bgt.un.


<a id="III.3.10"></a>

## §III.3.10

Cited by: ble.


<a id="III.3.11"></a>

## §III.3.11

Cited by: ble.un.


<a id="III.3.12"></a>

## §III.3.12

Cited by: blt.


<a id="III.3.13"></a>

## §III.3.13

Cited by: blt.un.


<a id="III.3.14"></a>

## §III.3.14

Cited by: bne.un.


<a id="III.3.15"></a>

## §III.3.15

Cited by: br, Codicil.Exceptions.BranchSource, Codicil.Exceptions.BranchTarget2, Codicil.Exceptions.BranchNoEntryIII.


<a id="III.3.17"></a>

## §III.3.17

Cited by: brfalse, Codicil.Branches.KindIn.


<a id="III.3.18"></a>

## §III.3.18

Cited by: brtrue, Codicil.Branches.KindIn.


<a id="III.3.19"></a>

## §III.3.19

Cited by: ldarg, ldarga, starg, newobj, call, calls, method-marks, Codicil.Calls.ThisSig, Codicil.Calls.Pops, Codicil.Calls.ThisCorrect, Codicil.Calls.Pushed, Codicil.Call.Bound, Codicil.Method.Marks.Tracked, Codicil.Method.Marks.Constructs, Codicil.Method.Marks.AfterInstruction, Codicil.Method.Marks.Combined, Codicil.Method.Marks.ReceiverIsArgument0, Codicil.Method.Marks.ArgumentIsUninitThis, Codicil.Method.Marks.WritesArgument0.

- Augments, line 846, Static Interface Methods, “III.3.19, call - call a method (page 342)”.
  - ldarg, ldarga, starg: The text under this heading changes the second paragraph of the Description of call, and an item of its list, to cover virtual static methods. The rule cites the sentence that numbers the arguments on the callee side, which the text leaves as it is.
  - newobj: The text under this heading changes the second paragraph of the Description of call, and an item of its list, to cover virtual static methods. What is cited here is the paragraph on a call to a non-final virtual method on an instance, which the text leaves as it is.
  - calls, Codicil.Calls.ThisSig, Codicil.Calls.Pops, Codicil.Calls.ThisCorrect, Codicil.Calls.Pushed, Codicil.Call.Bound: The text under this heading changes the second paragraph of the Description of call, and an item of its list, to cover virtual static methods. What is cited here is what the section says of the operands, of this, of the verification of a call and of its result, which the text leaves as it is.
  - method-marks, Codicil.Method.Marks.Tracked, Codicil.Method.Marks.Constructs, Codicil.Method.Marks.AfterInstruction, Codicil.Method.Marks.Combined, Codicil.Method.Marks.ReceiverIsArgument0, Codicil.Method.Marks.ArgumentIsUninitThis, Codicil.Method.Marks.WritesArgument0: The text under this heading changes the second paragraph of the Description of call, and the second item of its list, to cover virtual static methods. What is cited here is what the section says of the this pointer and of the verification of a call, which the text leaves as it is.

<a id="III.3.21"></a>

## §III.3.21

Cited by: ceq, brtrue.


<a id="III.3.27"></a>

## §III.3.27

Cited by: conv, Codicil.Conv.Destination.


<a id="III.3.33"></a>

## §III.3.33

Cited by: dup, method-marks, Codicil.Method.Marks.AfterInstruction.


<a id="III.3.34"></a>

## §III.3.34

Cited by: ret, throw, rethrow, endfilter, method-flow, Codicil.Exceptions.FilterEndsWithEndfilter, Codicil.Exceptions.SingleEndfilter, Codicil.Exceptions.NestsWithin, Codicil.Exceptions.WellFormed, Codicil.Exceptions.NoFallThroughIntoFilterOrHandler, Codicil.Exceptions.ThrowSource, Codicil.Exceptions.RetSource, Codicil.Exceptions.EndfilterSource, Codicil.Exceptions.LeaveNotInFilterFinallyOrFault, Codicil.Exceptions.RethrowNotInFilterWithinCatch, Codicil.Method.Flow.EndsPath, Codicil.Method.Flow.ExceptionArrival, Codicil.Method.Flow.FilteredArrival.


<a id="III.3.35"></a>

## §III.3.35

Cited by: ret, throw, endfinally, method-flow, Codicil.Exceptions.NoFallThroughIntoFilterOrHandler, Codicil.Exceptions.NoFallThroughExit, Codicil.Exceptions.ThrowSource, Codicil.Exceptions.RetSource, Codicil.Exceptions.EndfinallySource, Codicil.Exceptions.HandlerEndsNormally, Codicil.Exceptions.LeaveNotInFilterFinallyOrFault, Codicil.Method.Flow.EndsPath, Codicil.Method.Flow.FinallyArrival.


<a id="III.3.37"></a>

## §III.3.37

Cited by: Codicil.Exceptions.JmpSource.


<a id="III.3.38"></a>

## §III.3.38

Cited by: ldarg, method-marks, Codicil.Method.Marks.AfterInstruction.


<a id="III.3.39"></a>

## §III.3.39

Cited by: ldarga.

- Augments, line 1163, Transient pointers, “Transient pointers”.

<a id="III.3.40"></a>

## §III.3.40

Cited by: ldc.i4, ldc.i8.


<a id="III.3.41"></a>

## §III.3.41

Cited by: add, sub, mul, and, or, xor, shl, ceq, conv, brfalse, brtrue, beq, bge, bge.un, bgt, bgt.un, ble, ble.un, blt, blt.un, bne.un, switch, throw, endfilter, Codicil.Numeric.KindOf.


<a id="III.3.42"></a>

## §III.3.42

Cited by: ldind, Codicil.Objects.Variant, Codicil.Objects.Points.


<a id="III.3.43"></a>

## §III.3.43

Cited by: ldloc.


<a id="III.3.44"></a>

## §III.3.44

Cited by: ldloca.

- Augments, line 1163, Transient pointers, “Transient pointers”.

<a id="III.3.45"></a>

## §III.3.45

Cited by: ldnull, ceq, conv, brfalse, brtrue, beq, bge, bge.un, bgt, bgt.un, ble, ble.un, blt, blt.un, bne.un, throw, Codicil.Numeric.KindOf.


<a id="III.3.46"></a>

## §III.3.46

Cited by: leave, method-flow, Codicil.Exceptions.Block.associatedProtected, Codicil.Exceptions.LeaveSource1, Codicil.Exceptions.LeaveOutward, Codicil.Exceptions.LeaveSource3, Codicil.Exceptions.LeaveTarget2, Codicil.Method.Flow.FinallyArrival.


<a id="III.3.48"></a>

## §III.3.48

Cited by: mul.


<a id="III.3.51"></a>

## §III.3.51

Cited by: nop.


<a id="III.3.53"></a>

## §III.3.53

Cited by: or.


<a id="III.3.54"></a>

## §III.3.54

Cited by: pop.


<a id="III.3.57"></a>

## §III.3.57

Cited by: ret, Codicil.Exceptions.RetSource, Codicil.Ret.Returned.


<a id="III.3.58"></a>

## §III.3.58

Cited by: shl.


<a id="III.3.61"></a>

## §III.3.61

Cited by: starg.


<a id="III.3.62"></a>

## §III.3.62

Cited by: stind, Codicil.Objects.Variant.


<a id="III.3.63"></a>

## §III.3.63

Cited by: stloc.


<a id="III.3.64"></a>

## §III.3.64

Cited by: sub.


<a id="III.3.66"></a>

## §III.3.66

Cited by: switch, Codicil.Exceptions.BranchNoEntryIII, Codicil.Branches.KindIn.


<a id="III.3.67"></a>

## §III.3.67

Cited by: xor.


<a id="III.4.1"></a>

## §III.4.1

Cited by: ceq, conv, box, brfalse, brtrue, beq, bge, bge.un, bgt, bgt.un, ble, ble.un, blt, blt.un, bne.un, throw, callvirt, Codicil.Numeric.KindOf, Codicil.Objects.Parameter, Codicil.Types.ValueType, Codicil.Callvirt.Compared.


<a id="III.4.2"></a>

## §III.4.2

Cited by: callvirt, calls, Codicil.Calls.Pops, Codicil.Calls.ThisCorrect, Codicil.Calls.Pushed.

- Augments, line 434, Default Interface Methods, “Proposed specification change”.
  - Codicil.Calls.Pops, Codicil.Calls.ThisCorrect, Codicil.Calls.Pushed: For §III.4.2 the text under this heading adds two exceptions that callvirt may throw when it runs, and in §III.2.1 it extends the paragraph on the case where ptr is boxed. It changes no condition under Correctness or Verifiability, and nothing about what is taken from the stack or pushed.

<a id="III.4.5"></a>

## §III.4.5

Cited by: initobj.


<a id="III.4.6"></a>

## §III.4.6

Cited by: isinst, Codicil.Objects.Parameter.


<a id="III.4.11"></a>

## §III.4.11

Cited by: ldflda, Codicil.Objects.Holder.


<a id="III.4.13"></a>

## §III.4.13

Cited by: ldobj.


<a id="III.4.14"></a>

## §III.4.14

Cited by: ldsfld.


<a id="III.4.16"></a>

## §III.4.16

Cited by: ldstr.


<a id="III.4.17"></a>

## §III.4.17

Cited by: ldtoken.


<a id="III.4.20"></a>

## §III.4.20

Cited by: newarr, Codicil.Objects.Points.


<a id="III.4.21"></a>

## §III.4.21

Cited by: newobj, br, brfalse, brtrue, beq, bge, bge.un, bgt, bgt.un, ble, ble.un, blt, blt.un, bne.un, switch, leave, method-marks, Codicil.Newobj.DelegateType, Codicil.Method.Marks.ArgumentIsUninitThis.

- Augments, line 1169, Creating arrays using newobj, “Creating arrays using newobj”.
  - br, brfalse, brtrue, beq, bge, bge.un, bgt, bgt.un, ble, ble.un, blt, blt.un, bne.un, switch, leave: The text under this heading replaces the note in §III.4.21 on creating zero-based, one-dimensional arrays with newobj. The rule cites the verification rules for creating a delegate, which the text leaves as they are.
  - method-marks, Codicil.Method.Marks.ArgumentIsUninitThis: The text under this heading replaces the note in §III.4.21 on creating zero-based, one-dimensional arrays with newobj. What is cited here is what that section says of the object that a constructor is called on, which the text leaves as it is.
  - Codicil.Newobj.DelegateType: The text under this heading replaces what §III.4.21 says of zero-based, one-dimensional arrays. What is cited here is what that section asks of the arguments.

<a id="III.4.24"></a>

## §III.4.24

Cited by: rethrow, Codicil.Exceptions.RethrowSource, Codicil.Exceptions.RethrowNotInEmbeddedHandler, Codicil.Exceptions.RethrowNotInFilterWithinCatch, Codicil.Exceptions.RethrowAllowed.


<a id="III.4.27"></a>

## §III.4.27

Cited by: stelem, Codicil.Objects.Variant, Codicil.Objects.Points.


<a id="III.4.28"></a>

## §III.4.28

Cited by: stfld, Codicil.Objects.Holder.

- Augments, line 1228, Init-only static fields, “Init-only static fields”.
  - Codicil.Objects.Holder: The text under this heading replaces a note of §III.4.28 on init-only fields. What is cited here of that section is what it says of the type of obj.

<a id="III.4.31"></a>

## §III.4.31

Cited by: throw.


