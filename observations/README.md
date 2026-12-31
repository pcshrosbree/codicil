# Observation requests

> **TL;DR:** A request asks what named implementations do with a few small pieces of CIL.
> It is written from the project's reading of the sources alone. Each request is about
> one *finding* or a few related ones. A finding is a place where the sources are silent,
> ambiguous or in conflict. The request gives small pieces of CIL that separate the
> candidate readings, and the verdict each reading gives. It says nothing about what any
> implementation does. Observations are made by people other than those who write the rules,
> after the reading is committed.

The [charter](../CHARTER.md), section 3, says how implementations are observed and why
no rule rests on an implementation. This folder holds the requests.

## What a request holds

- **The finding** it is about, or the findings, and the commit at which each finding, its
  *working choice* and its other readings were recorded. The working choice is the reading the
  rules follow while the finding is open. The reading comes first: a request is written
  only for a finding that is already committed.
- **The cases.** They are small instruction sequences, methods or descriptions of a file, on
  which the readings give different verdicts. They are written in the assembly syntax of
  ECMA-335, Partition II, and a request names any encoding that a case needs beyond that
  notation. The instruction in question is marked, where the question is about one. It can also
  be about the header of a method, a clause of its exception table, or a method with no
  instruction.
- **The verdict under each reading:** accepted, unverifiable or invalid, for the marked
  instruction. If the rest of the method is verifiable, this is also the verdict for
  the method. Requests OR-043 to OR-060 are about conditions on a whole method, and give
  the verdict for the method. They name other findings that were seen to bear on a
  case, and the reading of each that the verdict takes. No request claims to name all of them.
- **What to record:** for each named implementation and version, whether it accepts the
  method as verifiable or rejects it, and, if it rejects it, with what message.

A request does not say which verdict is expected of an implementation, and its author
does not see the results until the project's maintainer passes them on with a ruling
(the maintainer's decision on the finding).

A request may be about a finding that is already ruled, since a ruling on the text does
not end observation. The request then gives the ruling. A result that differs from a
ruling is recorded as a divergence; it does not change the ruling by itself.

A request describes the library as it stood at the commit named in its "Recorded at" row.
Requests OR-019 to OR-033 say that the project has no rule yet for `ret`. There is one since
the batch `branches`. The requests of that batch, OR-034 to OR-037, say for which of their
instructions the project now has a rule.

Requests OR-013 and OR-014 do not name finding F-217, which was recorded after them. By its
other reading a `leave` also falls through to the next instruction. The `leave` that ends a
protected block in their cases then falls out of the block and into the handler after it, and
the cases are invalid under that reading, whatever the reading of the finding in question. The
later requests that have such a block, OR-048 to OR-051 among them, say so of their own cases.

## How a request spells a type

The assembly syntax of Partition II lets a user-defined type be written with the keyword `class`
or `valuetype` before its name, or without one. Every request spells types by these four points:

1. **No keyword before a user-defined type that an instruction takes, or that is the owner of a
   member.** The owner is the type before `::` in a reference to a method or a field. In these two
   places the type is written without `class` or `valuetype`: `box S`, `constrained. C` and
   `call instance void S::N()`.
2. **The keyword stays in a signature, and where the type is part of a larger type.** The types of
   parameters, local variables, return values and fields keep it, as in `valuetype S& p`. So do
   the types in the signature of a member that an instruction refers to, as in
   `call void TakesD(class D)`. A generic instantiation and an array type keep it in every place:
   ``class G`1<int32>``, `valuetype S[]`.
3. **Never `valuetype` or `class` before the name that a built-in type has in the library.** In a
   signature the type has its own name, such as `unsigned int32`. Where an instruction takes the
   type by its name in the library, point 1 applies: `[mscorlib]System.UInt32`, not
   `valuetype [mscorlib]System.UInt32`.
4. **For now, a constraint of a generic parameter keeps the spelling it has,** as in
   `<(class B) T>`.

The rule chooses one spelling. It does not say that the other is invalid. §II.7.1 says that “the
grammar permits the use of a slightly simpler representation for specifying types”; its example is
`System.GC` in place of `class System.GC`. It calls such representations type specifications: a
*TypeSpec* is a *TypeReference*, a *Type*, or a scope alone. Where Partition II gives a grammar for
the owner of a member, the owner is a *TypeSpec*, as in `.override TypeSpec ‘::’ MethodName`
(§II.10.2). For the type that an instruction takes, we have found no grammar in Partitions I to
III. Partition III names the operand, as in `constrained. thisType`, and says what it is:
“thisType shall be a valid typedef, typeref, or typespec metadata token” (§III.2.1).

The examples of Partition II have both spellings. Without a keyword:
`newarr [mscorlib]System.Double` (§II.10.5.3) and
`call instance void [System.Drawing]System.Drawing.Size::.ctor(int32, int32)` (§II.13.2), whose
owner is a value type. With one:
`initobj valuetype [System.Drawing]System.Drawing.Size` (§II.13.2) and
`box valuetype [mscorlib]System.Int32` (§II.13.3). One passage requires the keyword for the
unboxed form of a value type. §II.13.1 says: “The unboxed form of a value type shall be referred
to by using the valuetype keyword followed by a type reference.” We have found no passage that
says whether this covers the type that an instruction takes and the owner of a member. That the
requests write a value type there without the keyword is the requests' choice.

The reason for the choice is what the text says each spelling stands for:

- A name without a keyword is a *TypeReference*. §II.7.3 says: “User-defined types are referenced
  either using their full name and a resolution scope or, if one is available in the same module,
  a type definition”.
- A name with a keyword is a *Type*, and “The grammar non-terminal Type describes an individual
  entry in a signature” (§II.7). The type that an instruction takes and the owner of a member are
  both outside the signatures of methods, fields and local variables. A signature for a type on
  its own is the one that a TypeSpec token indexes. §II.23.2.14 lists the forms of that signature:
  a pointer, a method pointer, an array and a generic instantiation. A class or a value type that
  is given only by its token is not among them. We have found no passage that says what metadata
  the spelling with the keyword stands for in these two places.

So a request uses the spelling without the keyword, which needs no signature. Item 5 under
“Signatures” in the augments document names further forms that the list of §II.23.2.14 lacks. It
also says that a class or a value type followed by its token does not make sense as a TypeSpec,
since such tokens “can be used directly”.

In every case, where the type that an instruction takes or the owner of a member is a non-generic
user-defined type, the token intended is that type's own TypeDef or TypeRef (and for a member in
the same module, its MethodDef or FieldDef), not a TypeSpec.

For point 2: in a signature the grammar asks for a *Type*, and a name without a keyword is not one
(§II.7.1). A generic instantiation and an array can only be written as a *Type* and are made from
one, and each is among the forms of §II.23.2.14.

For point 3: §II.7.2 says that the built-in types “shall be referenced in signatures only using
their special encodings (i.e., not using the general purpose valuetype TypeReference syntax)”.
§II.23.2.16 says of the two ways to encode such a type in a signature: “Only the short form is
valid.” Both passages are about signatures. Where an instruction takes such a type by its name in
the library, point 1 applies.

For point 4: the grammar of §II.10.1.7 makes a constraint a *Type*, and a user-defined type
written as a *Type* has the keyword. An example in the same section has none:
``.class Dict`2<(I1,I2)K, (Base)V> { … }``. The requests leave constraints as they are written.

Requests OR-007, OR-008, OR-009, OR-038, OR-040, OR-041 and OR-042 were first written with the
keyword in the places of point 1. They were brought to this rule on 2026-12-31, and each has a
note of that date. Only the spelling changed.

## Index

| Request | Finding | Question |
|---|---|---|
| [OR-001](requests/OR-001.md) | F-020 | Is a `leave` within a filter, a fault handler or a finally handler valid when its target is within the same region? |
| [OR-002](requests/OR-002.md) | F-010 | May a `leave` exit a filter? |
| [OR-003](requests/OR-003.md) | F-006 | Without the localsinit bit, is a load from a local that has been assigned verifiable? |
| [OR-004](requests/OR-004.md) | F-003 | May the same prefix appear twice on one instruction? |
| [OR-005](requests/OR-005.md) | F-002 | Is `volatile.` before an instruction that is not in its list invalid? |
| [OR-006](requests/OR-006.md) | F-019 | May `callvirt` call a method that is not virtual, or a method of an interface? |
| [OR-007](requests/OR-007.md) | F-018 | May `callvirt` be used through a managed pointer to a value type? |
| [OR-008](requests/OR-008.md) | F-013 | Does `constrained. callvirt` allow a method of an interface that thisType implements? |
| [OR-009](requests/OR-009.md) | F-024 | Must the pointer given to `constrained.` point to thisType itself? |
| [OR-010](requests/OR-010.md) | F-023 | Is a call to a method that returns a managed pointer verifiable? |
| [OR-011](requests/OR-011.md) | F-021 | Is a store to a local valid when the value's type is verifier-assignable-to the local's type but is not the same type? |
| [OR-012](requests/OR-012.md) | F-027 | Is `ldind` valid through a pointer to a type that is assignable-to the type the instruction names but is not that type? |
| [OR-013](requests/OR-013.md) | F-060 | May a `rethrow` stand in a handler that is nested within a catch handler? |
| [OR-014](requests/OR-014.md) | F-061 | May a `rethrow` stand in a filter that lies within a catch handler? |
| [OR-015](requests/OR-015.md) | F-028 | When two object types meet at a join, what type does the stack slot get? |
| [OR-016](requests/OR-016.md) | F-011 | Is adding an integer to a value loaded from a location of unmanaged pointer type verifiable? |
| [OR-017](requests/OR-017.md) | F-030 (ruled, R-001) | Is a vector verifier-assignable-to a general array of rank 1, or the reverse? |
| [OR-018](requests/OR-018.md) | F-044 | Which parts of the calling convention are compared between two method pointer types? |
| [OR-019](requests/OR-019.md) | F-104, F-108, F-110 and F-117 | Before the base constructor is called, may `this` be copied, discarded or stored, or its argument slot be written or have its address taken? |
| [OR-020](requests/OR-020.md) | F-102 | In a virtual method of a value type, is argument 0 a managed pointer to the value or its boxed form? |
| [OR-021](requests/OR-021.md) | F-011 | May the address of a local of unmanaged pointer type be stored to a local whose type is a managed pointer to that type, or a managed pointer to `native int`? |
| [OR-022](requests/OR-022.md) | F-120 | Before the base constructor is called, may `this` be compared with null by `ceq`? |
| [OR-023](requests/OR-023.md) | F-121 | May a method pointer be compared, added to or converted, as a `native int` may? |
| [OR-024](requests/OR-024.md) | F-144 and F-027 | May `ldind`, `stind`, `initobj` or `ldobj` name a type wider than the type its managed pointer points to, such as a four-byte type through an `int8&`? |
| [OR-025](requests/OR-025.md) | F-161 | May an init-only field be stored to outside the initializer of the class that declares it? |
| [OR-026](requests/OR-026.md) | F-165 | May `newobj` name a constructor of an abstract class? |
| [OR-027](requests/OR-027.md) | F-167 | May a delegate be made by `ldftn` for a virtual method? |
| [OR-028](requests/OR-028.md) | F-164 | May a boxed value be passed to a constructor for a parameter of type `object`? |
| [OR-029](requests/OR-029.md) | F-146 | May `ldobj` or `stfld` be used through a byref parameter? |
| [OR-030](requests/OR-030.md) | F-152 | May `ldflda` or `stfld` reach a field through a boxed value type or a boxed generic parameter? |
| [OR-031](requests/OR-031.md) | F-155 | Is the use of a field that is not accessible verifiable, by `ldsfld`, `ldflda` or `stfld`? |
| [OR-032](requests/OR-032.md) | F-173 and F-174 | May the array of `stelem.ref` be null, and may the value be boxed? |
| [OR-033](requests/OR-033.md) | F-154 and F-159 | Before the base constructor is called, may `ldflda` or `stfld` use `this`, or store it? |
| [OR-034](requests/OR-034.md) | F-204 | Which types may the operand of `brtrue` have? |
| [OR-035](requests/OR-035.md) | F-210 | May a method return a managed pointer or a typed reference verifiably? |
| [OR-036](requests/OR-036.md) | F-121 | May a method pointer be the operand of a branch, as a `native int` may? |
| [OR-037](requests/OR-037.md) | F-202 | Before the base constructor is called, may `this` be tested by `brfalse` or thrown by `throw`? |
| [OR-038](requests/OR-038.md) | F-268 and F-269 | In a call that names a value type as the class of the method, is `this` a managed pointer or the boxed value? And does the condition on `ldarg 0` bind a managed pointer? |
| [OR-039](requests/OR-039.md) | F-023 | Is a call of an array's `Address` method verifiable, with `readonly.` or without? |
| [OR-040](requests/OR-040.md) | F-001 | Is a call with an argument or a `this` of the wrong type invalid, or only unverifiable? |
| [OR-041](requests/OR-041.md) | F-271 | May `call` name an instance method of an interface that has a body? |
| [OR-042](requests/OR-042.md) | F-018, F-019 and F-013 | May `constrained. callvirt` name a method that a value type declares? And must the method be virtual? |
| [OR-043](requests/OR-043.md) | F-310 | Do the conditions on branch targets, on `tail.` and on fall through bind an instruction that no path reaches? |
| [OR-044](requests/OR-044.md) | F-324 and F-325 | Where two paths meet, may a slot hold values of different kinds, such as an `int32` and a `native int`, or of different types? |
| [OR-045](requests/OR-045.md) | F-308 and F-314 | What type may a catch handler name, and what does it receive where that is a value type? |
| [OR-046](requests/OR-046.md) | F-328 | Is a method verifiable if following it succeeds in one order of the paths and fails in another? |
| [OR-047](requests/OR-047.md) | F-327 | Is an instruction checked again when a merge changes the state kept for it? |
| [OR-048](requests/OR-048.md) | F-313, F-318 and F-320 | From which instructions does control arrive at a handler, and what do `leave` and `endfinally` cause? |
| [OR-049](requests/OR-049.md) | F-315, F-316, F-317 and F-319 | What are a filter, a filtered handler and a fault handler entered with, and from where? |
| [OR-050](requests/OR-050.md) | F-333, F-334, F-335 and F-336 | In a constructor, what holds where a path on which `this` is constructed meets one on which it is not? |
| [OR-051](requests/OR-051.md) | F-337 and F-338 | Is `this` uninitialized where a filter or a handler of a constructor is entered? |
| [OR-052](requests/OR-052.md) | F-340 | Does verification follow where a managed pointer came from, such as a byref parameter that `ceq` compares? |
| [OR-053](requests/OR-053.md) | F-330, F-331, F-335, F-339 and F-269 | For a `call` of a virtual method that is not final, which value is "the result of ldarg.0", and which calls does the condition bind? |
| [OR-054](requests/OR-054.md) | F-309 | Must a method without local variables have the localsinit bit set, and can a method with a tiny header be verifiable? |
| [OR-055](requests/OR-055.md) | F-332 and F-279 | Which call ends the state in which `this` is uninitialized, and may a constructor call itself? |
| [OR-056](requests/OR-056.md) | F-212 and F-329 | Must the constructor of `System.Object`, or of a value type, call another constructor before it returns? |
| [OR-057](requests/OR-057.md) | F-321 | Do unreached code and the entries of handlers count towards the maximum stack? |
| [OR-058](requests/OR-058.md) | F-322, F-323 and F-219 | Must the stack be empty at an instruction after a `br`, a `throw` or a `leave` unless an earlier branch names it, and does that bind the start of a handler? |
| [OR-059](requests/OR-059.md) | F-311 | May a `br` or a `leave` go to a call with the `tail.` prefix? |
| [OR-060](requests/OR-060.md) | F-305 and F-312 | May a path end at an `endfinally`, or never end? And may a method have no instruction? |

## Findings without a request

- **F-005.** Its readings give the same verdict for every method whose exception table
  §I.12.4.2.7 allows, so no valid method separates them.
- **F-026.** A request is still to be written. Its readings differ for `tail. constrained. call`
  of a static virtual method of an interface.
- **F-004, F-007, F-009, F-017, F-022 and F-025.** The readings of each
  differ only in the kind of rejection, invalid or unverifiable. Requests for them are
  still to be written; they can tell the readings apart only on an implementation that
  distinguishes the two kinds.
- **F-012.** A request is still to be written. A case needs `volatile.` before `ldsfld`.
- **F-008 and F-014.** Requests are still to be written. Clauses of the judgment on the flow of
  control and the stack cite them. OR-058 says what the other reading of F-014 gives for its case 5.
- **F-015 and F-016.** No clause written so far cites either of these findings. The index by
  finding says, for each, what is still to be written. Their other readings have an effect that is
  not established; a request is written for such a reading once its effect has been worked out.
- **F-051.** A request is still to be written. A store of a method pointer of one
  type to a local of another, as in OR-018, would separate its readings.
- **F-052.** A request is still to be written. The rule for `newobj` now tests the relation
  that the finding is about. A case needs `ldftn` or `ldvirtftn` as well, and neither has a rule yet.
- **F-053.** No rule written so far checks an override, so no method that separates its
  readings can be written yet with instructions that have rules.
- **The other findings of the shared definitions,** F-029 to F-050 apart from F-030
  and F-044, and F-062 to F-080. The rules for the loads and stores use the
  definitions on types, those for the branches use the ones on exception handling, and those for
  the calls use both. Requests
  for the findings whose readings differ on valid code are still to be written.
- **The other findings of the loads and stores:** F-101, F-105, F-106, F-107, F-109,
  F-111, F-112, F-113, F-114, F-116, F-118 and F-119. Requests are still to be
  written. The readings of F-101 and F-109 differ only in the kind of rejection. Request OR-040
  says how its cases can be turned into cases for F-109.
  F-113 is about values and changes no verdict.
- **The findings that the rule for `ldloc` raised,** F-301 to F-304. Requests for F-301 and
  F-302 are still to be written: a case for F-301 loads a local variable of a class type in a
  method without the localsinit bit, and a case for F-302 is `ldloc.s 0`. No clause cites
  F-303, which is about how many local variables a method may declare. F-304 is about what
  happens when a method is entered, and no verdict of the rules written so far depends on it.
- **The other findings of the numeric instructions,** F-122 to F-139. The case of OR-016
  bears on F-123 as well as on F-011. For the rest:
  - F-122, F-126, F-127, F-128 and F-129: requests are still to be written. The readings of
    F-122 differ only where a reading of F-011 keeps an unmanaged pointer type on the stack.
  - F-124, F-125, F-130 and F-131: requests are still to be written. The readings of each
    differ only in the kind of rejection.
  - F-134 is ruled (R-003). It is about `cgt.un`, which has no rule yet.
  - F-135 and F-136 are about instructions that have no rule yet.
  - F-132, F-133, F-137, F-138 and F-139: no clause cites them, and the effect of their other
    readings on a verdict is not established.
- **The other findings of the instructions on objects and addresses,** F-140 to F-176 without a
  row in the index:
  - F-149, F-150 and F-160: requests are still to be written. The readings of each differ only
    in the kind of rejection.
  - F-170: no valid method separates its readings.
  - F-171: no clause cites it, and no verdict is known to change under its other reading.
  - F-140 to F-143, F-145, F-147, F-148, F-151, F-153, F-156 to F-158, F-162, F-163, F-166,
    F-168, F-169, F-172, F-175 and F-176: requests are still to be written.
- **The other findings of the branches and the other transfers of control,** F-200 to F-224 without a
  row in the index:
  - F-200, F-201, F-203, F-208, F-211 and F-214: requests are still to be written. The readings of
    each differ only in the kind of rejection.
  - F-213: no case separates its readings yet. Such a case returns the `this` of a method of a value type, and
    so turns on F-210 as well. OR-052 says more, and has no case for it.
  - F-220, F-221 and F-223: no clause cites them.
  - F-222: a clause of the judgment on a whole method cites it. A request is still to be written;
    OR-060 names it and has no case for it.
  - F-205 to F-207, F-209 and F-215 to F-218: requests are still to be written.
  - F-224, a part of F-134 until 2026-12-22: a request is still to be written, for `bge`, `bgt`, `ble`
    and `blt` on two managed pointers.
- **The other findings of the calls and of the list of prefixes,** F-260 to F-290 without a row in the
  index:
  - F-260 to F-264, F-267, F-274 and F-289: requests are still to be written. The readings of each
    differ only in the kind of rejection.
  - F-265, F-266, F-270, F-272, F-273, F-275 to F-278, F-280 to F-288 and F-290: requests are still
    to be written.
- **The findings on a whole method,** F-305 to F-340 without a row in the index. F-305 to F-328 are those
  of the judgment on the flow of control and the evaluation stack
  ([`docs/differences/method-flow.md`](../docs/differences/method-flow.md), questions T to X), and
  F-329 to F-340 those of what is kept along the paths of a method about `this`
  ([`docs/differences/method-marks.md`](../docs/differences/method-marks.md), questions Y, Z and
  AA). Requests OR-043 to OR-060 are about them, and give verdicts for whole methods.
  - F-306 and F-307: the readings of each differ only in the kind of rejection. OR-043, OR-044, OR-058 and
    OR-060 say where their verdicts take the working choice of F-306.
  - F-326: its readings differ only in the kind of rejection. With what the judgment on `this` keeps, two
    states never fail to combine, so no method separates them.
  - Of F-313, three readings change verdicts and have cases in OR-048. For two more, and for one of F-318, no
    method is known that separates them from the working choice. That is argued and not proved, and OR-048 says so.
  - These requests also have cases for findings of earlier batches: F-212 (OR-056), F-219 (one case, in OR-058)
    and F-279 (OR-055, for `call`; its reading on `callvirt` has no case yet). OR-053 has the
    readings of F-269 on an object reference, and OR-038 the one on a managed pointer.
- **Other readings added to findings that have a request.** F-013 now has five other readings. Case A
  of OR-008 separates two of them from the working choice: the literal reading of "subclass", which
  that request sets out, and the reading by which the first sentence on verifiability governs, which
  was recorded after it. OR-042 says what each of the five gives for its cases. F-018 now
  has three: OR-007 and OR-038 have cases without `constrained.`, and OR-042 has the cases with it.
  F-019 has a second one, on `constrained. callvirt`, which OR-042 covers. F-268 has a third one, which
  case 7 of OR-038 separates from the others; the note at the end of that request says so.
