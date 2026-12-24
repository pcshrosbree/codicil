<p>
  <a href="../README.md">
    <picture>
      <source media="(prefers-color-scheme: dark)" srcset="../assets/logo/codicil-lockup-horizontal-dark.svg">
      <img src="../assets/logo/codicil-lockup-horizontal.svg" alt="Codicil" width="248">
    </picture>
  </a>
</p>

# Checking a case from outside: the command-line driver

> *`scripts/check.sh CASE.json` gives the library's checker one CIL instruction, with
> the state before it and everything the rules take as given, and prints the checker's verdict:
> accepted, invalid or unverifiable. A rejection names the clauses that failed. Where there is no
> verdict, the answer is undecided or outside the slice, and neither of these is a rejection. A case
> can also be a whole method, which the driver follows with the library's solver; its answers are
> others, and section 13 gives them. The case is a JSON file, and this page gives its format. The
> driver infers nothing: what the case says is what the rules are given. It is tested, not proved.*

## 1. What it does, and what its answer is worth

The library states a rule for each instruction of the *first slice*, the first group of 57
families of instructions that it covers. It has a checker, `step`, that computes what the rules
say. The driver, [`Tools/Check.lean`](../Tools/Check.lean), lets anyone run that checker on a case
without writing Lean. It reads the case, builds the inputs of `stepWith`
([`Codicil/Instr/Decide.lean`](../Codicil/Instr/Decide.lean)) from it, runs that function, and
prints what it gave. It adds no judgment of its own.

**There are two kinds of case.** One is an instruction, and sections 4 to 12 are about it. The other is
a whole method, which the driver follows with the library's solver for methods
([`Codicil/Method/Joined.lean`](../Codicil/Method/Joined.lean)). Sections 13 and 14 are about it. What
this section says next of the answers is about an instruction; that the driver is tested and not
proved, and that an answer is a reading, holds for both.

There are five answers. Three are verdicts of the checker: `accepted`, `invalid` and
`unverifiable`. The other two say that there is no verdict, and are not rejections: `undecided`,
where a comparison of types was not settled, and `outside the slice`, where the driver does not
know the name of the instruction as it is written: the library has no rule for it, or the name is
misspelt or not in the form of section 8. Section 10 explains each.

**The driver is tested, not proved.** Its answer is computed by interpreted code, and Lean's
kernel, which checks every proof and every example of the library, does not check it. The code
that reads the case and prints the answer has no proof either. `scripts/check_tests.sh` compares
its answers on the cases of [`tests/check/`](../tests/check/cases.txt) with the answers expected.
Most of those cases are examples of the library, which the kernel has checked, and each names its
example. A passing test shows that the driver gives the answer that the author of the test expected.
That is self-consistency and nothing more: it is not evidence that a reading of the standard is right.

**An answer is the project's reading, not a fact about an implementation.** Nothing in this
library is yet a reference for any instruction (see the [status](../README.md#status-work-in-progress)).
Each verdict lists the open or ruled questions that it rests on. The list can be empty.

## 2. Running it

You need what the library needs: [elan](https://github.com/leanprover/elan), and nothing else.

```sh
scripts/check.sh CASE.json [--reading NAME] [--fuel N] [--visits N]
```

It can be run from any folder. The first run builds the library, which takes some minutes.
After that a run takes about a second. The answer goes to standard output, and what the build
prints goes to standard error. To try it, run this from the root of the repository:

```sh
scripts/check.sh tests/check/worked.json
```

The answer is `unverifiable`, and the exit code is 11. Section 12 shows the case and the answer in
full.

- `--reading NAME` chooses one of the named readings of the standard in
  [`Codicil/Types/Types.lean`](../Codicil/Types/Types.lean) (`Types.Reading`): `working`,
  `vectorsInRule6`, `controlledAsOrdinary`, `unmanagedNativeAtIntermediate` or
  `unmanagedAsOwnType`. The default is `working`, the project's working choices.
- `--fuel N` bounds a search for the answer to a comparison of types. `N` is a natural number, and
  the default is 40, the fuel of the library's examples of `stepWith`. The library compares types
  in three steps ([`Codicil/Types/Decide.lean`](../Codicil/Types/Decide.lean)), and asks each only
  where the one before does not know. The first is a search that uses no fuel. The second is for
  verifier-assignable-to only: three tests, each of which can show that the relation does not hold.
  One of them collects the types that the first type leads to, and the fuel bounds the number of
  rounds. The third collects the types that can play a part, and then searches among them. The fuel
  bounds the number of rounds of the collection and the depth of the search. 0 is allowed. The third
  step and that one test then settle nothing.
- `--visits N` bounds the following of a whole method, and is an error of use for an instruction:
  section 13.

## 3. How a case is written

A case is one JSON document. It follows the declarations of the library, field for field and
name for name, by five rules.

1. **A structure** is an object with the structure's field names, each given once. A field that the
   structure does not have is an error, and so is a field that is missing, unless this page says
   that it may be left out.
2. **A value of an inductive type** (a type made of named *constructors*) is the name of the
   constructor, as a string: `"add"`, `"void"`. If the constructor has arguments, it is an array
   of the name and the arguments, in the order of the declaration: `["ldloc", 0]`,
   `["byref", ["integer", "w32", false]]`.
3. **A list** is an array.
4. **An optional value** is the value, or JSON's `null` for none. This is not the null type,
   which is the string `"null"`.
5. **A function** is a *table*: an array of rows. Each row is an array of the arguments and then
   the value: `"typeOf": [[2, "boolean"]]` says that token 2 names the type bool. Two rows with
   the same argument are an error. Where the value is `true` or `false`, a row may say either.

**Two lookups need a row,** because a default would be a guess that could decide the verdict:

- `nextOf` needs a row for `pc`, the address of the instruction, in every case that is an instruction.
  In a whole method it needs one for every instruction (section 13);
- `invokeOf` needs a row for the token of the constructor where the instruction is `newobj` and
  `facts.sequence` is not `"other"`. For the constructor of a delegate type, the row gives the
  signature of that type's `Invoke` method. For any other constructor the rule does not read the
  signature, but the search for the answer still compares it with the signature of the function
  that was loaded, so the row is needed there too. What you write in it can then decide whether the
  answer is `undecided`. It cannot change the verdict where there is one.

What the rows of the tables do not cover otherwise has a default, and sections 5 and 6 give it for
each table. A table that needs no row may be left out, and is then empty.

**Numbers.**

- The names of types, the tokens and the generic parameters are natural numbers that you choose.
  Only whether two of them are equal matters.
- Addresses, lengths, counts, the indices of arguments and local variables, the flags of `no.` and the
  alignment of `unaligned.` are natural numbers that mean what they mean in the method.
- The constants of `ldc.i4` and `ldc.i8` and the offsets of branches are integers, and may be
  negative.

## 4. The parts of a case

| Field | What it is | Declared as |
|---|---|---|
| `kind` | `"instruction"`. The other kind of case, `"method"`, has other parts: section 13 | — |
| `about` | A note of your own, a string. It may be left out, and the driver ignores it | — |
| `method` | What is fixed for the method that holds the instruction: section 5 | `Method` in [`Codicil/Instr.lean`](../Codicil/Instr.lean) |
| `facts` | What the rules take as given about the instruction: section 7 | `Facts` in [`Codicil/Instr.lean`](../Codicil/Instr.lean) |
| `pc` | The address of the instruction. With prefixes, it is the address of the first prefix | the parameter `pc` of `step`, in the same file |
| `instr` | The instruction, `prefixes` and `op`: section 8 | `Instr`, in the same file |
| `state` | The state before the instruction: an object with one field, `stack`, a list of types with the top of the stack first | `State` in [`Codicil/State.lean`](../Codicil/State.lean) |

## 5. The method

The fields of `method` are those of `Method` in [`Codicil/Instr.lean`](../Codicil/Instr.lean),
without `reading`, which the command line gives. These have to be there:

| Field | What it is |
|---|---|
| `program` | The declarations that the relations on types read: section 6 |
| `stringName` | The name that the program gives System.String |
| `handles` | The three types that `ldtoken` pushes: an object with the fields `method`, `type` and `field`, for System.RuntimeMethodHandle, System.RuntimeTypeHandle and System.RuntimeFieldHandle (`Handles` in [`Ldtoken.lean`](../Codicil/Families/Ldtoken.lean)) |
| `args` | The types of the method's arguments, `this` first for an instance method; the fixed arguments only |
| `locals` | The types of its local variables |
| `localsInit` | The `localsinit` flag of the method header |
| `returns` | The return type; `"void"` for none |
| `returnsByrefLike` | The return type is a byref-like type other than the typed reference, or a generic parameter that allows byref-like types |
| `writesArgument0` | The body contains `starg.s 0`, `starg 0`, `ldarga.s 0` or `ldarga 0` |
| `code` | `starts`, the addresses at which an instruction begins, and `size`, the length of the code (`Code` in [`Table.lean`](../Codicil/Exceptions/Table.lean)). No rule for one instruction reads `size` |
| `table` | The exception table: a list of entries, each with `tryStart`, `tryLength`, `handlerStart`, `handlerLength` and `handler` (`Entry`, in the same file). A handler is `["catch", token]`, `["filtered", address]`, `"finally"` or `"fault"` |
| `interior` | The addresses within the sequences that create a delegate, other than the first of each |

These are functions, written as tables. **Several of the defaults are statements about your
method, and not neutral.** A case that leaves a row out says what the last column says, and the
rules judge the instruction on it.

| Field | A row | What it says | Without a row |
|---|---|---|---|
| `nextOf` | `[address, address]` | The address of the instruction after the one at the first address. After a `switch` it is the address after its table of offsets | A row for `pc` has to be there. No rule reads another |
| `kindOf` | `[token, kind]` | The kind of a token: `"typeDef"`, `"typeRef"`, `"typeSpec"`, `"fieldDef"`, `"fieldRef"`, `"methodDef"`, `"methodRef"`, `"methodSpec"` or `"other"` | `"other"`: the token is of no kind that names a type, a field or a method |
| `typeOf` | `[token, type]` | The type that a token names | The token names no type |
| `fieldOf` | `[token, field]` | The field that a token names | The token names no field |
| `ctorOf` | `[token, constructor]` | What `newobj` reads of the method that a token names | The token names no method, for `newobj` |
| `calleeOf` | `[token, method]` | What `call` and `callvirt` read of the method that a token names | The token names no method, for `call` and `callvirt` |
| `invokeOf` | `[token, signature]` | For the constructor of a delegate type, the signature of that type's `Invoke` method | For `newobj` of a token `t`, a row for `t` has to be there if `facts.sequence` is not `"other"`: section 3 says why. No rule reads it otherwise |
| `stringLiteral` | `[token, true or false]` | Whether the token is a valid string literal token | `false`: it is not one |
| `names` | `[token, true or false]` | Whether the token names something. Only `ldtoken` reads this | `false`: it names nothing, whatever the other tables say of it |
| `nullable` | `[type, type]` | The first type is `System.Nullable` of the second | The type is not a nullable type |
| `byrefLike` | `[type, true or false]` | Whether the type is byref-like, or a generic parameter that allows byref-like types | `false`: it is neither |

### What a token names

A **field** has these fields, and all have to be there (`Field` in
[`Codicil/Families/Objects.lean`](../Codicil/Families/Objects.lean)):

| Field | What it is |
|---|---|
| `owner`, `type` | The type that declares it, and its own type |
| `isStatic` | It is static |
| `literal`, `initOnly` | It is marked `literal`; it is marked `initonly` |
| `overlappedObjectRef` | It holds an object reference, and another field overlaps it |
| `accessible` | It is accessible from the method that holds the instruction |
| `overlapsAccessible` | Every field that overlaps it is accessible from there |

A **constructor**, for `newobj`, has these, and all have to be there (`Ctor`, in the same file):

| Field | What it is |
|---|---|
| `owner`, `params` | The type that declares it, and the types of its parameters without `this` |
| `isCtor` | It is marked as an instance constructor |
| `isAbstract` | Its type is abstract |
| `accessible` | It is accessible from the instruction |

A **method**, for `call` and `callvirt`, is `Callee` in
[`Codicil/Groups/Calls.lean`](../Codicil/Groups/Calls.lean). The first four fields have to be
there. The others may be left out, and then have the default that the library's declaration gives
them:

| Field | What it is | Left out |
|---|---|---|
| `owner` | The type that the method reference names as its class; `null` for a method outside any type | |
| `takesThis` | It takes a `this` pointer | |
| `params` | The types of its parameters without `this`. For a variable argument list, with those that the call gives | |
| `ret` | Its return type; `"void"` for none | |
| `explicitThis` | The type of `this` that an `instance explicit` signature gives, or `null` | `null` |
| `isVirtual`, `isFinal`, `isAbstract` | It is virtual; final; abstract | `false` |
| `accessible` | Its visibility and accessibility allow a use from the instruction. For family access, §I.8.5.3.2 of the standard asks more, about the item that the method is called through. That is not included, and the rule does not test it | `true` |
| `returnsByrefLike` | It returns a byref-like type other than the typed reference, or a generic parameter that allows one | `false` |
| `takesByrefLike` | Some parameter has such a type | `false` |
| `isArrayAddress` | It is the `Address` method of an array type | `false` |
| `isBeginInvoke` | It is the `BeginInvoke` method of a delegate type | `false` |
| `isChainConstructor` | It is an instance constructor of the class of the calling method, or of its base class | `false` |

A **signature**, for the binding of a delegate, has the fields `convention`, a calling convention as
in section 9, `params`, the types of the parameters without `this`, and `result`, the return type
(`Signature` in [`Codicil/Families/Newobj.lean`](../Codicil/Families/Newobj.lean)).

## 6. The program

`program` holds what the program declares about its types: `Program` in
[`Codicil/Types/Types.lean`](../Codicil/Types/Types.lean). Five fields have to be there. They are
the names that the program gives five types: `objectName` for System.Object, `arrayName` for
System.Array, `valueName` for System.ValueType, `enumName` for System.Enum, and `listName` for the
generic interface `IList`. The others are tables:

| Field | A row | What it says | Without a row |
|---|---|---|---|
| `extendsAt` | `[name, arguments, type]` | The class of this name, with this list of generic arguments, extends the type | It extends nothing. This is so for System.Object only, so give a row for every other class and delegate that the case mentions, System.ValueType and System.Array included |
| `implementsAt` | `[type, types]` | The interfaces that the type is declared to implement, or to require | It implements none |
| `variance` | `[name, variances]` | The generic parameters of the name, each `"invariant"`, `"covariant"` or `"contravariant"` | It has no generic parameter |
| `constraints` | `[parameter, types]` | The type constraints on a generic parameter | It has none |

The rows give the types already instantiated: the driver does not put arguments in the place of
parameters.

## 7. The facts

The state holds the stack and nothing else, so what the rules need to know besides is given in
`facts` (`Facts` in [`Codicil/Instr.lean`](../Codicil/Instr.lean)). It has twelve fields that are
`true` or `false`, and `sequence`. All thirteen are required, and a missing one is an error of the
input. Write `false` where the fact does not hold.

| Field | What it says when it is `true` |
|---|---|
| `argument0IsUninitThis` | Argument 0 is an uninitialized `this` here |
| `topIsUninitThis` | The value on top of the stack is one |
| `belowIsUninitThis` | The value below the top is one |
| `thirdIsUninitThis` | The third value of the stack is one |
| `argumentIsUninitThis` | Some argument of the call or the `newobj` is one |
| `receiverIsUninitThis` | The `this` pointer of the call is one |
| `receiverIsArgument0` | The `this` pointer of the call is the result of `ldarg.s 0`, `ldarg 0` or `ldarg.0` |
| `implementsInterface` | The type that `constrained.` names is constrained to implement the interface of the method called |
| `nextIsRet` | The next instruction is `ret` |
| `constructorPending` | The method is an object constructor, and on some path to here no constructor of the class or its base class has been called on `this` |
| `inTypeInitializer` | The instruction is in the type initializer of the type that declares the field of `stfld` |
| `inInstanceConstructor` | It is in an instance constructor of that type |

`sequence` gives the instructions before a `newobj` (`Sequence` in
[`Codicil/Families/Newobj.lean`](../Codicil/Families/Newobj.lean)). It is one of these:

- `"other"`: neither of the next two. Write this for every instruction that is not `newobj`.
- `["ldftn", function, branchInside, targetIsArgument0]`: `ldftn` comes just before.
- `["dupLdvirtftn", function, branchInside]`: `dup` and then `ldvirtftn` come just before.

`branchInside` is `true` if a branch goes into the sequence after its first instruction.
`targetIsArgument0` is `true` if the target object is the result of `ldarg.s 0`, `ldarg 0` or
`ldarg.0`, and the body has no `starg.s 0`, `starg 0`, `ldarga.s 0` or `ldarga 0`. `function` is
the method that the token names, with the fields `kind` (a kind of token), `this` (the type of its
`this`, or `null` for a static method), `isVirtual`, `isFinal` and `signature`.

## 8. The instruction

`instr` has two fields. `prefixes` is the list of prefixes, in the order they stand (`Prefix` in
[`Codicil/Slice.lean`](../Codicil/Slice.lean)): `["constrained", token]`, `["no", flags]`,
`"readonly"`, `"tail"`, `["unaligned", alignment]` and `"volatile"`.

`op` is the instruction, decoded: a constructor of `Op` in
[`Codicil/Instr.lean`](../Codicil/Instr.lean). Short and long encodings have the same name, so
`ldloc.0` is `["ldloc", 0]`. Only a branch says which of the two it is, in a form of its own,
since the form limits the offset. The names are:

| Instruction | How it is written |
|---|---|
| `ldarg`, `ldarga`, `starg`, `ldloc`, `ldloca`, `stloc` | `["ldarg", number]`, and so on |
| `ldc.i4`, `ldc.i8` | `["ldcI4", number]`, `["ldcI8", number]` |
| `ldstr`, `box`, `initobj`, `isinst`, `ldflda`, `ldsfld`, `stfld`, `ldobj`, `newarr`, `newobj`, `ldtoken`, `call`, `callvirt` | `["ldstr", token]`, and so on |
| `ldnull`, `dup`, `pop`, `nop`, `add`, `sub`, `mul`, `shl`, `ceq`, `ret`, `throw`, `rethrow`, `endfilter`, `endfinally` | the name as it is: `"add"` |
| `and`, `or`, `xor` | `"bitAnd"`, `"bitOr"`, `"bitXor"` |
| `stelem.ref` | `"stelem"` |
| `conv.i`, `conv.i8`, `conv.u`, `conv.u2`, `conv.u8` | `["conv", "i"]`, and so on |
| `ldind.i1`, `ldind.i2`, `ldind.i4`, `ldind.i8`, `ldind.u1`, `ldind.u2`, `ldind.u4`, `ldind.u8`, `ldind.r4`, `ldind.r8`, `ldind.i`, `ldind.ref` | `["ldind", "i1"]`, and so on |
| `stind.i4`, `stind.i8` | `["stind", "i4"]`, `["stind", "i8"]` |
| `br`, `brfalse`, `brtrue`, `beq`, `bge`, `bgt`, `ble`, `blt`, `leave` | `["br", form, offset]`, and so on. The form is `"long"` or `"short"`, since it limits the offset. The offset counts from the next instruction |
| `bge.un`, `bgt.un`, `ble.un`, `blt.un`, `bne.un` | `["bgeUn", form, offset]`, and so on |
| `switch` | `["switch", [offset, …]]` |

**Any other name is answered with `outside the slice`.** That includes a misspelt name, and an
instruction of the slice that is not written as the table has it, such as one with a prefix inside
the name (`"tail. call"`): the driver cannot tell these from an instruction that the library does
not cover. The one exception is a name whose first word is the assembly name of an
instruction that the slice has, in any of its forms: `"ldc.i4"`, `"ldloc.s"`, `"br.s"`,
`"ldloc.s 0"`, or `"brzero"`, which is another name of `brfalse`. That is an error of the input,
and the message gives the name to write. Words are divided by spaces, and only the first is
compared. Where the first is `constrained.` and two more follow, the third is compared in its
place.

## 9. Types

A type is a constructor of `Ty` in [`Codicil/Types/Types.lean`](../Codicil/Types/Types.lean). The
form is one-to-one with the constructors, and the driver prints types in it too.

| Written | The type |
|---|---|
| `["integer", width, unsigned]` | A built-in integer type. The width is `"w8"`, `"w16"`, `"w32"`, `"w64"` or `"native"`. int32 is `["integer", "w32", false]`, and native unsigned int is `["integer", "native", true]` |
| `"boolean"`, `"character"`, `"f32"`, `"f64"`, `"typedref"` | bool, char, float32, float64 and the typed reference |
| `"floating"` | The type F, which only the stack has |
| `["enumeration", name, width, unsigned]` | An enumeration over an integer type |
| `["boolEnum", name]`, `["charEnum", name]` | An enumeration over bool; over char |
| `["named", kind, name, arguments]` | A declared type, with the list of its generic arguments. The kind is `"classType"`, `"delegate"`, `"iface"` or `"value"`. System.Object is `["named", "classType", 0, []]` if `objectName` is 0 |
| `["param", number]` | A generic parameter |
| `["array", shape, type]` | An array. The shape is `"vector"`, or `["general", n]` for a general array of rank `n + 1` |
| `["unmanaged", type]` | An unmanaged pointer, `T*` |
| `["byref", type]` | A managed pointer, `T&` |
| `["controlled", type]` | A controlled-mutability managed pointer |
| `["boxed", type]` | The boxed form of a type |
| `"null"` | The null type |
| `"void"` | No value, as a return type |
| `["method", convention, receiver, parameters, result]` | The type of a method pointer |

A calling convention is an object (`ConventionKey`): `managed`, `true` or `false`; `genericArity`,
a number; and `varargAfter`, the position where a variable argument list starts, or `null`.

The receiver says how the signature carries `this` (`Receiver`, in the same file):

- `"staticMethod"`: the signature is of a static method, and has no `this`;
- `"included"`: it is of an instance method, and the first of the parameters is the type of `this`;
- `"missing"`: the type of `this` is not known;
- `"explicitVariable"`: it is of a variable whose signature has both HASTHIS and EXPLICITTHIS, the
  marks of a `this` whose type the signature gives explicitly. The standard says that this is not
  supported where two method signatures are compared.

Two identical types of method pointers are compatible by the rule for identical types, whatever
their receivers. Where two method signatures are compared part by part, the comparison holds only
if each has the receiver `"staticMethod"` or `"included"`.

## 10. The answer

This section is about a case that is one instruction. Section 13 has the answers for a whole method.

The output is one JSON document. The same case, reading and fuel give the same bytes, apart from
the commit.

| Field | What it is |
|---|---|
| `answer` | One of the five answers below |
| `succ` | For `accepted`: where control goes, and with what state. `next` is the state on falling through to the next instruction, or `null` if control does not fall through. `jumps` has a row `[address, state]` for each target (`Succ` in [`Codicil/State.lean`](../Codicil/State.lean)) |
| `failed` | For a rejection: every clause that failed, in the order of the checker |
| `restsOn` | For a verdict only: the open or ruled questions that it rests on, by the identifiers of [the findings](generated/by-finding.md). For a rejection, these are the findings that the failed clauses cite. For `accepted`, they are the findings cited by the clauses of the rule under which some other reading could reject something that the working choice accepts; the driver does not work out whether that reading would reject this case. The list can be empty |
| `basis` | For a verdict only: the weakest ground among those questions, such as `a working choice under an open finding`. If `restsOn` is empty, it is `the text` |
| `note` | For a verdict under a reading other than `working` only: see below |
| `judgment` | For `undecided`: the judgment that was not settled |
| `instruction` | For `outside the slice`: the name in the case |
| `kind`, `reading`, `fuel` | The kind of the case, and the reading and the fuel used |
| `commit` | The commit of the library, read from git when the driver runs. Changes that are not committed do not show in it. It is `unknown` where the folder of the library is not the root of a git checkout |

A clause has the identifier it has in [`docs/generated/codicil.json`](generated/codicil.json), and
on the [page of its family](generated/README.md), where its statement and its sources are.

**The answers.**

The first three are verdicts of the checker. The last two are not, and neither is a rejection.

- `accepted`: every clause of the rule holds.
- `invalid`: some clause failed, and at least one that failed is a condition of validity. The
  instruction is not correct CIL here.
- `unverifiable`: some clause failed, and none that failed is a condition of validity.
- `undecided`: the library did not settle a comparison of two types. `judgment` gives the comparison,
  as a constructor of `Fact` in
  [`Codicil/Types/Relations.lean`](../Codicil/Types/Relations.lean). It is one of four:
  `["ver", t, u]` asks whether `t` is verifier-assignable-to `u`, and gives the verification type of
  each of the two; `["assign", t, u]` asks whether `t` is assignable-to `u`; `["sig", t, u]`
  whether `t` is compatible-with `u`; and `["elem", t, u]`, for `stelem.ref`, whether `t` is
  array-element-compatible-with `u`.
- `outside the slice`: the driver does not know the name of the instruction as it is written. The
  library may have no rule for the instruction yet, or the name may be misspelt, or not in the form
  of section 8. The driver cannot tell which: check the name against that section. The driver has checked that the rest of the case is well
  written, with the row of `nextOf` for `pc`, and has judged nothing. It has not looked at the
  operands of the instruction.

**`undecided` is not "no".** In the words of
[`Codicil/Instr/Decide.lean`](../Codicil/Instr/Decide.lean): "The judgment may hold and may not. A
caller must not treat it as a refusal: it says nothing about whether the instruction is accepted.
More fuel may turn it into an answer; for some judgments no fuel does." The comparisons are made
before the conditions of the rule are tested, in a fixed order, and the search stops at the first
that it cannot settle. It can ask for a comparison even where another condition already settles the
verdict. So the answer can be `undecided` for an instruction that the rules would reject for another
reason.

Storing an int32 in an int64 local variable is `unverifiable`: the procedure shows that an int32 is not
verifier-assignable-to an int64. It shows the same, under every reading, for any two numeric types that are
not related, and for a class and a type that its rows do not lead to (section 13 gives the limits of that).
For two managed pointers, such as an int32& and an int64&, it shows this under the reading `working`
only. The procedure is not complete. These stay `undecided` for verifier-assignable-to, whatever the
fuel:

- two instances of an interface with a covariant parameter, where the argument of the first is not
  compatible with that of the second and no row of `implementsAt` leads from the first to the second;
- an array and an interface that no rule relates to it;
- two arrays that are not related. In a whole method the merge can settle these, where the rows meet
  the conditions of section 13 and the fuel is enough to compare the element types; the rules of the
  instructions cannot.

These are examples and not a full list.

**Under another reading** the verdict, the failed clauses and the successors are those of that
reading. The driver does not run the case again under the working reading, and does not say whether
the two agree. `restsOn` and `basis` are found from this run's outcome, but in the records of the
findings, and those records describe the working choices: which questions are open, and what each
other reading would change compared with the working choice. `note` says so in the output.

**The exit code** tells the answers apart:

| Code | Meaning |
|---|---|
| 0 | `accepted` |
| 10 | `invalid` |
| 11 | `unverifiable` |
| 12 | `undecided` |
| 13 | `outside the slice` |
| 30 to 34 | The answers for a whole method: section 13 |
| 20 | An error of the input: the file is not a case |
| 21 | An error of use: an option that does not exist, a file that cannot be read |
| any other | The driver did not run to its end, for example because the library did not build. There is no answer |

An error has no `answer`. Its output has the field `error`, which is `"input"` or `"use"`, a
`message`, the `commit`, and for an error of the input the `path` of the place in the case, such
as `method.args[1]`. Positions in an array count from 0, so the first argument of a constructor is
at 1. An empty path is the whole document. The driver stops at the first error.

## 11. What it does not do

- It parses no assembly code and no file format of the CLI, and it reads no assembly. You decode
  the instruction and look up its tokens.
- **It infers nothing.** It does not compute any of the facts of section 7 from the instruction, or a
  table from another table. In a whole method the library computes most of these facts itself, and
  section 13 says which are still given. If `typeOf` says what a token names and `names` has no row for it, `ldtoken` is
  told that the token names nothing.
- **It does not check that the inputs agree** with each other, that the program's declarations
  are well formed, that a type may occur where it stands, or that an operand fits its encoding.
  The exception is what a rule of the library tests itself: the rule for a short branch, for
  one, tests that its offset fits the short form. A case with inconsistent inputs gets the answer
  that the rules give for those inputs.
- With a case that is one instruction, it checks that instruction and no more. Whether a method is
  verifiable is a judgment on the whole method.
- With a case that is a whole method, it follows the method in one order. It does not show that the
  method is accepted in every order, and it gives no verdict `invalid` or `unverifiable`: the library
  states none of a whole method. A method with an instruction outside the slice is not followed.

## 12. A worked case

`ldloc.0` loads a local variable of type int32, in a method whose header does not have the
`localsinit` flag. This is [`tests/check/worked.json`](../tests/check/worked.json), in full. The
tables that the instruction does not read are left out.

```json
{
  "kind": "instruction",
  "about": "ldloc.0, in a method whose header does not have the localsinit flag",
  "method": {
    "program": {
      "objectName": 0,
      "arrayName": 1,
      "valueName": 2,
      "enumName": 3,
      "listName": 4
    },
    "stringName": 30,
    "handles": {
      "method": ["named", "value", 20, []],
      "type": ["named", "value", 21, []],
      "field": ["named", "value", 22, []]
    },
    "args": [],
    "locals": [["integer", "w32", false]],
    "localsInit": false,
    "returns": "void",
    "returnsByrefLike": false,
    "writesArgument0": false,
    "code": {"starts": [0, 1], "size": 2},
    "table": [],
    "interior": [],
    "nextOf": [[0, 1]]
  },
  "facts": {
    "argument0IsUninitThis": false,
    "topIsUninitThis": false,
    "belowIsUninitThis": false,
    "thirdIsUninitThis": false,
    "argumentIsUninitThis": false,
    "receiverIsUninitThis": false,
    "receiverIsArgument0": false,
    "implementsInterface": false,
    "nextIsRet": false,
    "constructorPending": false,
    "inTypeInitializer": false,
    "inInstanceConstructor": false,
    "sequence": "other"
  },
  "pc": 0,
  "instr": {"prefixes": [], "op": ["ldloc", 0]},
  "state": {"stack": []}
}
```

`scripts/check.sh tests/check/worked.json` prints this, with the commit of your checkout, and exits
with code 11:

```json
{
  "answer": "unverifiable",
  "failed": ["ldloc.init"],
  "restsOn": ["F-006", "F-114", "F-301"],
  "basis": "a working choice under an open finding",
  "kind": "instruction",
  "reading": "working",
  "fuel": 40,
  "commit": "…"
}
```

The one clause that failed is `ldloc.init`. The page of [`ldloc`](generated/rules/ldloc.md)
states it, with its sources. The rejection rests on three findings. With `"localsInit": true` the
answer is `accepted`, and `succ` is
`{"next": {"stack": [["integer", "w32", false]]}, "jumps": []}`.

To write a case of your own, start from the case in [`tests/check/`](../tests/check/cases.txt)
that is nearest to it. That folder has at least one case for each kind of answer, each prefix and
each error. The names of the cases that are whole methods begin with `method-`.

## 13. A case that is a whole method

The driver builds the input of `Codicil.Method.Joined.solve`
([`Codicil/Method/Joined.lean`](../Codicil/Method/Joined.lean)) from the case, runs the library's
solver on it, and prints what it gave. The solver starts at the entry of the method and follows it
from instruction to instruction. It keeps for each address a *frame*: the stack before the
instruction, and what the library keeps of `this`. The rule of each instruction is asked at its
frame. Where two paths meet, the frame that arrives is merged with the one that is kept. The case is
written by the five rules of section 3, and types, tokens and instructions as in sections 5 to 9.

### Its fields

They are those of `Input` in that file, name for name.

| Field | What it is | Left out |
|---|---|---|
| `kind` | `"method"` | |
| `about` | A note of your own, as in section 4 | It may be left out |
| `method` | As in section 5, but for the three points below | |
| `instrs` | A table with rows `[address, instruction]`. An instruction is an object with `prefixes` and `op`, as in section 8 | No row: no instruction is given at that address. If an instruction begins there by `code.starts`, the method is rejected. It is not an error of the input |
| `declared` | What is given of the method's own declaration: an object with `hasThis`, `instanceConstructor` and `declaredByValueType`, each `true` or `false` (`Declared` in [`Tracked.lean`](../Codicil/Method/Tracked.lean)) | |
| `maxStack` | The maximum depth of the stack that the method header declares | |
| `standing` | A table with rows `[token, standing]`: how the method that a token names stands to the method that is checked. It is `"constructorOfBase"`, an instance constructor of the base class; `["constructorOfOwn", itself]`, one of the same class, where `itself` says whether it is this very method; or `"other"` | `"other"`: it is no such constructor |
| `implementsInterface` | A table with rows `[address, true or false]`, for the instruction at the address. It says what the fact of that name says in section 7 | `false` |
| `inTypeInitializer` | The same, for the fact of that name | `false` |
| `inInstanceConstructor` | The same, for the fact of that name | `false` |

**The defaults of the last four are statements about your method.** Without a row in `standing`, a
constructor that calls the constructor of its base class is judged as one that calls none. Without
the rows of `inInstanceConstructor`, a store to an init-only field is judged as one outside every
constructor.

`method` is different in three points:

- `nextOf` needs a row for every address of `code.starts`. A missing one is an error of the input.
- `writesArgument0` may be left out. The library computes it from the instructions. What the case has
  there is not looked at.
- `interior` may be left out too, and is not looked at. The library takes it as empty, since no
  instruction of the slice loads a function. For the same reason it takes no `newobj` as part of a
  sequence that creates a delegate. So `newobj` of the constructor of a delegate type is always
  refused, and `invokeOf` needs no row.

There is no `facts`. The library computes the facts about `this`, and whether the next instruction is
`ret`. The three tables at the end of the list above give the others.

**Nothing checks that the parts agree.** They are expected to. A token has a constructor's standing
in `standing` exactly where its row of `calleeOf` has `isChainConstructor` as `true`. `declared` says
what `args` and `inInstanceConstructor` say: whether there is a `this`, and whether the method is an
instance constructor.

### Two inputs that the driver makes

**The bound on the base classes.** The merge of two types follows chains of direct base classes, and
the library asks for a measure that shows that every such chain ends (`Height`). The driver finds one
from the rows of `extendsAt`. Lean has checked the proof that it is one, and the proof that where the
driver finds none, there is none ([`Tools/Height.lean`](../Tools/Height.lean)). So the driver finds
none exactly where some chain does not end. A chain that does not end comes back to a type that it
has passed, since the rows are finitely many. The case is then an error of the input, with the path
`method.program.extendsAt`. Three things to know:

- Every row counts, whether or not the method uses its type.
- A class or a delegate that no row covers ends its chain. That is no error.
- Some types have a direct base class without a row. That of an array is System.Array, and that of an
  interface is System.Object. That of a boxed enumeration is System.Enum, and that of any other boxed
  value type is System.ValueType, but for a boxed typed reference, which has none. So a row by which
  System.Object extends an interface makes a chain that does not end. Every other type ends its chain,
  a boxed generic parameter included.

**The test for the merge.** The merge asks whether one type is verifier-assignable-to another. That is a
comparison of the verification types of the two. The driver answers with one of two procedures of the
library ([`Codicil/Types/Decide/Apart.lean`](../Codicil/Types/Decide/Apart.lean)),
at the fuel of `--fuel`, and **always under the working choices**, whatever `--reading` says: both the
verification types and the comparison are those of the working choices. The rules of the instructions decide under the reading that you
choose. So with another reading the rules and the merge do not read the relation alike, and `note` says
so in the output.

Which of the two it is depends on the rows of the case's `program`. The stronger one, `verifierMore`, is
asked where they meet three conditions:

- every type in `extendsAt` is a class, a delegate or an interface;
- every type in the lists of `implementsAt` is an interface;
- no type in the lists of `constraints` is an array or the null type.

Lean has checked the proof that the "no" of this procedure is right for a program with such rows
([`Tools/Rows.lean`](../Tools/Rows.lean)). Every row counts, whether or not the method uses its type.
Rows that break a condition are no error of the input. The driver then asks the weaker one,
`verifierApart`, whose "no" is right for every program. It is the procedure that the rules of the
instructions ask (section 10), under the working choices. It settles less, so the answer may be `undecided`
where other rows would give a verdict. The output does not say which of the two was asked.

Neither procedure settles every comparison, and the merge knows only yes and no. The driver must
not make a "no" of "not settled". So before each arrival at an address where a frame is kept, it asks
the procedure for each comparison that the merge would make, and for no other. It asks in the order of
the merge: slot by slot from the top of the stack, first whether the type that arrives is assignable to
the one that is kept, and, if not, the other way round. It stops at the first that is not settled, and
the answer is `undecided`. It asks even where the arrival would be refused for another reason, such as
two stacks of different depths, since the merge is computed there too. The check of the frames kept,
at the end, asks in the same way. A comparison that is not settled there is a fault with a `judgment`,
and the answer is `not finished`.

Examples of what is shown and what is not. The direction matters: each line is about whether the first
type is assignable to the second.

- Both procedures show that an int32 is not assignable to an int64, and that a managed pointer to an
  int32 is not assignable to a managed pointer to an int64. Both show that a class is not assignable to
  the null type, or to a class that its rows do not lead to. For that, the types that the rows of
  `extendsAt` and `implementsAt` lead to from the class must be finitely many, all of them classes, value
  types, interfaces or delegates; the fuel must reach them all; and no interface or delegate among them
  may have a covariant or contravariant parameter.
- Only the stronger one shows these, in the program of the checked examples
  ([`Codicil/Types/Decide/Apart/Examples.lean`](../Codicil/Types/Decide/Apart/Examples.lean)): that a
  class which implements an interface with a covariant parameter is not assignable to the null type, to
  a class that is not among its base classes, or to an array; that an array is not assignable to the
  null type, or to a class other than System.Array and its base classes; that an array is not assignable to an array of another shape, or to one
  of its own shape where its element type is shown not to be compatible with the other's; and that the
  null type is not assignable to an int32, a managed pointer or a boxed type.
- Neither shows that an instance of an interface with a covariant parameter is not assignable to another
  instance of it, where the arguments are not compatible and no row leads from the one to the other; that a class which implements such an
  interface is not assignable to an interface that it does not implement; that an array is not
  assignable to an interface; or that a boxed generic parameter which is constrained to an unmanaged
  pointer type is not assignable to a type that is no array.

These are examples and not a full list. More fuel does not help with the pairs of the last line: the
tests do not apply to them, and the search of a universe never answers "no" for this relation. Whether a
method is `undecided` can depend on which path reaches the meeting first.

The rules of the instructions ask the weaker procedure, whatever the rows are, and under the reading that you
choose. So storing an int32 in an int64 local variable is refused in a whole method too, and the method is
`rejected`. What only the stronger one shows stays `undecided` in a rule: storing an array of int32 in a
local variable that is an array of int64 is an example, although the merge of the two is settled where
the rows meet the three conditions and the fuel is the default. Under a
reading other than `working` the rules do not ask the test for managed pointers.

In every run in which no such question stopped the driver, it also runs the library's own solver on
the same input, and compares the two answers. If they differ, it prints no answer, and the exit code
is 1.

### The visits

A *visit* is one look at an instruction with the frame that is kept for it. An instruction whose frame
changes is put down for another visit. The number of visits is bounded, by `--visits N`. The default is
100 for each address of `code.starts`, and at least 100. 0 is allowed. Running out gives the answer
`not finished`, with `"visits"` as its `why` and the addresses left to visit in `todo`.

The library proves that following a method ends, within a number of visits that it computes from the
method, where the test for the merge is right for every two types and no class or delegate is declared
to extend a managed pointer of either kind
([`Codicil/Method/Joined/Ends.lean`](../Codicil/Method/Joined/Ends.lean)). That is no
promise about a run of the driver. The driver's test is proved sound where it answers, and is not
proved right for every two types. The driver does not compute that number, and does not check the
condition on the program. So `--visits` remains a bound that a run can reach.

### The answers

| `answer` | Exit code | When | Also printed |
|---|---|---|---|
| `certified` | 30 | The solver came to an end, and the library's checker found no fault in the frames kept | `kept`, `visited` |
| `rejected` | 31 | An operand names an address below 0; or an instruction breaks a condition that reads no frame; or following was stopped by a refusal | `why`, and what goes with it; `restsOn` and `basis` |
| `undecided` | 32 | Following was stopped at a comparison of types that is not settled, in the rule of an instruction or at an arrival | `judgment`, as in section 10, and `where` |
| `not finished` | 33 | The visits ran out; or the checker found faults in the frames kept | `why`, and `todo` or `faults` |
| `outside the slice` | 34 | An instruction of `instrs` has a name that the driver does not know, as in section 8. It is the first in the order of the rows | `address` and `instruction`, the name |

Every answer also has `kind`, `reading`, `fuel`, `visits` (the bound) and `commit`. The errors, and
their exit codes 20 and 21, are those of section 10. An error elsewhere in the case comes before
`outside the slice`.

Under a reading other than `working` there is a `note`, except for `outside the slice`. It says that
the merge reads the relation under the working choices, and, where there is `restsOn`, what the `note`
of section 10 says.

**What each answer is worth.**

- **`certified` is not "accepted".** The driver followed the method in one order of the visits, and
  what it kept is a certificate (`solve_certified`): every instruction reached is accepted at its
  frame, and every arrival leaves the frame kept as it is. That the method is accepted in every order
  (`Accepted`) is more, and the driver does not show it. It prints no `restsOn` and no `basis`: the
  library does not list what this answer rests on. That is not to say that it rests on the text alone.
- **`rejected` is a rejection,** although only one order was followed: a method that is stopped by a
  refusal in some order is rejected (`Rejected`, and `solve_stopped`). It does not say `invalid` or
  `unverifiable`. The library states no such verdict of a whole method, and each clause has only its
  own.
- **`undecided` and `not finished` are no verdict.** The method may be accepted and it may be rejected.

**The fields.**

- `kept` has a row `[address, frame]` for each address that was reached, in the order of the
  addresses. `visited` is the number of visits made.
- A frame has `stack`, the types with the top first; `owed`, which says whether a constructor is still
  owed, that is, whether on some path no call has counted as one of a constructor on `this`; and `marks`, one for each item of
  the stack, the top first. A mark has `direct`, the item is the result of `ldarg 0` on every path, and
  `raw`, the item is an uninitialized `this` on some path (`Mark` in
  [`Marks.lean`](../Codicil/Method/Marks.lean)).
- `why` says for `rejected` which of three it is:
  - `"below zero"`, with `addresses`, those of the instructions that name an address below 0. Nothing
    else was looked at. No clause is tested here, so there is no `restsOn` and no `basis`. The
    condition that such an instruction breaks is that of the clause `method-flow.targetsBegin`.
  - `"lexical"`, with `faults`: for each instruction with a fault, its `address`, and `failed` or, where
    no instruction is given there, `noInstruction`. The method was not followed.
  - `"stopped"`, with `where` and `failed`.
- `where` has `at`, which is `"entry"`, `"instruction"` or `"arrival"`. For an instruction it has its
  `address`. For an arrival it has the `address` at which control arrives; `from`, which is `"entry"` or
  `["instruction", address]`; `arriving`, the frame that arrives; and `kept`, the frame kept there, or
  `null`.
- `failed` lists the clauses that failed. Each is an object with its identifier `id`, its `kind` and,
  for a condition, its `verdict`, as in [`docs/generated/codicil.json`](generated/codicil.json). A
  clause of the judgment on control flow has an identifier that begins with `method-flow.`. The others
  are those of section 10.
- `restsOn` and `basis` are found from the findings that the failed clauses cite, as in section 10.
  Where no clause failed, they are left out.
- `why` says for `not finished` which of two it is: `"visits"`, with `todo`, the addresses that were
  left to visit; or `"checker"`, with `faults`. Each fault has the kind of the fault as `fault`
  (`Fault` in [`Follow.lean`](../Codicil/Method/Follow.lean)), its place, written as in `where`, and what
  goes with it.

## 14. A worked method case

The usual constructor of a class that extends System.Object: `ldarg.0`, `call` of the constructor of
System.Object, `ret`. This is [`tests/check/method-worked.json`](../tests/check/method-worked.json), in
full.

```json
{
  "kind": "method",
  "about": "The usual constructor: ldarg.0, call of the constructor of System.Object, ret",
  "method": {
    "program": {
      "objectName": 0,
      "arrayName": 1,
      "valueName": 2,
      "enumName": 3,
      "listName": 4,
      "extendsAt": [[5, [], ["named", "classType", 0, []]]]
    },
    "stringName": 30,
    "handles": {
      "method": ["named", "value", 20, []],
      "type": ["named", "value", 21, []],
      "field": ["named", "value", 22, []]
    },
    "args": [["named", "classType", 5, []]],
    "locals": [],
    "localsInit": true,
    "returns": "void",
    "returnsByrefLike": false,
    "code": {"starts": [0, 1, 6], "size": 7},
    "table": [],
    "nextOf": [[0, 1], [1, 6], [6, 7]],
    "kindOf": [[1, "methodRef"]],
    "calleeOf": [
      [
        1,
        {
          "owner": ["named", "classType", 0, []],
          "takesThis": true,
          "params": [],
          "ret": "void",
          "isChainConstructor": true
        }
      ]
    ]
  },
  "instrs": [
    [0, {"prefixes": [], "op": ["ldarg", 0]}],
    [1, {"prefixes": [], "op": ["call", 1]}],
    [6, {"prefixes": [], "op": "ret"}]
  ],
  "declared": {"hasThis": true, "instanceConstructor": true, "declaredByValueType": false},
  "maxStack": 8,
  "standing": [[1, "constructorOfBase"]],
  "inInstanceConstructor": [[0, true], [1, true], [6, true]]
}
```

`scripts/check.sh tests/check/method-worked.json` prints this, with the commit of your checkout, and
exits with code 30:

```json
{
  "answer": "certified",
  "kept": [[0, {"stack": [], "owed": true, "marks": []}],
   [1,
    {"stack": [["named", "classType", 5, []]],
     "owed": true,
     "marks": [{"raw": true, "direct": true}]}],
   [6, {"stack": [], "owed": false, "marks": []}]],
  "visited": 3,
  "kind": "method",
  "reading": "working",
  "fuel": 40,
  "visits": 300,
  "commit": "…"
}
```

Before the call, at address 1, a constructor is owed, and the item on the stack is an uninitialized
`this`. Before the `ret`, at address 6, none is owed. Without the row of `standing` the answer is
`rejected`, by the clause `ret.constructed` at address 6.
