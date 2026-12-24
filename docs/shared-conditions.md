<p>
  <a href="../README.md">
    <picture>
      <source media="(prefers-color-scheme: dark)" srcset="../assets/logo/codicil-lockup-horizontal-dark.svg">
      <img src="../assets/logo/codicil-lockup-horizontal.svg" alt="Codicil" width="248">
    </picture>
  </a>
</p>

# Conditions that instructions share, and what a verifier must know

> **TL;DR:** This page is a plan, not part of the specification. It lists the
> conditions of the standard that many instructions share, and says where the library
> will state each. It then lists what a verifier must know besides the types on the
> stack. At most three things other than the stack have to be tracked as a method is
> followed, and one of them has to be tracked only by a verifier that analyses which
> locals have been assigned. The state in the library today holds only the stack.

## 1. What this page is for

A rule in this library belongs to one family of instructions, and states each of its
conditions as a named *clause*. Some conditions of the standard are not about one
family. A few bear on every instruction; others bear on every call, every branch, or
every access to a local variable. The [rule format](rule-format.md) lets several rules
use the same named group of clauses, so that such a condition is written once. This
page lists those conditions and says where each will live.

A rule also reads a *state*. The state in the library today holds the stack and
nothing else, and [`Codicil/State.lean`](../Codicil/State.lean) marks it as a
placeholder. Section 3 lists what the standard requires a verifier to know besides the
stack.

The project's lead (see [how the work is done](process.md)) drew up the lists to plan
the work, from ECMA-335 and from the augments document, the .NET runtime project's
addendum to ECMA-335. Each quotation was checked by script against the text of the
standard. The lists may be incomplete, and where they say what a passage means they are
one reader's
reading. A condition becomes part of the specification only when a rule or a shared
group states it as a clause, with its source. No rule cites this page, and the authors
of the rules are not given it.

The column **The text's word** gives the standard's own word for the requirement or
for a failure of it: *invalid*, *not verifiable*, or only *shall* or *cannot*. Where
the text says only *shall*, it leaves open whether a failure makes the code invalid or
only unverifiable. When the clause is written, that question will be recorded as a
*finding*: a place where the sources are silent, ambiguous or in conflict.

## 2. Conditions on every instruction, or on a class of instructions

### 2.1 Checked at each instruction

Each of these can be checked at one instruction, from the state before it and from
what is fixed for the method.

| Condition | Where the standard states it | The text's word | Where it will live |
|---|---|---|---|
| The stack holds at least as many items as the instruction takes, and those items have types it accepts. | §III.1.8: "top items on the stack correspond to the types shown in the stack transition diagram" | "Correct CIL generation always requires" it | In each family's own clauses, as now. |
| The stack never holds more items than the method declares. | §III.1.7.4: "is invalid (hence also unverifiable)" | invalid | The limit applies at each instruction. The judgment on the flow of control and the stack states it, as already decided ([rule format](rule-format.md), section 14): the depth is checked at every arrival, those at filters and handlers included (clause `maxStack`; finding F-321 asks what the limit is compared with). |
| The instruction's operand types are a combination that a table of §III.1.5 admits for that instruction: the cell is not marked with a cross and, if it lists instructions, lists this one. The library also admits an instruction that a footnote of the cell allows, by the maintainer's ruling on finding F-134 (R-003). An admitted combination whose cell is shaded is not verifiable. | §III.1.5: "indicate an invalid CIL instruction"; "instruction that is not verifiable."; "Boxes with a list of instructions are valid only for those" instructions | invalid for a cross; valid only for the instructions a cell lists; not verifiable for shading | In `Codicil/Tables/`, one table for each of Tables III.2 to III.8. `Codicil/Tables/Numeric.lean` holds five of them, each for every instruction it covers: Tables III.2, III.4, III.5, III.6 and III.8. Tables III.3 and III.7 are not transcribed yet. |
| Where a rule requires a reference type, a value of the null type is also accepted. | §III.1.8.1.2.1: "reference type, then a value of null type is also permitted." | a relaxation, not a failure | In the shared type relations, so that no rule states it separately. |
| A controlled-mutability managed pointer is used only in the ways the standard lists. | §III.1.8.1.2.2: "All other operations (including stobj, stind.*, initobj, and mkrefany) are invalid."; §III.2.3: "must obey the verifier rules given in (2) of" that subclause | invalid. §III.2.3 calls the list verifier rules. §III.1.8 says that verification tests the requirements for correct CIL as well, so that name gives no other verdict. | In the verification types and their relations; and a clause in each rule that takes a managed pointer. |
| A local variable is used with one type. | §I.12.3.2: "a particular slot shall be used in a type consistent way" | shall | In a group of clauses shared by the rules that read or write a local. |
| In a constructor, an uninitialised `this` is used only to load and store fields. The constructor does not return unless a constructor for the base class, or a different constructor of the object's class, has been called. | §III.1.8.1.4: "No operations can be performed on an uninitialized this except for storing into and"; "An object constructor shall not return unless a constructor for the base class or a different"; "shall treat the this pointer as uninitialized unless the base class constructor has been" called | a rule of "the verification algorithm"; shall for the return. The sentence on returning names two constructors and the sentence on when `this` is uninitialised names one; both authors of the judgment `method-marks` read one set of calls for both (finding F-332). | In clauses of each rule that takes `this`, and of `ret`; the group of shared clauses that was planned is not written. They read what the judgment `method-marks` keeps along the paths of a method (section 3). |
| The arguments of a call are verifier-assignable-to the parameter types. A call to a method that returns a managed pointer is not verifiable. | §III.1.6: "In Verified CLI the validity of implicit argument coercion"; §III.1.8.1.2.1: "calls upon such methods are not" verifiable | not verifiable. For the arguments, a second clause makes a type that is not correct invalid (finding F-001). | In `Codicil/Groups/Calls.lean`, as now. Findings F-001 and F-023 are about these two conditions. |
| No arithmetic on pointers, and no reading of memory through an unmanaged pointer. | §III.1.1.5: "None of these operations is allowed in verifiable code.", said of the arithmetic on pointers that the section lists; §III.1.1.5.1: "Verifiable code cannot use unmanaged pointers to reference memory." | not verifiable | In the tables, where the cell is shaded, and in the rules that dereference a pointer. |
| A managed pointer is not stored in a static variable or an array element, nor in a field other than an instance field of a byref-like type. | §III.1.1.5.2: "Managed pointers cannot be stored in static variables, array elements, or fields of" objects or value types. The augments document, "Ref Fields", amends §I.8.2.1.1 to allow managed pointer types for "instance fields of byref-like types"; it does not reword the sentence of §III.1.1.5.2. | cannot. The amended §I.8.2.1.1 and the sentence of §III.1.1.5.2 disagree about such fields. Finding F-158 records that for `stfld`; the working choice is that a field which may have such a type may be stored to. | In the type definitions, and in the rules of the instructions that store. |
| A prefix is followed by an instruction it may precede. | §III.2: "It is not valid CIL to have a prefix without" | not valid | In `Codicil/Groups/Prefixes.lean`, as now. |
| The target of a branch is the first byte of an instruction of the method, and is not the instruction that follows a prefix. | §III.1.7.2: "stream defines the only valid instruction targets."; §III.1.7.6: "The target of all branch instruction shall be a valid branch target"; §III.2: "It is not valid CIL to branch to the instruction following the" | shall; not valid for the prefix | In a clause of every rule that has a target: `target`, or `targets` for `switch`. Each reads one shared definition, `ValidTarget` in `Codicil/Families/Branches.lean`. An instruction with prefixes begins at the first of them, so the second part follows from the first. |
| The source and each target of an instruction obey the rules for the protected blocks, filters and handlers that enclose them. | §I.12.4.2.8.2: "For the source and each target of an instruction, consider each protected block, filter, or handler"; "then the instruction is valid with respect" to exception handling | valid, so a failure is invalid | In a group of clauses applied to every instruction. The standard gives the rules by kind of instruction: `rethrow`, `ret`, `jmp`, `endfilter`, `endfinally`, the branches, `leave`, and "throw (and all CIL instructions not listed below)". Each instruction named there but `jmp` has a rule. Its clauses read the shared definitions of `Codicil/Exceptions/Flow.lean`; for `throw`, which has no restriction, a clause records that. |

### 2.2 Checked on a whole method

These need something about the method as a whole: its header, every path through it,
every branch target, or the exception table. They belong to the charter's second layer, the
judgments on a whole method. The first of those judgments, on the flow of control and the
evaluation stack, is written ([its page](generated/judgments/method-flow.md)), and the rows
below name its clauses. It states what is asked at each place of a method. How a method is
followed with it from its entry is stated in
[`Codicil/Method/Whole.lean`](../Codicil/Method/Whole.lean), which takes what the rule of
each instruction gives as something supplied.
[`Codicil/Method/Joined.lean`](../Codicil/Method/Joined.lean) supplies it from
the rules of section 2.1, and so follows a method of real instructions.

| Condition | Where the standard states it | The text's word |
|---|---|---|
| A verifiable method has the localsinit bit set in its header. | §III.1.8.1.1: "verifiable methods shall have the localsinit bit set" | shall, of verifiable methods. The condition is on the method, whether or not the method uses a local. `ldloc` and `ldloca` state it today, at each load, under finding F-006; section 3.1 gives the optional analysis that bears on it. Whether a proof of assignment may take the place of the bit is question S of [the batch `ldloc`](differences/ldloc.md). The judgment states the condition for the method (clause `localsInit`), and finding F-309 asks which methods it binds: a tiny header has no flags, so under the working choice no method with a tiny header is verifiable. |
| Every reachable instruction has a valid stack state. | §III.1.8.1.1: "ensure that a valid stack state exists for every reachable CIL instruction" | the verification algorithm ends "Unsuccessfully" otherwise. The judgment gives the arrivals that each instruction causes and says what is kept where control arrives. Which instructions are reached is said by following the method with them, which `Codicil/Method/Whole.lean` states (findings F-327 and F-328); `Codicil/Method/Joined.lean` follows a method so with the rule for each instruction. |
| Where paths meet, the stack states merge. | §III.1.8.1.3: "The merge shall be computed by comparing the number of slots in each stack state."; §I.12.3.2.1: "shall be identical for all possible control flow paths." | shall. The two passages differ: one merges types, the other asks that they be identical. The judgment states both, under finding F-324: the same depth and the same kinds of value, or the method is invalid (clauses `sameDepth` and `sameKinds`), and the merge, or it is unverifiable (clause `merge`). |
| At the instruction that follows an unconditional transfer of control, the stack is empty unless an earlier branch has that instruction as its target. | §III.1.7.5: "the CLI demands that the evaluation stack at X be empty"; §I.12.4: "The stack shall be non-empty at such an instruction only if at some" | invalid in §III.1.7.5. The augments document deletes a section that it names "II.1.7.5 Backward branch constraints", which the project reads as §III.1.7.5 (finding F-014), and it does not mention §I.12.4. The sentence of §I.12.4 lists the unconditional transfers as "(br, br.s, ret, jmp, throw, endfilter, endfault, or endfinally)"; it names neither `rethrow` nor `leave`, which the note in §I.12.4.2.8.1 lists among the instructions that do not fall through. The judgment states the sentence of §I.12.4 (clause `emptyAfterTransfer`). Finding F-219 asks whether the deletion covers it, F-323 what its list means, and F-322 whether it binds the first instruction of a filter or a handler; the working choice is that it does not. |
| No branch has its target inside a sequence that constructs a delegate, other than at the start of the sequence. | §III.1.8.1.5: "The verification algorithm shall fail if a branch target is within these instruction sequences (other than at the start of the sequence)." | verification fails. The rule for `newobj` states this already, and takes as input whether a branch has such a target. The rules for the branches, `switch` and `leave` state it from the other end, and take as input which addresses lie within such a sequence. |
| Control does not fall through into a filter or a handler. It does not fall through out of a protected block, a filter or a handler. It falls through into a protected block only with an empty stack. | §I.12.4.2.8.1: "is not valid for control to fall through into such blocks"; "Exit from protected blocks, filters, or handlers cannot be accomplished via fall through."; "Entry to protected blocks can be accomplished by fall-through, at which time the evaluation" stack shall be empty | not valid; cannot; shall. The judgment states the first two at every instruction, whether or not a path reaches it (clauses `noFallIntoHandler` and `noFallOutOfBlock`; finding F-310), and the third where control falls through (clause `fallsIntoTryEmpty`). |
| Control enters a catch handler or a finally clause only through the exception mechanism. | §I.12.4: "Control transfer is never permitted to enter a catch handler or finally clause" | never permitted. The sentence names a catch handler and a finally clause only; the rules of §I.12.4.2.8 cover fault handlers, filters and filtered handlers as well. In the judgment a filter or a handler is reached only by the arrivals that the exception mechanism makes (clauses `throughExceptions`, `fromEndfilter` and `fromLeave`), and none holds the first instruction of the method (clause `noHandlerAtStart`). |
| Control does not run off the end of the method. | §I.12.4: "Control is not permitted to simply “fall through” the end of a method." | not permitted. The next sentence says "All paths shall terminate with one of these instructions: ret, throw, jmp, or (tail. followed by call, calli, or callvirt)." That list does not name `rethrow`. Finding F-222 records the question. The judgment states the first sentence at every instruction (clause `insideMethod`) and the second where control goes nowhere (clause `pathEnds`; finding F-312 asks whether the list is complete). |
| The exception table is well formed: each region begins and ends on an instruction boundary; the regions of one entry do not overlap; any two entries are nested, disjoint or mutually protecting; where entries nest, the enclosing region is not a filter; entries that mutually protect have only catch handlers or filtered handlers; and the entry for a nested try block comes before the entry for a try block that encloses it. | §III.1.7.3: "It is invalid for a protected"; §I.12.4.2.7: "Each region must begin and end on an instruction boundary."; "No two regions (protected block, filter, handler region) of a single exception entry may overlap"; "For every pair of exception entries in an exception set, one of the following must be true:"; "the enclosing region shall not be a filter"; "all handlers shall be either catch handlers or filtered" handlers; §I.12.4.2.5: "the most deeply nested try blocks shall come before the try blocks" that enclose them | invalid for where a region ends; shall or must for the rest. This row may not be the whole of what the standard asks of the table. The shared definitions of `Codicil/Exceptions/WellFormed.lean` state these conditions, and the judgment has a clause for each, in its tree `method`. |
| In a module that opts in to the restrictions with a version value of 11 or above, `this` of an instance method of a value type does not escape the method, except in the cases the augments document lists. | The augments document, §III.1.7.7, "based on the version value specified in the attribute", and §III.1.7.7.1, headed "(Version 11 and above)": "Valid IL shall ensure that the `this` argument of an instance method on a value type does not escape the method unless at least one of the following conditions holds:" | not valid. It is outside the first slice, the first group of instructions to be covered. |

### 2.3 Conditions on the input

The checker is given decoded instructions (the [charter](../CHARTER.md), section 2).
The first two conditions below are therefore met before it starts. The library will
list them as what the input is taken to satisfy, each with its source, so that a
comparison with an implementation can tell a rejection by a decoder from a rejection
by a verifier. The third row is about the method's header, not its instructions: it
gives, for a method with a tiny header, the limit on the depth of the stack that a
condition of section 2.1 reads. The fourth and the fifth are about the declarations of types
that the shared definitions read. The library takes what they say as given and does not
check it.

The next four rows come from the rules for the loads and stores. The bound on an argument
index is met before the checker starts, like the first two conditions. The other three
are about inputs that those rules are given and do not check. The last row is an open
question, not a condition.

| Condition | Where the standard states it | The text's word |
|---|---|---|
| The code of a method is a sequence of whole instructions. | §III.1.7.1: "It is invalid for the instruction block (as" | invalid |
| No instruction uses an experimental opcode. | §III.1.2.1: "method renders the method invalid and hence unverifiable." | invalid |
| A method with a tiny header uses at most 8 stack entries. | §II.25.4.2: "The operand stack shall be no bigger than 8 entries" | shall. For such a method, 8 is the limit on the depth of the stack in section 2.1. |
| The base class and the interfaces of an instantiated generic type are given with the generic arguments already substituted for the parameters of its declaration. | §I.8.7, the definitions of the direct base class (rule 3) and of the interfaces directly implemented (rule 1): "replaced by the corresponding T1,...,Tn" | a definition, not a requirement. `Program.extendsAt` and `Program.implementsAt` in `Codicil/Types/Types.lean` hold the substituted types; the library does not carry out or check the substitution. |
| A generic type that declares a covariant or contravariant parameter is an interface or a delegate type, and its declaration is valid in the sense of §II.9.7. | §II.9.7: "is valid if G is an interface or delegate type, and each of the following holds"; the augments document, under "Static Interface Methods", amends the list that follows | a definition of "valid". `Program.variance` in `Codicil/Types/Types.lean` holds the declared variance of each parameter; the library does not check that the declaration is valid. |
| An argument index is at most 65535, which is what its encoding holds. | §III.3.38, §III.3.39 and §III.3.61, the tables of forms: `<unsigned int16>` for the long form, `<unsigned int8>` for the short form | a matter of the encoding. These sections set no lower limit, unlike those on local variables. So the rules for `ldarg`, `ldarga` and `starg` state no range. |
| A declared argument or local variable never has a type that can occur only on the stack: a controlled-mutability managed pointer, the null type or a boxed type. | §III.1.8.1.2.3, the note after the rules: "types that can occur only on the stack, namely boxed types, controlled-mutability managed pointer types, and the null type" | said in a note. The types of the arguments and of the local variables are inputs of the rules, and no rule checks this. Finding F-102 asks whether `this` is an exception. |
| The input says which tokens are valid string literal tokens. | §III.4.16: "Correct CIL requires that string is a valid string literal metadata token." | "Correct CIL requires" it. The rule for `ldstr` tests the token against this input, and does not look into the heap. Finding F-119 asks whether a token with offset 0 is one; the working choice is that it is not. |
| The list of the types of a method's arguments is given, with `this` first for an instance method, and with the fixed arguments only for a method with a variable-length argument list. | §III.3.38: "as specified by the current method’s signature"; §III.3.19: "the arg0 parameter/this pointer is accessed as argument 0"; §I.12.3.2.3: "only these can be accessed directly using the ldarg, starg, and ldarga instructions" | a description. For a virtual method of a value type the standard gives two answers for the type of `this`. Finding F-102 records the conflict; under its working choice the list holds a managed pointer to the value type. |
| **Open:** whether the standard's requirements on declarations imply the conditions under which the procedures of `Codicil/Types/Decide.lean` are proved complete. | §I.8.9.9: "The graph of the inherits-relation shall form a singly rooted tree with System.Object at the base"; §II.9.1: "there shall be no cycles in the inheritance/interface hierarchy"; §II.9.2: "Each type definition shall generate a finite instantiation closure." | shall, of declarations. `Program` in `Codicil/Types/Types.lean` holds functions and not declarations, so the link cannot be stated yet. For the search from the goal the answer is already no: a chain of 19 classes that ends at `System.Object` does not meet its condition. For the search of a computed list of types it is open ([the differences of that batch](differences/relations-decide.md)). |

#### The encoding of a method body

The judgment on the flow of control and the stack takes a method as decoded: its
instructions, its exception table, the maximum stack and the localsinit flag of its
header, and what type a token names. The file format of §II.25.4 is not part of it. The
two authors of that judgment stated some of the format as clauses; the library keeps
them here, as what the input is taken to satisfy
([the differences of that batch](differences/method-flow.md), Part 3).

| Condition | Where the standard states it |
|---|---|
| The body lies in a read-only section of the file, and the MethodDef row gives its address. | §II.25.4: "Method bodies can be stored in any read-only section of a PE file."; "The MethodDef (§II.22.26) records in metadata carry each method's RVA." |
| The header has one of two formats, tiny or fat, and the body follows it at once. | §II.25.4.1: "These 2 bits will be one and only one of the following"; §II.25.4: "A method consists of a method header immediately followed by the method body" |
| The size that the header gives is that of the body. | §II.25.4.3: "Size in bytes of the actual method body" |
| A tiny header: the body is shorter than 64 bytes, the maximum stack is 8, and there are no local variables, no exception entries and no further sections. It has no flags. | §II.25.4.2: "Tiny headers use a 6-bit length encoding."; "The operand stack shall be no bigger than 8 entries"; "No local variables are allowed"; "No exceptions"; "No extra data sections"; §II.25.4.4: "valid only for the Fat format" |
| A fat header starts on a 4-byte boundary and is three 4-byte words long. A fat header is allowed where a tiny one would do. | §II.25.4: "Fat method headers shall start on a 4-byte boundary."; §II.25.4.3: "(currently 3)" |
| A token of local variables that is not 0 names a signature, which declares between 1 and 65534 local variables, as many as it gives types for. | §II.23.2.6: "It can be any number between 1 and 0xFFFE."; "There shall be Count instances of the Type in the LocalVarSig" |
| Further sections follow the body from the next 4-byte boundary, where the flags say so. Each is an exception table. | §II.25.4.5: "At the next 4-byte boundary following the method body can be extra method data sections."; "Currently, the method data sections are only used for exception tables" |
| The size of a section counts its header, and its reserved bit and padding are 0. | §II.25.4.5: "Size of the data for the block, including the header"; "Reserved, shall be 0."; "Padding, always 0." |
| The rows of a section, in order, are the entries of the exception table. A small row has offsets below 65536 and lengths below 256. | §II.25.4.6, the two tables of clauses |
| No address is listed twice among the starts of the instructions. | Neither draft states it. The clause on the instruction block does not notice a repeated address. |
| The judgment is asked about an instruction only at an address where one starts, with the instruction decoded there. | A condition on how the trees are used, said in the header of [`Codicil/Method/Flow.lean`](../Codicil/Method/Flow.lean). |

Three questions on the encoding came up in the drafts. They are not findings of the
library, since no clause depends on them:

- §II.25.4 asks for the flag `CorILMethod_MoreSects` (0x8) "in the method header and for each chained item after that";
  §II.25.4.5 gives a section a flag of its own for the same purpose, 0x80.
- §II.25.4.5 calls the size of a section that "of the actual data", and then gives
  "Size of the data for the block, including the header".
- Whether a method that meets the conditions of a tiny header must have one. Both
  authors allow a fat header there.

## 3. What a verifier must know besides the stack

### 3.1 What changes as a method is followed

At most three things change from one instruction to the next without being part of the
type of a stack item. The third is needed only by a verifier that analyses which
locals have been assigned.

| What | Where the standard asks for it | What the text leaves open |
|---|---|---|
| In a constructor, whether `this` has been initialised. | §III.1.8.1.4: "algorithm shall treat the this pointer as uninitialized unless the base class constructor has been" called | Whether initialisation is recorded for argument 0, for each stack item that holds `this`, or for both; and how it is combined where two paths meet. |
| Whether a stack item is "the result of ldarg.s 0, ldarg 0 or ldarg.0". | §III.3.19, on a call to a virtual method that is not final "on an instance other than a boxed" value type; §III.4.21, on constructing a delegate, when "the target on the stack is not a boxed" value type | Whether that origin is kept after `dup`, after a store to a local and a load back, or where two paths meet. |
| Which local variables have been assigned. | §III.1.8.1.1: "a CLI might optionally choose to perform definite-assignment analysis" | The analysis is optional. Without it, a verifiable method has all its locals initialised on entry, and nothing about assignment is tracked for each local. |

The first two rows are now stated by the judgment `method-marks`
([its page](generated/judgments/method-marks.md)), and their open points are findings:
F-335 and F-336 on what is kept where two paths meet, F-331 on copies. Initialisation is
kept as one flag for the path and one for each stack item; nothing is kept for argument 0
apart, since the rule of `starg` lets nothing replace an uninitialized `this` there
(finding F-108). Nothing is kept for the third row: by the working choice of finding
F-309 every verifiable method has its locals initialised on entry.

The rules for the loads and stores already read the first of these. The state does not
carry it, so they take two marks as input (§III.1.8.1.4):

- that argument 0 is an uninitialized `this`, read by `ldarga` and `starg`;
- that the value on top of the stack is an uninitialized `this`, read by `starg`,
  `stloc`, `dup` and `pop`.

The rules for the numeric instructions and for the instructions on objects and addresses take
marks of the same kind, for the operands that may be an uninitialized `this`. The rule for
`newobj` also takes the second fact of the table as input, for a delegate made by `ldftn`: whether the target is
argument 0 and the method neither stores to argument 0 nor takes its address. The rules for `call` and
`callvirt` take two marks: whether any argument is an uninitialized `this`, and whether the `this` pointer is one. The
rule for `call` also takes the second fact of the table as input: whether the `this` pointer is the result of
`ldarg.s 0`, `ldarg 0` or `ldarg.0`. Apart from that it takes a fact about the whole calling method, which section 3.3
lists: whether its body stores to argument 0 or takes its address.

The judgment `method-marks` says what each of them is, as a named function of what it
keeps. It states no condition itself: the conditions stay in the rules. A rule still takes
the marks as given. Where a whole method is followed,
[`Codicil/Method/Joined.lean`](../Codicil/Method/Joined.lean) gives each rule the
answers of those functions, and computes from the instructions whether the body stores to
argument 0 or takes its address. The judgment on the flow of control and the stack carries what `method-marks` keeps
as a component of the frame, and does not read it. The fact that `newobj` takes for a
delegate is not among them: `ldftn` and `ldvirtftn` are outside the first slice. What these
instructions may do with an uninitialized `this` stays open under a working choice, by the
maintainer's decision, until the cases of request OR-019 have been observed
([the differences of that batch](differences/loads-stores.md), question A).

### 3.2 What is part of a stack item's type

These travel with a stack item. They belong to the verification types and their
relations, which are the first batch of shared definitions.

- Whether a managed pointer is a controlled-mutability pointer (§III.1.8.1.2.2).
- Boxed types, including a boxed generic parameter (§III.1.8.1.1; §III.1.8.1.2.3).
- The null type: "A null value of null type can only exist on the evaluation stack."
  (§III.1.8.1.2.1).
- The signature of the method a method pointer refers to: "Verification tracks the
  method signature (§I.8.6.1.5) of the value" (§III.3.41).

### 3.3 What is fixed for the method

A rule reads these and never changes them. They are inputs.

- The types and the number of the arguments and of the local variables (§I.12.3.2.2).
- Whether the locals are initialised on entry (§III.1.8.1.1).
- The declared limit on the depth of the stack (§III.1.7.4).
- The declared return type (§III.3.57).
- Whether the method takes a variable number of arguments (§I.12.3.2.3).
- Whether the method is a constructor or a type initialiser, and of which type
  (§III.1.8.1.4).
- Which method, type and assembly the code belongs to, for the rules on accessibility
  (§III.3.19).
- The generic parameters in scope and their constraints (§III.1.8.1.2.3).
- Whether the body stores to argument 0 or takes its address: "the caller’s body does
  not contain starg.s 0, starg 0 or" `ldarga` of argument 0 (§III.3.19).
- For each instruction: its prefixes; the protected blocks, filters and handlers that
  enclose it, with the kind of each (§I.12.4.2.8.2); whether it is the target of a
  branch; and whether it is part of a sequence that constructs a delegate
  (§III.1.8.1.5).
- The stack on entry to each filter and handler. The standard says that the exception
  object is "pushed onto the evaluation stack as the first item upon entry of a filter
  or catch clause." (§I.12.4.2.5). The sentence does not name a filtered handler. The
  sections read do not give the verification type of the exception object, or the
  stack on entry to a finally or fault handler. A finding will record these questions.

### 3.4 What a verifier does not track

The standard says so in one place: verification "does not track pointers into the
current frame." (§III.2.4).

## 4. What this means for the library

- **What section 3.1 lists is kept beside the state, and not in it.** The plan was that
  the state would gain at most three fields. Instead a frame holds the state and one more
  component, and the judgment `method-marks` says what that component holds: whether a
  constructor has still to be called on `this`, and for each stack item whether it is
  the result of `ldarg.0` and whether it is an uninitialized `this`. No rule was edited
  for it: a rule reads these as given facts.
- **The verification types will carry what section 3.2 lists.**
- **Each family is given the fixed inputs its rule reads**, from section 3.3, singly or in
  records, as each family has them. One record for the method (`Method`, in `Codicil/Instr.lean`)
  holds what is fixed for the method, and the rule for an instruction with its prefixes reads
  them there. The facts about one instruction, such as that a value is an uninitialized
  `this`, are still inputs: they stand in a second record (`Facts`). The judgment
  `method-marks` gives those about `this` as functions of what it keeps, and
  `Codicil/Method/Joined.lean` fills the record from them where a whole method is followed.
  Three facts of the record are given by no judgment, and that module takes them as given:
  whether the type that `constrained.` names is constrained to implement the interface of the
  method called, and whether a `stfld` stands in a type initializer, or in an instance
  constructor, of the type that declares the field.
- **Two groups of shared clauses exist,** for the calls and for the prefixes. Two more were
  planned, for access to a local and for the use of `this` in a constructor, and are not written:
  each rule has clauses of its own for these. Two others were planned, for the target of a branch
  and for the rules of exception handling. Shared definitions took their place, which the clauses
  of each rule read (section 2.1).
