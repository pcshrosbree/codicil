<p>
  <a href="../README.md">
    <picture>
      <source media="(prefers-color-scheme: dark)" srcset="../assets/logo/codicil-lockup-horizontal-dark.svg">
      <img src="../assets/logo/codicil-lockup-horizontal.svg" alt="Codicil" width="248">
    </picture>
  </a>
</p>

# Conventions, by class of finding

> **TL;DR:** A *finding* is a place where the admitted sources are silent, ambiguous
> or in conflict. Findings are handled by class. This page gives three *conventions*,
> each a working rule for one class of findings, with the text of the standard each
> rests on. **Status: all three were adopted by the maintainer on 2026-12-20 as
> working conventions, and are in force. They are not rulings.** Each application of a
> convention stays under an open finding until the maintainer rules on that finding,
> and a ruling may reverse it.

The admitted sources are those listed as authority in [`SOURCES.md`](../SOURCES.md).

**Conventions in the library.** On this page a convention is one of the three adopted
rules below, C-1, C-2 and C-3, each for a whole class of findings. In the Lean source,
a finding's *working choice* is the reading the rules use until the finding is ruled
on. A finding names the convention its working choice applies, if any. Each *clause*
(one line of a rule) or shared definition that applies the convention cites that
finding. A convention is not a kind of source of its own. The index by finding gives,
for each finding, the convention it applies, if any, and the clauses that cite it.
Section 14 of [the rule format](rule-format.md) describes this way of recording
conventions, which the maintainer approved on 2026-12-20. The findings so far are listed in
[`generated/by-finding.md`](generated/by-finding.md).

## Class 1. A wrong operand type: invalid, or only unverifiable?

**Findings in the class:** F-001, F-021, F-022, F-025, F-027, F-109, F-141,
F-149, F-160, F-203, F-209 and F-214. F-007 is about an
operand type the tables do not list, so class 2 covers it. F-009 is about a metadata
token, not an operand, and is not in this class; it belongs with the conflicts listed
at the end.

**The question.** When the type of an operand is not what an instruction asks for, is
the code *invalid*, or correct CIL that is *unverifiable*?

**What the standard says.**

- §III.1.8, paragraph 5: "The verifiability section of each operation description
  specifies requirements both for correct CIL generation and for verification. Correct
  CIL generation always requires guaranteeing that
  the top items on the stack correspond to the types shown in the stack transition
  diagram. The verifiability section specifies only requirements for correct CIL
  generation that are not captured in that diagram. Verification tests both the
  requirements for correct CIL generation and the specific verification conditions
  that are described with the instruction."
- §III.1.5, paragraph 1: "the type referred to here is the type as tracked by the CLI
  rather than the more detailed types used by tools such as CIL verification. The
  types tracked by the CLI are: int32, int64, native int, F, O, and &."
- §III.1.5, on Table III.2: "Boxes marked ✗ indicate an invalid CIL instruction.
  Shaded boxes indicate a CIL instruction that is not verifiable."

So the standard has two levels of type: the six types *tracked by the CLI*, in which
correctness is stated, and the finer types of verification. It does not say, for
every instruction, what the tracked types of its operands must be. Most stack
transition diagrams name the operands without typing them.

**Convention C-1.**

> A condition on the type of an operand makes an instruction **invalid** where the
> standard says so: in a Correctness paragraph; in an operand type table; or in
> normative text that names the type, among those tracked by the CLI, that an
> operand must have. Every other condition on an operand's type, and in particular
> every one stated with *verifier-assignable-to* or *assignable-to* in a Verifiability
> paragraph, makes it **unverifiable**.

**How it applies.**

- `add` with one `int32` operand and one `int64` operand is invalid: Table III.2 marks
  the cell ✗.
- `ldind` on an object reference is invalid: its Description gives the address
  operand, addr, as "an unmanaged pointer, native int, or managed pointer". The same holds
  for `stind`, `initobj` and `ldobj` (finding F-022).
- An object of `ldflda` or `stfld`, a count of `newarr`, and an index of `stelem.ref` are invalid
  where they are of another kind than the instruction's Description names. So is a value of
  `stelem.ref` that is no object reference: there the variant table names the kind, "the ref value
  on the stack". This is finding F-149. A Verifiability paragraph that states the same condition again
  does not make it a weaker one.
- `box` of a value that is not verifier-assignable-to the type it names is unverifiable:
  only the Verifiability paragraph states the condition. This is finding F-141.
- `ldind.ref` through a pointer to a generic parameter is invalid: the Correctness
  paragraph says so, although a generic parameter is not one of the tracked types.
- `stloc` of a value that is not verifier-assignable-to the local's type is
  unverifiable. The Description's "the type of value shall match the type of the
  local variable" does not say at which level of type, so it creates no separate
  validity condition.
- `call` and `callvirt` with an argument that is not verifier-assignable-to its parameter are
  invalid, with one exception: a native int, or an unmanaged pointer, for a parameter of
  managed pointer type is correct and unverifiable. The same holds of the `this` pointer. This is
  the working choice of finding F-001. The Correctness paragraphs ask for "the correct number and
  type of arguments", in the words of `call`, and name that one case as correct besides. Until the
  batch that wrote these rules, the working choice was that the paragraphs do not say by what
  relation the type is judged, so that no validity condition can be stated from them, and such a
  call was unverifiable. Table III.9, which marks some such calls invalid, is informative, and
  informative text is not used to make code invalid. The maintainer decided on 2026-12-22 that the
  working choice stands until the cases of request OR-040 have been observed
  ([`differences/calls-prefixes.md`](differences/calls-prefixes.md), question R).
- After `constrained.`, a value in the place of `this` that is no managed pointer makes the call
  invalid: the Description names the type. This is finding F-025, and the clause is `callvirt.pointer`. A managed
  pointer to a type with another verification type makes it unverifiable. That the types are compared by their
  verification types is finding F-024, and the clause is `callvirt.pointsTo`.
- `ldind` is a place where the rules state less than the first sentence of C-1 would allow
  (finding F-027): its rule has no clause of validity for "in a manner consistent with the type of the
  pointer". The two authors who drafted that rule each made the sentence a condition of
  validity, over different relations
  ([`differences/objects.md`](differences/objects.md)).
- `starg` of a value that is not verifier-assignable-to the argument's type is invalid,
  with one exception: a native int stored to an argument of managed pointer type is
  correct and unverifiable. This is the working choice of finding F-109. The Correctness
  paragraph of `starg` says: "In addition to the stores allowed by Verified CIL, Correct
  CIL also allows a native int to be stored as a byref (&)". The working choice reads
  that sentence as the complete list of correct stores. The rules for `call` and `callvirt`
  read their parallel sentences in the same way. C-1 does not settle whether that
  is right. It says that a Correctness paragraph can make an instruction invalid. It
  does not say whether this sentence names every correct store, or only adds one. The
  two findings, F-001 and F-109, are to be ruled on together
  ([`differences/loads-stores.md`](differences/loads-stores.md)).
- `stfld` of a value that does not suit the field is invalid, with the exception that `starg` has:
  a native int stored to a field of managed pointer type is correct and unverifiable. This is
  the working choice of finding F-160, which is to be settled with F-109, F-021 and F-001.
- `brfalse` or `brtrue` on an operand outside the types it permits, such as an F, is invalid (finding F-203).
  As to the operand, the Correctness paragraphs of both require only a minimum of one item on the stack. Which
  types `brtrue` permits is finding F-204, under C-2 below.
- `endfilter` of a value that is no `int32` is invalid (finding F-214). The Description says that the
  value "shall be of type int32". The Verifiability paragraph names the type again, which does not
  make the condition a weaker one.
- `throw` of an operand that is no object reference is invalid: its Correctness paragraph says so. No
  finding is needed.
- `ret` of a value that is not verifier-assignable-to the declared return type is unverifiable. The
  Description says that the return type "determines the type of value to be fetched from the top of the
  stack". Like "shall match" for `stloc`, that does not say at which level of type. This is the working
  choice of finding F-209, which is to be ruled on with F-001, F-021 and F-109
  ([`differences/branches.md`](differences/branches.md)).

**What it costs.** Some code that a reader might call plainly wrong, such as storing a
float into an `int32` local, is classed as unverifiable. The convention moves code
between the two kinds of rejection. It leads the rules to accept code that another
reading would reject only if a requirement the standard states in general words,
such as "shall match" for `stloc`, is narrower than the relation its Verifiability
paragraph names. Findings F-021 and F-027 record that reading, and what speaks
against it.

## Class 2. The standard is silent: accept, or reject?

**Findings in the class:** F-003 (a prefix repeated on one instruction), F-007 (an
arithmetic operand of a type the operand tables do not list), F-026 (two different
prefixes on one instruction), F-065 (a protected block or a handler that holds no
instruction), F-105 (the address of an argument or a local variable whose type is a
managed pointer type), F-121 (a method pointer as an operand of a numeric instruction),
F-129 (a value whose type is a generic parameter, as such an operand), F-147 (`isinst` of a
type that no object has), F-157 (the address of a field whose type is a managed pointer
type), F-201 (a value type or a typed reference as the operand of `brfalse`, `brtrue` or `switch`),
F-204 (an `int64` or a managed pointer as the operand of `brtrue`), F-207 (an operand of `switch`
that is no integer), F-261 (a flag of `no.` that the standard does not define), F-280 (`callvirt` of a
static method), F-283 (`constrained.` with a type that is neither a reference type, nor a value type,
nor a generic parameter) and F-305 (a method whose instruction block is empty). Before convention C-2 the working choices disagreed: F-003 accepted the repeated prefix, and F-007 rejected
the unlisted operand type.

**The question.** When the standard neither permits nor forbids a use, does the
reading accept it?

**What the standard says.**

- §III.1.8, paragraph 2: "Correct CIL is CIL that executes on all conforming
  implementations of the CLI, with well-defined behavior as specified in this
  standard."
- §III.1.8.1, paragraph 2: "The algorithm specified here creates a minimum level for
  all compliant implementations of the CLI in the sense that any program that is
  considered verifiable by this algorithm shall be considered verifiable and run
  correctly on all compliant implementations of the CLI."
- §I.8.8: "Verification is necessarily conservative: it can report failure for a
  type-safe implementation, but it never reports success for an implementation that
  is not type-safe."

A use the standard does not define has no behaviour "as specified in this standard",
so it is not correct CIL in the standard's own sense. And if this reading accepted
such a use, it would be asserting that every compliant implementation must accept it,
which the standard does not support.

**Convention C-2.**

> Where the admitted sources do not say what a use means or whether it is allowed, it
> is **invalid**. Each application of this convention is a clause or shared definition
> that cites a finding, and the finding names C-2.

The second sentence said "is a clause that cites a finding" until 2026-12-20, when the
maintainer widened it to cover a shared definition. Any convention may likewise be
applied by a shared definition before a clause uses that definition.

**What it does not cover.** C-2 is about uses the standard leaves undefined. It does
not apply where the standard defines a use and is silent only about some further
condition. F-004 is such a case: §III.3.46 says what `leave` does, and its
Verifiability paragraph holds only a reference to §III.1.8, which states no condition
for `leave`. C-2 gives no ground for rejecting `leave`.

**How it applies.**

- F-007 is unchanged: `add` on a user-defined value type is invalid. The finding now covers
  nineteen families: `add`, `sub`, `mul`, `and`, `or`, `xor`, `shl`, `ceq` and `conv`, and the ten
  branches on two operands (`beq`, `bne.un`, and `bge`, `bgt`, `ble` and `blt` with their `.un` forms).
- F-003 changed: a repeated prefix is invalid. The clause `volatile_repeat` used to
  record that a repeated `volatile.` prefix is accepted. In its place is now a
  condition, `prefixes.once.volatile`, that the prefix appears only once. Each of the other five
  prefixes has the like. The text already leans
  this way: §III.2.6 says the prefix "shall immediately precede" one of the listed
  instructions, and names only `unaligned.` as a prefix it may be combined with.
  Because the text leans one way, F-003 is recorded as ambiguous, not as silent. C-2
  still applies, because the sources do not say what a prefix that appears twice on
  one instruction means.
- F-026: two different prefixes on one instruction are invalid unless the standard
  says that they can be combined. The clause is `prefixes.together`. One of the two authors who
  drafted the rule doubts that C-2 is needed: the word "immediately" may forbid the other pairs by
  itself. The answer is the same.
- F-261: a byte after `no.` with a bit that names none of the three checks is invalid. The clause is
  `prefixes.flags`.
- F-280: `callvirt` of a static method is invalid. The section says that a `this` pointer is always
  required, and does not say what the instruction does without one. The clause is
  `callvirt.takesThis`.
- F-283: `constrained. callvirt` with an unmanaged pointer type or a method pointer type is invalid.
  The section gives the prefix a meaning for a reference type and for a value type only, and works
  for a generic parameter as for what it stands for. Under the working choice of F-036 an unmanaged pointer
  type and a method pointer type are neither. The clause is `callvirt.domain`. C-2 does not
  reach a typed reference: the sources say what the prefix does with one, and only the condition of
  verification cannot be met. That use is unverifiable, by `callvirt.boxed`.
- F-065: a protected block or a handler region of length 0 is invalid. This
  application is a shared definition, `Exceptions.NonEmpty`. No rule of an instruction uses it. The
  judgment on control flow in a whole method does, in its clause `method-flow.nonEmpty`, which cites
  the finding too.
- F-305: a method whose instruction block holds no instruction is invalid. §III.1.7.1 says where the
  first instruction is, and does not say what a method without one is. The clause is
  `method-flow.firstInstruction`.
- F-105: `ldarga` or `ldloca` of an argument or a local variable whose type is a managed
  pointer type is invalid. The instruction would push a managed pointer to a managed
  pointer, and §III.1.1.5.2 says: "A managed pointer cannot point to another managed
  pointer". No passage says what the instruction then means. The clauses are
  `ldarga.notPointer` and `ldloca.notPointer`.
- F-121: a method pointer as an operand of any family named under F-007 is invalid, and so it is for
  `brfalse`, `brtrue` and `switch`.
  No passage says what arithmetic, comparison or conversion of a method pointer means. The
  finding is recorded as ambiguous, because some passages can be read as making the pointer
  a `native int`. It is a question for the maintainer
  ([`differences/numeric.md`](differences/numeric.md)). The clauses are `conv.operand` and,
  in each of the others that take two operands, the clause `operands`, such as `add.operands`. For
  `brfalse`, `brtrue` and `switch` it is the clause `operand`.
- F-129: a value whose type is a generic parameter is invalid as an operand of the same
  families. The sources do not say what the instruction would mean. A boxed value of such a
  type is an object reference, and the finding does not make it invalid. The clauses are
  the same as for F-121, with `throw.operand` and `endfilter.operand`.
- F-121 and F-129 are also cited where an instruction on objects or addresses asks for the kind
  of an operand. A method pointer is no address and no count, and a value of a generic parameter
  is no object reference. `newarr.count` cites both, for example.
- F-147: `isinst` of a type that no object is an instance of, such as a pointer type or `void`, is
  invalid. The section reads a value type or a generic parameter as its boxed form, and says
  nothing of these. The clause is `isinst.target`.
- F-157: `ldflda` of a field whose type is a managed pointer type is invalid. As with F-105, the
  instruction would push a managed pointer to a managed pointer. The clause is
  `ldflda.notReference`.
- F-201: `brfalse`, `brtrue` or `switch` on a user-defined value type or a typed reference is invalid.
  These three read no operand type table, so F-007 does not reach them. Their sections do not mention
  such an operand. The clause of each is `operand`.
- F-204: `brtrue` on an `int64` or a managed pointer is invalid. Its section names a `native int` and an
  object reference, and another section needs an `int32`. No sentence says that it takes the other two,
  though the section on `brfalse` names both for that instruction. It is a question for the maintainer
  ([`differences/branches.md`](differences/branches.md), question L). The clause is `brtrue.operand`.
- F-207: `switch` on an F, an object reference or a managed pointer is invalid. §III.3.66 compares the
  value "as an unsigned integer" and names no type for it. The clause is `switch.operand`.

**What it costs.** The reading may reject, as invalid, code that every implementation
runs. That is the direction the standard itself chooses for verification. Each such
rejection is visible as a clause or a shared definition that cites a finding naming
the convention, so it can be found and ruled on singly: a clause on its family's page,
and a shared definition on [the definitions page](generated/definitions.md).

## Class 3. The text gives no ground, and one reading accepts more

**Findings in the class:** F-061 (a `rethrow` in a filter that lies within a catch
handler), F-165 (`newobj` of a constructor of an abstract class) and F-167 (a delegate made by
`ldftn` for a virtual method). F-029 is not in the class as things stand: under the working choice of F-028
its two readings accept the same code, and the finding says so. It would join the
class if F-028 were ruled for another reading.

**The question.** A finding has two readings, and the text gives no ground to choose
between them. One reading accepts everything the other accepts, and more. Which is the
working choice?

**What the standard says.** Nothing directly. The convention extends two passages that
C-2 rests on:

- §III.1.8, paragraph 2: "Correct CIL is CIL that executes on all conforming
  implementations of the CLI, with well-defined behavior as specified in this
  standard." Code that only one of two readings accepts cannot be said to execute on
  all conforming implementations.
- §I.8.8: "Verification is necessarily conservative".

Neither passage speaks of a choice between readings, so this is an extension of them
and not an application.

**Convention C-3.**

> Where the text gives no ground to choose between two readings of a finding, and one
> reading accepts everything the other accepts and more, the working choice is the
> reading that **accepts less**. The convention applies only where the project's
> advisor has read the passages independently and agrees that the text gives no
> ground. Each application names C-3, and stays open for a ruling of its own.

The maintainer adopted it on 2026-12-20, with the second and third sentences as
conditions.

**What it does not cover.**

- Readings each of which accepts something the other rejects. F-028, on the closest
  common supertype, is such a finding.
- Readings that reject the same code and differ only in how they class the rejection,
  as invalid or as unverifiable.
- A use the standard leaves undefined, which is class 2.
- A finding where the text does give ground to choose. The working choice then follows
  the text, whichever reading accepts more.

**How it applies.**

- F-061: a `rethrow` in a filter that lies within a catch handler is invalid. The
  other reading allows it. The advisor read the passages independently and agrees
  that they do not decide the question. The condition is the shared definition
  `Exceptions.RethrowNotInFilterWithinCatch`. The clause is `rethrow.notInFilter`.
- F-165: `newobj` of a constructor of an abstract class is invalid. Another reading accepts it,
  since the section gives an exception for it and no condition. The advisor read the passages
  independently and agrees that they do not decide the question. §I.8.9.6.2, which was cited later,
  calls the attempt to create an instance "an error", and does not say of what kind. C-3 decides only that the
  instruction is rejected. That the rejection is invalid, and not unverifiable, rests on the
  words "shall not be instantiated" of §II.10.1.4 and §II.11. The clause is `newobj.concrete`.
- F-167: a delegate made by `ldftn` for a virtual instance method is unverifiable. Item 1 of the
  conditions in §III.4.21 excludes such a method, and item 6 supposes one. Two other readings
  accept more. The advisor read the passages independently and agrees that they give no ground
  to choose. The clauses are `newobj.direct` and `newobj.argument0`.

On F-165 and F-167 the maintainer decided on 2026-12-22 to make no ruling until the cases of requests
OR-026 and OR-027 have been observed
([`differences/objects.md`](differences/objects.md), questions J and K).

**What it costs.** Until the maintainer rules, the reading rejects code that the other
reading accepts, with no text that requires the rejection.

## Classes with no convention yet

- **Two places in the standard conflict, or one place can be read two ways** (F-002,
  F-008, F-009, F-010, F-011, F-012, F-013, F-014, F-015, F-016, F-017, F-018, F-019,
  F-020, F-023, F-024): which text, or which reading, governs. C-3 covers the part of
  this class in which the text gives no ground and one reading accepts more than the
  other; none of the findings listed here is recorded as such a case.
- **A defined use whose Verifiability paragraph states no condition** (F-004).
- **An optional analysis** (F-006): whether the reading performs an analysis the
  standard permits and does not define.
- **An undefined term** (F-005): how a word the standard uses without defining it is
  read.

The findings of the shared definitions, F-028 to F-053 and F-060 to F-080, are of
these classes too, with four exceptions: F-065 applies C-2, F-061 applies C-3, and
F-034 and F-035 record laws that fail. The maintainer has ruled on two findings of the
shared definitions, F-030 and F-033 ([`RULINGS.md`](../RULINGS.md)). The findings of the
loads and stores, F-101 to F-114 and F-116 to F-119, are of these classes as well, with
the two exceptions given above: F-109 applies C-1 and F-105 applies C-2. The findings that the
rule for `ldloc` raised, F-301 to F-304, are of these classes too, without exception. The findings of
the numeric instructions, F-120 to F-139, are of these classes too, except F-121 and
F-129, which apply C-2. On one of the twenty, F-134, the maintainer has since ruled (R-003). The findings of the
instructions on objects and addresses, F-140 to F-176, are of these classes too, with seven exceptions: F-141, F-149 and F-160 apply C-1,
F-147 and F-157 apply C-2, and F-165 and F-167 apply C-3. The findings of the branches and the other
transfers of control, F-200 to F-224, are of these classes too, with six exceptions: F-203, F-209 and
F-214 apply C-1, and F-201, F-204 and F-207 apply C-2. The findings of the calls and of the list of
prefixes, F-260 to F-290, are of these classes too, with three exceptions: F-261, F-280 and F-283
apply C-2. [The index by
finding](generated/by-finding.md) gives each finding.
