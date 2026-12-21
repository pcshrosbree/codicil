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
> or in conflict. Findings are handled by class. This page gives a convention for each
> of three classes (a wrong operand type; a use the standard leaves undefined; two
> readings between which the text gives no ground, one of which accepts more), with
> the text of the standard each rests on. **Status: all three were adopted by the
> maintainer on 2026-12-20 as working conventions, and are in force. They are not
> rulings.** An application of a convention is a *clause* (one line of a rule) or a
> shared definition, and it stays under an open finding. Applications are ruled on by
> the maintainer one at a time, and a ruling may reverse one.

The admitted sources are those listed as authority in [`SOURCES.md`](../SOURCES.md).

**Conventions in the library.** On this page a convention is one of the three adopted
rules below, C-1, C-2 and C-3, each for a whole class of findings. In the Lean source,
a finding whose *working choice* (the reading the rules use until the finding is ruled
on) applies a convention names it, and a clause or shared definition that applies the
convention cites that finding. A convention is not a kind of source of its own. The index by finding gives,
for each finding, the convention it applies, if any, and the clauses that cite it.
Section 14 of [the rule format](rule-format.md) describes this way of recording
conventions, which the maintainer approved on 2026-12-20. The findings so far are listed in
[`generated/by-finding.md`](generated/by-finding.md).

## Class 1. A wrong operand type: invalid, or only unverifiable?

**Findings in the class:** F-001, F-021, F-022, F-025 and F-027. F-007 is about an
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
  operand, addr, as "an unmanaged pointer, native int, or managed pointer".
- `ldind.ref` through a pointer to a generic parameter is invalid: the Correctness
  paragraph says so, although a generic parameter is not one of the tracked types.
- `stloc` of a value that is not verifier-assignable-to the local's type is
  unverifiable. The Description's "the type of value shall match the type of the
  local variable" does not say at which level of type, so it creates no separate
  validity condition.
- `call` with an argument that is not verifier-assignable-to its parameter is
  unverifiable. The Correctness paragraph of `call` asks for "the correct number and
  type of arguments", but, like "shall match" for `stloc`, it does not say at which
  level of type or by what relation, so no validity condition can be stated from it.
  Table III.9, which would mark some such calls invalid, is informative, and
  informative text is not used to make code invalid. This is a place where the rules
  state less than the first sentence of C-1 would allow: finding F-001 records the
  requirement that is left unstated, for `call` and `callvirt`, and the reading under
  which such a call would be invalid. Finding F-027 records the same two things for
  `ldind`.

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
prefixes on one instruction) and F-065 (a protected block or a handler that holds no
instruction). Before convention C-2
the working choices disagreed: F-003 accepted the repeated prefix, and F-007 rejected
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
maintainer widened it to cover a shared definition. The same holds of any convention
that a shared definition applies before a clause uses it.

**What it does not cover.** C-2 is about uses the standard leaves undefined. It does
not apply where the standard defines a use and is silent only about some further
condition. F-004 is such a case: §III.3.46 says what `leave` does, and its
Verifiability paragraph holds only a reference to §III.1.8, which states no condition
for `leave`. C-2 gives no ground for rejecting `leave`.

**How it applies.**

- F-007 is unchanged: `add` on a user-defined value type is invalid.
- F-003 changed: a repeated prefix is invalid. The clause `volatile_repeat` used to
  record that a repeated `volatile.` prefix is accepted. In its place is now a
  condition, `prefixes.once.volatile`, that the prefix appears only once. The text already leans
  this way: §III.2.6 says the prefix "shall immediately precede" one of the listed
  instructions, and names only `unaligned.` as a prefix it may be combined with.
  Because the text leans one way, F-003 is recorded as ambiguous, not as silent. C-2
  still applies, because the sources do not say what a prefix that appears twice on
  one instruction means.
- F-026: two different prefixes on one instruction are invalid unless the standard
  says that they can be combined. The clause is `prefixes.together`.
- F-065: a protected block or a handler region of length 0 is invalid. This
  application is a shared definition, `Exceptions.NonEmpty`, which no rule uses yet.
  The clause of the first rule that uses it will cite the finding too.

**What it costs.** The reading may reject, as invalid, code that every implementation
runs. That is the direction the standard itself chooses for verification. Each such
rejection is visible as a clause or a shared definition that cites a finding naming
the convention, so it can be found and ruled on singly: a clause on its family's page,
and a shared definition on [the definitions page](generated/definitions.md).

## Class 3. The text gives no ground, and one reading accepts more

**Findings in the class:** F-061 (a `rethrow` in a filter that lies within a catch
handler). F-029 would join it if F-028 were ruled for a reading other than its working
choice; as things stand its two readings accept the same code, and the finding says so.

**The question.** A finding has two readings, and the text gives no ground to choose
between them. One reading accepts everything the other accepts, and more. Which is the
working choice?

**What the standard says.** Nothing directly. The convention extends two passages that
C-2 rests on:

- §III.1.8, paragraph 2: "Correct CIL is CIL that executes on all conforming
  implementations of the CLI, with well-defined behavior as specified in this
  standard." Code that only one of two readings accepts cannot be said to execute on
  all of them.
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
  that they do not decide the question. The condition is part of the shared
  definition `Exceptions.RethrowAllowed`, which no rule uses yet.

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

The findings of the shared definitions, F-028 to F-050 and F-060 to F-080, are of
these classes too, apart from F-065, which applies C-2, F-061, which applies C-3, and
F-034 and F-035, which record laws that fail. Two of them are ruled: F-030 and F-033
([`RULINGS.md`](../RULINGS.md)). [The index by finding](generated/by-finding.md) gives
each.
