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
> of the first two classes (a wrong operand type; a use the standard leaves
> undefined), with the text of the standard each rests on. **Status: both were
> adopted by the maintainer on 2026-12-20 as working conventions, and are in force.
> They are not rulings.** Each application of a convention is a *clause* (one line
> of a rule) that stays under an open finding. Applications are ruled on by the
> maintainer one at a time, and a ruling may reverse one.

The admitted sources are those listed as authority in [`SOURCES.md`](../SOURCES.md).

**Two uses of one word.** On this page a convention is one of the two adopted rules
below, C-1 and C-2, each for a whole class of findings. In the Lean source, a clause's
source of kind `convention` is something else: any single choice the sources do not
make, recorded on the clause with the question it raises. The index by finding lists
every such clause. A clause that applies C-2 names it there. The clauses that apply
C-1 are those listed under finding F-001; they do not yet name C-1. Section 14 of
[the rule format](rule-format.md) lists the change that will make these one mechanism.
The findings so far are listed in [`generated/by-finding.md`](generated/by-finding.md).

## Class 1. A wrong operand type: invalid, or only unverifiable?

**Findings in the class:** F-001. F-007 is about an operand type the tables do not
list, so class 2 covers it. F-009 is about a metadata token, not an operand, and is
not in this class; it belongs with the conflicts listed at the end.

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
  state less than the first limb of C-1 would allow: finding F-001 records the
  requirement that is left unstated, for `call`, `callvirt` and `ldind`, and the
  reading under which such a call would be invalid.

**What it costs.** Some code that a reader might call plainly wrong, such as storing a
float into an `int32` local, is classed as unverifiable. No code is accepted
that would otherwise be rejected: the convention moves code only between the two
kinds of rejection.

## Class 2. The standard is silent: accept, or reject?

**Findings in the class:** F-003 (a prefix repeated on one instruction) and F-007 (an
arithmetic operand of a type the operand tables do not list). Before convention C-2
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
> is **invalid**. Each application of this convention is a clause, with C-2 among its
> sources.

**What it does not cover.** C-2 is about uses the standard leaves undefined. It does
not apply where the standard defines a use and is silent only about some further
condition. F-004 is such a case: §III.3.46 says what `leave` does, and only its
Verifiability paragraph is empty. C-2 gives no ground for rejecting `leave`.

**How it applies.**

- F-007 is unchanged: `add` on a user-defined value type is invalid.
- F-003 changed: a repeated prefix is invalid. The clause `volatile_repeat` used to
  record that a repeated `volatile.` prefix is accepted. It is now a condition that
  the prefix appears only once. The text already leans this way: §III.2.6 says the
  prefix "shall immediately precede" one of the listed instructions, and names only
  `unaligned.` as a prefix it may be combined with. Because the text leans one way,
  F-003 is recorded as ambiguous, not as silent. C-2 still applies, because the
  sources do not say what a prefix that appears twice on one instruction means.

**What it costs.** The reading may reject, as invalid, code that every implementation
runs. That is the direction the standard itself chooses for verification. Each such
rejection is visible as a clause that names the convention, so it can be found and
ruled on singly.

## Classes with no convention yet

- **Two places in the standard conflict, or one place can be read two ways** (F-002,
  F-008, F-009, F-010, F-011, F-012, F-013): which text, or which reading, governs.
- **A defined use with an empty Verifiability paragraph** (F-004).
- **An optional analysis** (F-006): whether the reading performs an analysis the
  standard permits and does not define.
- **An undefined term** (F-005): how a word the standard uses without defining it is
  read.
