# Proposed conventions, by class of finding

> **TL;DR:** Findings are ruled on by class. This page proposes a convention for each
> of the first two classes, with the text of the standard each rests on. **Status:
> proposed. Neither is in force.** The rules in the library still follow the working
> choices recorded with each finding.

A finding is a place where the admitted sources are silent, ambiguous or in conflict.
The findings so far are listed in [`generated/rules.md`](generated/rules.md).

## Class 1. A wrong operand type: invalid, or only unverifiable?

**Findings in the class:** F-001, and through it F-007 and F-009.

**The question.** When the type of an operand is not what an instruction asks for, is
the code *invalid*, or correct CIL that is *unverifiable*?

**What the standard says.**

- §III.1.8, paragraph 5: "Correct CIL generation always requires guaranteeing that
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

**Proposed convention C-1.**

> A type condition makes an instruction **invalid** only where the standard states it
> in terms of the types tracked by the CLI: in an operand type table, or in normative
> text that names the tracked type of an operand. Every other type condition, and in
> particular every condition stated with *verifier-assignable-to* or *assignable-to*,
> makes it **unverifiable**.

**What it settles.**

- `add` on `int32` and `int64` is invalid: Table III.2 marks the cell ✗.
- `ldind` on an object reference is invalid: its Description gives addr as "an
  unmanaged pointer, native int, or managed pointer".
- `stloc` of a value that is not verifier-assignable-to the local's type is
  unverifiable. The Description's "the type of value shall match the type of the
  local variable" does not say at which level, so it creates no separate validity
  condition.
- `call` with an argument of the wrong type is unverifiable. Table III.9, which
  would mark some such calls invalid, is informative, and informative text is not
  used to make code invalid.

**What it costs.** Some code that a reader might call plainly wrong, such as storing a
float into an `int32` local, is classed as unverifiable. No code is accepted
that would otherwise be rejected: the convention moves code only between the two
kinds of rejection.

## Class 2. The standard is silent: accept, or reject?

**Findings in the class:** F-003 (a prefix repeated on one instruction) and F-007 (an
arithmetic operand of a type the operand tables do not list). The working choices
disagree: F-003 accepts, F-007 rejects.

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
so it is not correct CIL in the standard's own sense. And a reference that accepted
it would be asserting that every compliant implementation must accept it, which the
standard does not support.

**Proposed convention C-2.**

> Where the admitted sources do not define a use, it is **invalid**. Each application
> of this convention is a clause, with C-2 among its sources.

**What it settles.**

- F-007 stands: `add` on a value type is invalid.
- F-003 changes: a repeated prefix becomes invalid. The clause `volatile_repeat`
  turns from one that records an acceptance into a condition. The text already
  leans this way: §III.2.6 says the prefix "shall immediately precede" one of the
  listed instructions, and names only `unaligned.` as a prefix it may be combined
  with.

**What it costs.** The reading may reject, as invalid, code that every implementation
runs. That is the direction the standard itself chooses for verification, and each
such rejection is visible as a clause that names the convention, so it can be found
and ruled on singly.

## Classes not yet proposed

- **Two places in the standard conflict** (F-002, F-008, F-010): which text governs.
- **An optional analysis** (F-006): whether the reading performs an analysis the
  standard permits and does not define.
- **An undefined term** (F-005): how a word the standard uses without defining it is
  read.
