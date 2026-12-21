import Codicil.Exceptions.WellFormed

/-!
# Restrictions on control flow

The restrictions of §I.12.4.2.8 on how control may enter and leave protected
blocks, filters and handlers, rule by rule, in the standard's order and under its
grouping:

* §I.12.4.2.8.1, fall through;
* §I.12.4.2.8.2.1 to §I.12.4.2.8.2.8, one subclause for each kind of instruction
  that transfers control, each with its source rules and target rules, each
  numbered rule its own named predicate.

Then what the pages of Partition III add: the rule on the tail. prefix (§III.2.4),
the requirement of §II.19.5 and §II.19.6 on how a finally or fault handler ends,
and, as separate predicates, the sentences of Partition III that forbid more than
the rules of Partition I.

Each predicate is over the exception table `t`, the address `src` of the
instruction (its source: "the address of the start of the instruction",
§I.12.4.2.8.2, paragraph 1, bullet 1) and, where the rule speaks of one, an address
`tgt` it transfers control to (a target: "the address(es) of all instructions
within the same method that might be executed following it, excluding fall
through", bullet 2). Fall through speaks of the address `next` of the instruction
that lexically follows. The predicates say what the text says of an instruction of
that kind; they are not the rule for any instruction, and do not say what else such
an instruction requires.

How the rules apply (§I.12.4.2.8.2, paragraph 2): "For the source and each target
of an instruction, consider each protected block, filter, or handler that encloses
that address. If all rules are satisfied for all enclosing protected blocks,
filters, or handlers, for the source of an instruction and all targets, then the
instruction is valid with respect to exception-handling." Each rule below is
therefore stated for every block of the table that encloses the address the rule
is about; a rule about a block that does not enclose that address holds.

**Partition I and Partition III.** For leave and for rethrow, sentences in the
descriptions of Partition III forbid more than the numbered rules of Partition I.
The numbered rules are each their own predicate; the sentences of Partition III are
three separately named predicates (`LeaveNotInFilterFinallyOrFault`,
`RethrowNotInEmbeddedHandler`, `RethrowNotInFilterWithinCatch`). Named combinations
put them together, so that a ruling changes which combination is used and nothing
else:

* leave (the library's F-020): `LeaveAllowed`, the rules of Partition I alone, is the
  working choice; `LeaveAllowedWithIII` adds the sentences of §III.3.34 and §III.3.35.
* rethrow (F-060, F-061): `RethrowAllowed`, the rule of Partition I with both
  sentences of Partition III, is the working choice; `RethrowAllowedPartitionI` is
  the rule alone, and `RethrowAllowedNoEmbedded` adds only the sentence of §III.4.24
  on embedded handlers.

For the branches, Partition III's reading is `BranchNoEntryIII` (F-073).

**Verdict.** A failure makes the instruction *invalid*: §I.12.4.2.8.2 speaks of
validity, §I.12.4.2.8.1 says "it is not valid" of entering a filter or handler by
fall through, and the Correctness paragraphs of the instructions' pages in
Partition III require that correct CIL obey these restrictions. For two of the
fall-through rules the text does not say (F-071). For rethrow and jmp the texts call
the result "undefined" (F-080). For leave, the Verifiability paragraph of §III.3.46
says only "See §III.1.8 for details" (the library's F-004).

Reconciled from two drafts; the text follows author 1's. `HandlerEndsNormally` and
`RethrowNotInFilterWithinCatch` come from author 2's draft.
-/

namespace Codicil.Exceptions

open Codicil

variable {Tok : Type}

/-! ## §I.12.4.2.8.1 Fall through -/

/-- The classes of instruction that §I.12.4.2.8.1, paragraph 1 distinguishes. Which
class an instruction belongs to is given: "the ability of an instruction to fall
through can be determined purely by the type of the instruction" (note 1). -/
inductive FallThroughClass where
  /-- "I1 is not a control-flow instruction (i.e., the only way control flow could be
  altered by I1 would be if it threw an exception)." -/
  | notControlFlow
  /-- "I1 is a switch or conditional branch." -/
  | switchOrConditional
  /-- "I1 is a method call instruction." -/
  | methodCall
  /-- Every other control-flow instruction. Note 2 lists them: "unconditional
  branches, ret, jmp, leave(.s), endfinally, endfault, endfilter, throw, and
  rethrow". -/
  | otherControlFlow
  deriving DecidableEq, Repr

/-- "An instruction I1 is capable of fall through if one of the following is true":
it is not a control-flow instruction, a switch or conditional branch, or a method
call. A lookup; it is decidable. -/
def CapableOfFallThrough (c : FallThroughClass) : Prop := c ≠ .otherControlFlow

instance (c : FallThroughClass) : Decidable (CapableOfFallThrough c) := by
  unfold CapableOfFallThrough; infer_instance

/-- "Entry to filters or handlers can only be accomplished through the CLI exception
system; that is, it is not valid for control to fall through into such blocks. This
means filters and handlers cannot appear at the beginning of a method, …": no filter
or handler encloses the first instruction of the method, at address 0. -/
def NoFilterOrHandlerAtMethodStart (t : Table Tok) : Prop :=
  ∀ b ∈ t.blocks, b.IsFilterOrHandler → ¬ Encloses b 0

/-- `NoFilterOrHandlerAtMethodStart`, computed. -/
def noFilterOrHandlerAtMethodStart (t : Table Tok) : Bool :=
  t.blocks.all fun b => decide (b.IsFilterOrHandler → ¬ Encloses b 0)

theorem noFilterOrHandlerAtMethodStart_iff (t : Table Tok) :
    noFilterOrHandlerAtMethodStart t = true ↔ NoFilterOrHandlerAtMethodStart t := by
  simp only [noFilterOrHandlerAtMethodStart, NoFilterOrHandlerAtMethodStart, List.all_eq_true,
    decide_eq_true_eq]

/-- "… it is not valid for control to fall through into such blocks. This means
filters and handlers cannot appear … immediately following any instruction that can
cause control flow to fall through." For an instruction at `src` capable of fall
through, whose next instruction is at `next`: every filter or handler that encloses
`next` encloses `src`. -/
def NoFallThroughIntoFilterOrHandler (t : Table Tok) (src next : Nat) : Prop :=
  ∀ b ∈ t.blocks, b.IsFilterOrHandler → Encloses b next → Encloses b src

/-- `NoFallThroughIntoFilterOrHandler`, computed. -/
def noFallThroughIntoFilterOrHandler (t : Table Tok) (src next : Nat) : Bool :=
  t.blocks.all fun b => decide (b.IsFilterOrHandler → Encloses b next → Encloses b src)

theorem noFallThroughIntoFilterOrHandler_iff (t : Table Tok) (src next : Nat) :
    noFallThroughIntoFilterOrHandler t src next = true ↔
      NoFallThroughIntoFilterOrHandler t src next := by
  simp only [noFallThroughIntoFilterOrHandler, NoFallThroughIntoFilterOrHandler, List.all_eq_true,
    decide_eq_true_eq]

/-- "Entry to protected blocks can be accomplished by fall-through, at which time the
evaluation stack shall be empty." For an instruction at `src` capable of fall
through: if some protected block encloses `next` and not `src`, the evaluation
stack after the instruction is empty. Whether it is empty is given (`stackEmpty`).
No such condition is put on a branch (F-072). -/
def FallThroughEntryStackEmpty (t : Table Tok) (src next : Nat) (stackEmpty : Bool) : Prop :=
  ∀ b ∈ t.blocks, b.IsProtected → Encloses b next → ¬ Encloses b src → stackEmpty = true

/-- `FallThroughEntryStackEmpty`, computed. -/
def fallThroughEntryStackEmpty (t : Table Tok) (src next : Nat) (stackEmpty : Bool) : Bool :=
  t.blocks.all fun b =>
    decide (b.IsProtected → Encloses b next → ¬ Encloses b src → stackEmpty = true)

theorem fallThroughEntryStackEmpty_iff (t : Table Tok) (src next : Nat) (stackEmpty : Bool) :
    fallThroughEntryStackEmpty t src next stackEmpty = true ↔
      FallThroughEntryStackEmpty t src next stackEmpty := by
  simp only [fallThroughEntryStackEmpty, FallThroughEntryStackEmpty, List.all_eq_true,
    decide_eq_true_eq]

/-- "Exit from protected blocks, filters, or handlers cannot be accomplished via fall
through." For an instruction at `src` capable of fall through: every block that
encloses `src` encloses `next`. -/
def NoFallThroughExit (t : Table Tok) (src next : Nat) : Prop :=
  ∀ b ∈ t.blocks, Encloses b src → Encloses b next

/-- `NoFallThroughExit`, computed. -/
def noFallThroughExit (t : Table Tok) (src next : Nat) : Bool :=
  t.blocks.all fun b => decide (Encloses b src → Encloses b next)

theorem noFallThroughExit_iff (t : Table Tok) (src next : Nat) :
    noFallThroughExit t src next = true ↔ NoFallThroughExit t src next := by
  simp only [noFallThroughExit, NoFallThroughExit, List.all_eq_true, decide_eq_true_eq]

/-- The rules on fall through for one instruction: they bind an instruction capable
of fall through. (`NoFilterOrHandlerAtMethodStart` binds the method.) -/
def FallThroughAllowed (t : Table Tok) (cls : FallThroughClass) (src next : Nat)
    (stackEmpty : Bool) : Prop :=
  CapableOfFallThrough cls →
    NoFallThroughIntoFilterOrHandler t src next ∧ FallThroughEntryStackEmpty t src next stackEmpty ∧
      NoFallThroughExit t src next

/-- `FallThroughAllowed`, computed. -/
def fallThroughAllowed (t : Table Tok) (cls : FallThroughClass) (src next : Nat)
    (stackEmpty : Bool) : Bool :=
  !decide (CapableOfFallThrough cls) ||
    (noFallThroughIntoFilterOrHandler t src next && fallThroughEntryStackEmpty t src next stackEmpty &&
      noFallThroughExit t src next)

theorem fallThroughAllowed_iff (t : Table Tok) (cls : FallThroughClass) (src next : Nat)
    (stackEmpty : Bool) :
    fallThroughAllowed t cls src next stackEmpty = true ↔
      FallThroughAllowed t cls src next stackEmpty := by
  unfold fallThroughAllowed FallThroughAllowed
  by_cases h : CapableOfFallThrough cls
  · simp [h, noFallThroughIntoFilterOrHandler_iff, fallThroughEntryStackEmpty_iff,
      noFallThroughExit_iff, and_assoc]
  · simp [h]

/-! ## §I.12.4.2.8.2.1 throw (and all CIL instructions not listed below)

"source 1. There are no source restrictions. target 1. There are no target
restrictions." -/

/-- The source rule of throw and of every instruction not listed below: none. -/
def ThrowSource (_t : Table Tok) (_src : Nat) : Prop := True

/-- The target rule of throw and of every instruction not listed below: none. -/
def ThrowTarget (_t : Table Tok) (_src _tgt : Nat) : Prop := True

/-! ## §I.12.4.2.8.2.2 rethrow -/

/-- rethrow, source rule 1: "Shall be enclosed in a catch handler". Some catch
handler encloses the source. The note after the rule says "The catch handler need
not be the innermost enclosing exception-handling block"; whether a rethrow may
stand in a handler or a filter between them is F-060 and F-061, and the working
choice (`RethrowAllowed`) adds the sentences of Partition III to this rule. A
filtered handler is not a catch handler here (F-074). Target: no restriction. -/
def RethrowSource (t : Table Tok) (src : Nat) : Prop :=
  ∃ b ∈ t.blocks, b.IsHandlerOf .catch ∧ Encloses b src

/-- `RethrowSource`, computed. -/
def rethrowSource (t : Table Tok) (src : Nat) : Bool :=
  t.blocks.any fun b => decide (b.IsHandlerOf .catch ∧ Encloses b src)

theorem rethrowSource_iff (t : Table Tok) (src : Nat) :
    rethrowSource t src = true ↔ RethrowSource t src := by
  simp [rethrowSource, RethrowSource]

/-! ## §I.12.4.2.8.2.3 ret -/

/-- ret, source rule 1: "Shall not be enclosed in any protected block, filter, or
handler." Target: no restriction. -/
def RetSource (t : Table Tok) (src : Nat) : Prop := ¬ WithinAnyBlock t src

/-- `RetSource`, computed. -/
def retSource (t : Table Tok) (src : Nat) : Bool := !withinAnyBlock t src

theorem retSource_iff (t : Table Tok) (src : Nat) : retSource t src = true ↔ RetSource t src := by
  simp [retSource, RetSource, ← withinAnyBlock_iff]

/-! ## §I.12.4.2.8.2.4 jmp -/

/-- jmp, source rule 1: "Shall not be enclosed in any protected block, filter, or
handler". Target: no restriction. §III.3.37 says that if it is, "results are
undefined" (F-080). -/
def JmpSource (t : Table Tok) (src : Nat) : Prop := ¬ WithinAnyBlock t src

/-- `JmpSource`, computed. -/
def jmpSource (t : Table Tok) (src : Nat) : Bool := !withinAnyBlock t src

theorem jmpSource_iff (t : Table Tok) (src : Nat) : jmpSource t src = true ↔ JmpSource t src := by
  simp [jmpSource, JmpSource, ← withinAnyBlock_iff]

/-! ## §I.12.4.2.8.2.5 endfilter -/

/-- endfilter, source rule 1: "Shall appear as the lexically last instruction in the
filter." Some filter encloses the source, and the instruction that follows the
endfilter (at `next`, given) is the end of that filter. Target: no restriction. -/
def EndfilterSource (t : Table Tok) (src next : Nat) : Prop :=
  ∃ b ∈ t.blocks, b.IsFilter ∧ Encloses b src ∧ next = b.region.stop

/-- `EndfilterSource`, computed. -/
def endfilterSource (t : Table Tok) (src next : Nat) : Bool :=
  t.blocks.any fun b => decide (b.IsFilter ∧ Encloses b src ∧ next = b.region.stop)

theorem endfilterSource_iff (t : Table Tok) (src next : Nat) :
    endfilterSource t src next = true ↔ EndfilterSource t src next := by
  simp [endfilterSource, EndfilterSource]

/-! ## §I.12.4.2.8.2.6 endfinally/endfault -/

/-- endfinally/endfault, source rule 1: "The innermost enclosing protected block,
filter, or handler shall be a finally or fault handler" (F-075). Target: no
restriction. -/
def EndfinallySource (t : Table Tok) (src : Nat) : Prop :=
  ∃ b ∈ t.blocks, InnermostEnclosing t src b ∧ (b.IsHandlerOf .finally ∨ b.IsHandlerOf .fault)

/-- `EndfinallySource`, computed. -/
def endfinallySource (t : Table Tok) (src : Nat) : Bool :=
  t.blocks.any fun b =>
    innermostEnclosing t src b && decide (b.IsHandlerOf .finally ∨ b.IsHandlerOf .fault)

theorem endfinallySource_iff (t : Table Tok) (src : Nat) :
    endfinallySource t src = true ↔ EndfinallySource t src := by
  simp [endfinallySource, EndfinallySource, innermostEnclosing_iff]

/-! ## §I.12.4.2.8.2.7 Branches (br, br.s, conditional branches, switch)

"The target of br, br.s, and the conditional branches, is the address specified.
The targets of switch are all of the addresses specified in the jump table." Each
rule is stated for one target; `BranchAllowed` takes them all. Since the conditional
branches and switch can fall through, they also obey the rules for fall through
(the second note). -/

/-- Branch source rule 1: "If the source of the branch is within a protected block,
filter, or handler, the target(s) shall be within the same protected block, filter,
or handler". -/
def BranchSource (t : Table Tok) (src tgt : Nat) : Prop :=
  ∀ b ∈ t.blocks, Encloses b src → Encloses b tgt

/-- `BranchSource`, computed. -/
def branchSource (t : Table Tok) (src tgt : Nat) : Bool :=
  t.blocks.all fun b => decide (Encloses b src → Encloses b tgt)

theorem branchSource_iff (t : Table Tok) (src tgt : Nat) :
    branchSource t src tgt = true ↔ BranchSource t src tgt := by
  simp only [branchSource, BranchSource, List.all_eq_true, decide_eq_true_eq]

/-- Branch target rule 1: "If any target of the branch is within a protected block,
except the first instruction of that protected block, the source shall be within the
same protected block." (F-073, F-072.) -/
def BranchTarget1 (t : Table Tok) (src tgt : Nat) : Prop :=
  ∀ b ∈ t.blocks, b.IsProtected → Encloses b tgt → ¬ IsFirstInstruction tgt b → Encloses b src

/-- `BranchTarget1`, computed. -/
def branchTarget1 (t : Table Tok) (src tgt : Nat) : Bool :=
  t.blocks.all fun b =>
    decide (b.IsProtected → Encloses b tgt → ¬ IsFirstInstruction tgt b → Encloses b src)

theorem branchTarget1_iff (t : Table Tok) (src tgt : Nat) :
    branchTarget1 t src tgt = true ↔ BranchTarget1 t src tgt := by
  simp only [branchTarget1, BranchTarget1, List.all_eq_true, decide_eq_true_eq]

/-- Branch target rule 2: "If any target of the branch is within a filter or handler,
the source shall be within the same filter or handler." -/
def BranchTarget2 (t : Table Tok) (src tgt : Nat) : Prop :=
  ∀ b ∈ t.blocks, b.IsFilterOrHandler → Encloses b tgt → Encloses b src

/-- `BranchTarget2`, computed. -/
def branchTarget2 (t : Table Tok) (src tgt : Nat) : Bool :=
  t.blocks.all fun b => decide (b.IsFilterOrHandler → Encloses b tgt → Encloses b src)

theorem branchTarget2_iff (t : Table Tok) (src tgt : Nat) :
    branchTarget2 t src tgt = true ↔ BranchTarget2 t src tgt := by
  simp only [branchTarget2, BranchTarget2, List.all_eq_true, decide_eq_true_eq]

/-- The rules for a branch at `src` with targets `tgts`. -/
def BranchAllowed (t : Table Tok) (src : Nat) (tgts : List Nat) : Prop :=
  ∀ tgt ∈ tgts, BranchSource t src tgt ∧ BranchTarget1 t src tgt ∧ BranchTarget2 t src tgt

/-- `BranchAllowed`, computed. -/
def branchAllowed (t : Table Tok) (src : Nat) (tgts : List Nat) : Bool :=
  tgts.all fun tgt => branchSource t src tgt && branchTarget1 t src tgt && branchTarget2 t src tgt

theorem branchAllowed_iff (t : Table Tok) (src : Nat) (tgts : List Nat) :
    branchAllowed t src tgts = true ↔ BranchAllowed t src tgts := by
  simp [branchAllowed, BranchAllowed, branchSource_iff, branchTarget1_iff, branchTarget2_iff,
    and_assoc]

/-! ## §I.12.4.2.8.2.8 leave and leave.s

"The target of leave(.s) is the address specified by leave(.s)." -/

/-- Leave source rule 1: "If the source is within a filter, fault handler, or finally
handler, the target shall be within the same filter, fault handler, or finally
handler." So a leave cannot exit a filter, although §III.3.46 says leave "can be used
to exit a try, filter, or catch block" (the library's F-010, whose working choice
this follows). Whether a leave may stay within such a block is the library's F-020;
this rule follows its working choice, and `LeaveNotInFilterFinallyOrFault` states
the other reading. -/
def LeaveSource1 (t : Table Tok) (src tgt : Nat) : Prop :=
  ∀ b ∈ t.blocks, (b.IsFilter ∨ b.IsHandlerOf .fault ∨ b.IsHandlerOf .finally) →
    Encloses b src → Encloses b tgt

/-- `LeaveSource1`, computed. -/
def leaveSource1 (t : Table Tok) (src tgt : Nat) : Bool :=
  t.blocks.all fun b =>
    decide ((b.IsFilter ∨ b.IsHandlerOf .fault ∨ b.IsHandlerOf .finally) →
      Encloses b src → Encloses b tgt)

theorem leaveSource1_iff (t : Table Tok) (src tgt : Nat) :
    leaveSource1 t src tgt = true ↔ LeaveSource1 t src tgt := by
  simp only [leaveSource1, LeaveSource1, List.all_eq_true, decide_eq_true_eq]

/-- What leave source rules 2 and 3 have in common: the target is within an
enclosing protected block of `b` (F-076), is the first instruction of a protected
block disjoint from `b` (the library's F-005), or is not within any protected
block. -/
def LeaveOutward (t : Table Tok) (b : Block Tok) (tgt : Nat) : Prop :=
  (∃ q ∈ t.blocks, EnclosingProtected b q ∧ Encloses q tgt) ∨
    (∃ q ∈ t.blocks, DisjointProtected b q ∧ IsFirstInstruction tgt q) ∨
    ¬ WithinAnyProtected t tgt

/-- `LeaveOutward`, computed. -/
def leaveOutward (t : Table Tok) (b : Block Tok) (tgt : Nat) : Bool :=
  (t.blocks.any fun q => enclosingProtected b q && decide (Encloses q tgt)) ||
    (t.blocks.any fun q => disjointProtected b q && decide (IsFirstInstruction tgt q)) ||
    !withinAnyProtected t tgt

theorem leaveOutward_iff (t : Table Tok) (b : Block Tok) (tgt : Nat) :
    leaveOutward t b tgt = true ↔ LeaveOutward t b tgt := by
  simp [leaveOutward, LeaveOutward, enclosingProtected_iff, disjointProtected_iff,
    ← withinAnyProtected_iff, or_assoc]

/-- Leave source rule 2: "If the source is within a protected block, the target shall
be within the same protected block, within an enclosing protected block, the first
instruction of a disjoint protected block, or not within any protected block." -/
def LeaveSource2 (t : Table Tok) (src tgt : Nat) : Prop :=
  ∀ b ∈ t.blocks, b.IsProtected → Encloses b src → Encloses b tgt ∨ LeaveOutward t b tgt

/-- `LeaveSource2`, computed. -/
def leaveSource2 (t : Table Tok) (src tgt : Nat) : Bool :=
  t.blocks.all fun b =>
    !decide (b.IsProtected ∧ Encloses b src) || decide (Encloses b tgt) || leaveOutward t b tgt

theorem leaveSource2_iff (t : Table Tok) (src tgt : Nat) :
    leaveSource2 t src tgt = true ↔ LeaveSource2 t src tgt := by
  simp only [leaveSource2, LeaveSource2, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, leaveOutward_iff]
  constructor
  · intro h b hb h1 h2
    rcases h b hb with (h3 | h3) | h3
    · exact absurd ⟨h1, h2⟩ h3
    · exact .inl h3
    · exact .inr h3
  · intro h b hb
    by_cases h1 : b.IsProtected ∧ Encloses b src
    · rcases h b hb h1.1 h1.2 with h3 | h3
      · exact .inl (.inr h3)
      · exact .inr h3
    · exact .inl (.inl h1)

/-- Leave source rule 3: "If the source is within a catch handler or filtered
handler, the target shall be within the same catch handler or filtered handler,
within the associated protected block, within a protected block that encloses the
catch handler or filtered handler, the first instruction of a disjoint protected
block, or not within any protected block." (F-077; the library's F-005.) The
permission of §III.3.46 to reach any instruction of the associated try block does
not override the rules for the other enclosing blocks (F-078). -/
def LeaveSource3 (t : Table Tok) (src tgt : Nat) : Prop :=
  ∀ b ∈ t.blocks, b.IsCatchOrFiltered → Encloses b src →
    Encloses b tgt ∨ Within tgt b.associatedProtected ∨ LeaveOutward t b tgt

/-- `LeaveSource3`, computed. -/
def leaveSource3 (t : Table Tok) (src tgt : Nat) : Bool :=
  t.blocks.all fun b =>
    !decide (b.IsCatchOrFiltered ∧ Encloses b src) || decide (Encloses b tgt) ||
      decide (Within tgt b.associatedProtected) || leaveOutward t b tgt

theorem leaveSource3_iff (t : Table Tok) (src tgt : Nat) :
    leaveSource3 t src tgt = true ↔ LeaveSource3 t src tgt := by
  simp only [leaveSource3, LeaveSource3, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, leaveOutward_iff]
  constructor
  · intro h b hb h1 h2
    rcases h b hb with ((h3 | h3) | h3) | h3
    · exact absurd ⟨h1, h2⟩ h3
    · exact .inl h3
    · exact .inr (.inl h3)
    · exact .inr (.inr h3)
  · intro h b hb
    by_cases h1 : b.IsCatchOrFiltered ∧ Encloses b src
    · rcases h b hb h1.1 h1.2 with h3 | h3 | h3
      · exact .inl (.inl (.inr h3))
      · exact .inl (.inr h3)
      · exact .inr h3
    · exact .inl (.inl (.inl h1))

/-- Leave target rule 1: "If the target is within a filter or handler, the source
shall be within the same filter or handler." -/
def LeaveTarget1 (t : Table Tok) (src tgt : Nat) : Prop :=
  ∀ b ∈ t.blocks, b.IsFilterOrHandler → Encloses b tgt → Encloses b src

/-- `LeaveTarget1`, computed. -/
def leaveTarget1 (t : Table Tok) (src tgt : Nat) : Bool :=
  t.blocks.all fun b => decide (b.IsFilterOrHandler → Encloses b tgt → Encloses b src)

theorem leaveTarget1_iff (t : Table Tok) (src tgt : Nat) :
    leaveTarget1 t src tgt = true ↔ LeaveTarget1 t src tgt := by
  simp only [leaveTarget1, LeaveTarget1, List.all_eq_true, decide_eq_true_eq]

/-- Leave target rule 2: "If the target is within a protected block, except the first
instruction of that protected block, the source shall be within the same protected
block, or within the associated catch handler or filtered handler." (F-077.) -/
def LeaveTarget2 (t : Table Tok) (src tgt : Nat) : Prop :=
  ∀ b ∈ t.blocks, b.IsProtected → Encloses b tgt → ¬ IsFirstInstruction tgt b →
    Encloses b src ∨ ∃ h ∈ t.blocks, AssociatedCatchOrFiltered b h ∧ Encloses h src

/-- `LeaveTarget2`, computed. -/
def leaveTarget2 (t : Table Tok) (src tgt : Nat) : Bool :=
  t.blocks.all fun b =>
    !decide (b.IsProtected ∧ Encloses b tgt ∧ ¬ IsFirstInstruction tgt b) ||
      decide (Encloses b src) ||
      t.blocks.any fun h => decide (AssociatedCatchOrFiltered b h ∧ Encloses h src)

theorem leaveTarget2_iff (t : Table Tok) (src tgt : Nat) :
    leaveTarget2 t src tgt = true ↔ LeaveTarget2 t src tgt := by
  simp only [leaveTarget2, LeaveTarget2, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, List.any_eq_true]
  constructor
  · intro h b hb h1 h2 h3
    rcases h b hb with (h4 | h4) | h4
    · exact absurd ⟨h1, h2, h3⟩ h4
    · exact .inl h4
    · exact .inr h4
  · intro h b hb
    by_cases h1 : b.IsProtected ∧ Encloses b tgt ∧ ¬ IsFirstInstruction tgt b
    · rcases h b hb h1.1 h1.2.1 h1.2.2 with h4 | h4
      · exact .inl (.inr h4)
      · exact .inr h4
    · exact .inl (.inl h1)

/-- The rules of Partition I for a leave at `src` with target `tgt`: the working
choice (the library's F-020; F-078). -/
def LeaveAllowed (t : Table Tok) (src tgt : Nat) : Prop :=
  LeaveSource1 t src tgt ∧ LeaveSource2 t src tgt ∧ LeaveSource3 t src tgt ∧
    LeaveTarget1 t src tgt ∧ LeaveTarget2 t src tgt

/-- `LeaveAllowed`, computed. -/
def leaveAllowed (t : Table Tok) (src tgt : Nat) : Bool :=
  leaveSource1 t src tgt && leaveSource2 t src tgt && leaveSource3 t src tgt &&
    leaveTarget1 t src tgt && leaveTarget2 t src tgt

theorem leaveAllowed_iff (t : Table Tok) (src tgt : Nat) :
    leaveAllowed t src tgt = true ↔ LeaveAllowed t src tgt := by
  simp only [leaveAllowed, LeaveAllowed, Bool.and_eq_true, leaveSource1_iff, leaveSource2_iff,
    leaveSource3_iff, leaveTarget1_iff, leaveTarget2_iff, and_assoc]

/-! ## What Partition III adds

The pages of Partition III for the control-flow instructions restate the
restrictions of Partition I, mostly more briefly. Where they agree, nothing is
added here. One page adds a restriction on an instruction that §I.12.4.2.8.2.1 puts
under no restriction: tail. (§III.2.4). §II.19.5 and §II.19.6 add one on how a
finally or fault handler ends. Where a page forbids more than Partition I, the
sentence is stated as its own predicate, below. The two on rethrow are part of the
working choice; the one on leave and the one on branches are not. -/

/-- tail. call, calli or callvirt: "The tail. call (or calli or callvirt) instruction
cannot be used to transfer control out of a try, filter, catch, or finally block.
See Partition I." (§III.2.4, Description.) Partition I reaches the same end through
the rule for ret: "Since the tail. prefix on an instruction requires that that
instruction be followed by ret, tail calls are not allowed from within protected
blocks, filters, or handlers." (§I.12.4.2.8.2.3, second note.) The source of a tail.
call is within no protected block, filter or handler. -/
def TailCallSource (t : Table Tok) (src : Nat) : Prop := ¬ WithinAnyBlock t src

/-- `TailCallSource`, computed. -/
def tailCallSource (t : Table Tok) (src : Nat) : Bool := !withinAnyBlock t src

theorem tailCallSource_iff (t : Table Tok) (src : Nat) :
    tailCallSource t src = true ↔ TailCallSource t src := by
  simp [tailCallSource, TailCallSource, ← withinAnyBlock_iff]

/-- How a finally or fault handler ends: "The last possible CIL instruction that can be
executed in a finally handler shall be endfinally." (§II.19.5; §II.19.6 says the
same of a fault handler and endfault.) Read as binding each normal completion
(F-079): where execution of a finally or fault handler returns control to the
exception mechanism at the instruction at `src` (`completes`, given), that
instruction is endfinally or endfault (`isEndfinally`, given; the two are one
opcode, §III.3.35), and it obeys the rule for endfinally. A path that ends by throw
is not a completion, and needs no endfinally. From author 2's draft. -/
def HandlerEndsNormally (t : Table Tok) (src : Nat) (completes isEndfinally : Bool) : Prop :=
  completes = true → isEndfinally = true ∧ EndfinallySource t src

/-- `HandlerEndsNormally`, computed. -/
def handlerEndsNormally (t : Table Tok) (src : Nat) (completes isEndfinally : Bool) : Bool :=
  !completes || (isEndfinally && endfinallySource t src)

theorem handlerEndsNormally_iff (t : Table Tok) (src : Nat) (completes isEndfinally : Bool) :
    handlerEndsNormally t src completes isEndfinally = true ↔
      HandlerEndsNormally t src completes isEndfinally := by
  cases completes <;> cases isEndfinally <;>
    simp [handlerEndsNormally, HandlerEndsNormally, endfinallySource_iff]

/-! ### The sentences of Partition III that forbid more than Partition I

Each is a separate predicate, so that a ruling can add it to the rules of
Partition I or leave it out. The two on rethrow are part of the working choice
(F-060, F-061); the one on leave is not (the library's F-020). -/

/-- "In particular, it is not valid to execute a ret or leave instruction within a
filter block." (§III.3.34.) "In particular, it is not valid to “fall out” of a
finally (or fault) block or to execute a ret or leave instruction within a finally
(or fault) block." (§III.3.35.) No filter, finally handler or fault handler encloses
the source of a leave. The other reading of the library's F-020; not part of the
working choice.

Two things bear on F-020. First, each of the two sentences begins "In particular,"
and follows a sentence about control being transferred *out of* the block: "Control
cannot be transferred out of a filter block except through the use of a throw
instruction or executing the final endfilter instruction." (§III.3.34), and the same
of a finally or fault block (§III.3.35). Second, §I.12.4.2.7 allows an exception
entry to be nested within a finally or fault handler: only a filter may not enclose
one. A protected block cannot be exited by fall through (§I.12.4.2.8.1), by a branch
(branch source rule 1) or by ret (ret source rule 1). So the only instruction that
can exit, without throwing, a protected block nested within a finally handler is a
leave whose source is also within that finally handler and, by leave source rule 1,
whose target is within it too. Under this reading no such leave is valid
(`Examples.q8_nested_withIII`). -/
def LeaveNotInFilterFinallyOrFault (t : Table Tok) (src : Nat) : Prop :=
  ∀ b ∈ t.blocks, (b.IsFilter ∨ b.IsHandlerOf .finally ∨ b.IsHandlerOf .fault) → ¬ Encloses b src

/-- `LeaveNotInFilterFinallyOrFault`, computed. -/
def leaveNotInFilterFinallyOrFault (t : Table Tok) (src : Nat) : Bool :=
  t.blocks.all fun b =>
    decide ((b.IsFilter ∨ b.IsHandlerOf .finally ∨ b.IsHandlerOf .fault) → ¬ Encloses b src)

theorem leaveNotInFilterFinallyOrFault_iff (t : Table Tok) (src : Nat) :
    leaveNotInFilterFinallyOrFault t src = true ↔ LeaveNotInFilterFinallyOrFault t src := by
  simp only [leaveNotInFilterFinallyOrFault, LeaveNotInFilterFinallyOrFault, List.all_eq_true,
    decide_eq_true_eq]

/-- "Correct CIL uses this instruction only within the body of a catch handler (not of
any exception handlers embedded within that catch handler)." (§III.4.24,
Correctness.) Some catch handler encloses the source, and no other handler whose
region lies within that catch handler's region encloses the source. A protected
block is not a handler, so a rethrow within a protected block nested in the catch
handler satisfies it. Part of the working choice of F-060: the rule of Partition I
says only "Shall be enclosed in a catch handler", what allows the embedded case is a
note, and notes are informative (§I.4.2). -/
def RethrowNotInEmbeddedHandler (t : Table Tok) (src : Nat) : Prop :=
  ∃ c ∈ t.blocks, c.IsHandlerOf .catch ∧ Encloses c src ∧
    ∀ h ∈ t.blocks, h.IsHandler → h.index ≠ c.index → RegionWithin h.region c.region →
      ¬ Encloses h src

/-- `RethrowNotInEmbeddedHandler`, computed. -/
def rethrowNotInEmbeddedHandler (t : Table Tok) (src : Nat) : Bool :=
  t.blocks.any fun c =>
    decide (c.IsHandlerOf .catch ∧ Encloses c src) &&
      t.blocks.all fun h =>
        !(decide (h.IsHandler ∧ h.index ≠ c.index) && regionWithin h.region c.region) ||
          decide (¬ Encloses h src)

theorem rethrowNotInEmbeddedHandler_iff (t : Table Tok) (src : Nat) :
    rethrowNotInEmbeddedHandler t src = true ↔ RethrowNotInEmbeddedHandler t src := by
  simp only [rethrowNotInEmbeddedHandler, RethrowNotInEmbeddedHandler, List.any_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, and_assoc]
  constructor
  · rintro ⟨c, hc, h1, h2, h3⟩
    refine ⟨c, hc, h1, h2, fun h hh hk hne hw => ?_⟩
    rcases h3 h hh with (h4 | h4) | h4
    · exact absurd ⟨hk, hne⟩ h4
    · rw [← regionWithin_iff] at hw; simp [hw] at h4
    · exact h4
  · rintro ⟨c, hc, h1, h2, h3⟩
    refine ⟨c, hc, h1, h2, fun h hh => ?_⟩
    by_cases hk : h.IsHandler ∧ h.index ≠ c.index
    · by_cases hw : regionWithin h.region c.region = true
      · exact .inr (h3 h hh hk.1 hk.2 ((regionWithin_iff _ _).1 hw))
      · exact .inl (.inr (by simpa using hw))
    · exact .inl (.inl hk)

/-- A rethrow is not within a filter that lies within the catch handler: for every
catch handler that encloses the source, no filter whose region lies within that
catch handler's region encloses the source. A filter is not the body of the catch
handler, and §III.3.34 names only throw and endfilter as the ways out of a filter.
Part of the working choice of F-061, which rests on no decisive text and is taken
under a convention proposed to the maintainer and not yet approved (the reading that
accepts less). From author 2's draft, where it was part of a combined predicate. -/
def RethrowNotInFilterWithinCatch (t : Table Tok) (src : Nat) : Prop :=
  ∀ c ∈ t.blocks, c.IsHandlerOf .catch → Encloses c src →
    ∀ f ∈ t.blocks, f.IsFilter → RegionWithin f.region c.region → ¬ Encloses f src

/-- `RethrowNotInFilterWithinCatch`, computed. -/
def rethrowNotInFilterWithinCatch (t : Table Tok) (src : Nat) : Bool :=
  t.blocks.all fun c =>
    !decide (c.IsHandlerOf .catch ∧ Encloses c src) ||
      t.blocks.all fun f =>
        !(decide f.IsFilter && regionWithin f.region c.region) || decide (¬ Encloses f src)

theorem rethrowNotInFilterWithinCatch_iff (t : Table Tok) (src : Nat) :
    rethrowNotInFilterWithinCatch t src = true ↔ RethrowNotInFilterWithinCatch t src := by
  simp only [rethrowNotInFilterWithinCatch, RethrowNotInFilterWithinCatch, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    decide_eq_true_eq]
  constructor
  · intro h c hc h1 h2 f hf h3 h4
    rcases h c hc with h5 | h5
    · exact absurd ⟨h1, h2⟩ h5
    · rcases h5 f hf with (h6 | h6) | h6
      · exact absurd h3 h6
      · rw [← regionWithin_iff] at h4; simp [h4] at h6
      · exact h6
  · intro h c hc
    by_cases h1 : c.IsHandlerOf .catch ∧ Encloses c src
    · refine .inr fun f hf => ?_
      by_cases h3 : f.IsFilter
      · by_cases h4 : regionWithin f.region c.region = true
        · exact .inr (h c hc h1.1 h1.2 f hf h3 ((regionWithin_iff _ _).1 h4))
        · exact .inl (.inr (by simpa using h4))
      · exact .inl (.inl h3)
    · exact .inl h1

/-- "Control transfers into and out of try, catch, filter, and finally blocks cannot be
performed by this instruction." (§III.3.15, Description, and the same sentence for
the conditional branches and switch.) Read literally, with no exception for the
first instruction of a protected block: every block that encloses the target
encloses the source. (The transfers "out of" are `BranchSource`.) The other reading
of F-073; not part of the working choice. -/
def BranchNoEntryIII (t : Table Tok) (src tgt : Nat) : Prop :=
  ∀ b ∈ t.blocks, Encloses b tgt → Encloses b src

/-- `BranchNoEntryIII`, computed. -/
def branchNoEntryIII (t : Table Tok) (src tgt : Nat) : Bool :=
  t.blocks.all fun b => decide (Encloses b tgt → Encloses b src)

theorem branchNoEntryIII_iff (t : Table Tok) (src tgt : Nat) :
    branchNoEntryIII t src tgt = true ↔ BranchNoEntryIII t src tgt := by
  simp only [branchNoEntryIII, BranchNoEntryIII, List.all_eq_true, decide_eq_true_eq]

/-! ### The two combinations for leave and for rethrow -/

/-- The rule of Partition I alone for a rethrow at `src`: the other reading of F-060,
and with it of F-061. -/
def RethrowAllowedPartitionI (t : Table Tok) (src : Nat) : Prop := RethrowSource t src

/-- `RethrowAllowedPartitionI`, computed. -/
def rethrowAllowedPartitionI (t : Table Tok) (src : Nat) : Bool := rethrowSource t src

theorem rethrowAllowedPartitionI_iff (t : Table Tok) (src : Nat) :
    rethrowAllowedPartitionI t src = true ↔ RethrowAllowedPartitionI t src :=
  rethrowSource_iff t src

/-- The rule of Partition I for a rethrow with the sentence of §III.4.24 on embedded
handlers added, and not the one on filters: the working choice of F-060 with the
other reading of F-061. -/
def RethrowAllowedNoEmbedded (t : Table Tok) (src : Nat) : Prop :=
  RethrowSource t src ∧ RethrowNotInEmbeddedHandler t src

/-- `RethrowAllowedNoEmbedded`, computed. -/
def rethrowAllowedNoEmbedded (t : Table Tok) (src : Nat) : Bool :=
  rethrowSource t src && rethrowNotInEmbeddedHandler t src

theorem rethrowAllowedNoEmbedded_iff (t : Table Tok) (src : Nat) :
    rethrowAllowedNoEmbedded t src = true ↔ RethrowAllowedNoEmbedded t src := by
  simp only [rethrowAllowedNoEmbedded, RethrowAllowedNoEmbedded, Bool.and_eq_true,
    rethrowSource_iff, rethrowNotInEmbeddedHandler_iff]

/-- The rules for a rethrow at `src`: the rule of Partition I with both sentences of
Partition III added. The working choice (F-060, F-061). -/
def RethrowAllowed (t : Table Tok) (src : Nat) : Prop :=
  RethrowSource t src ∧ RethrowNotInEmbeddedHandler t src ∧ RethrowNotInFilterWithinCatch t src

/-- `RethrowAllowed`, computed. -/
def rethrowAllowed (t : Table Tok) (src : Nat) : Bool :=
  rethrowSource t src && rethrowNotInEmbeddedHandler t src && rethrowNotInFilterWithinCatch t src

theorem rethrowAllowed_iff (t : Table Tok) (src : Nat) :
    rethrowAllowed t src = true ↔ RethrowAllowed t src := by
  simp only [rethrowAllowed, RethrowAllowed, Bool.and_eq_true, rethrowSource_iff,
    rethrowNotInEmbeddedHandler_iff, rethrowNotInFilterWithinCatch_iff, and_assoc]

/-- The rules of Partition I for a leave, with the sentences of §III.3.34 and §III.3.35
added: the other reading of the library's F-020. -/
def LeaveAllowedWithIII (t : Table Tok) (src tgt : Nat) : Prop :=
  LeaveAllowed t src tgt ∧ LeaveNotInFilterFinallyOrFault t src

/-- `LeaveAllowedWithIII`, computed. -/
def leaveAllowedWithIII (t : Table Tok) (src tgt : Nat) : Bool :=
  leaveAllowed t src tgt && leaveNotInFilterFinallyOrFault t src

theorem leaveAllowedWithIII_iff (t : Table Tok) (src tgt : Nat) :
    leaveAllowedWithIII t src tgt = true ↔ LeaveAllowedWithIII t src tgt := by
  simp only [leaveAllowedWithIII, LeaveAllowedWithIII, Bool.and_eq_true, leaveAllowed_iff,
    leaveNotInFilterFinallyOrFault_iff]

/-! ## Sources -/

private def ftPara (s : String) : Place := std .I [12, 4, 2, 8, 1] s
private def cfIntro : Place :=
  std .I [12, 4, 2, 8, 2] "paragraph 2 (“For the source and each target of an instruction, \
    consider each protected block, filter, or handler that encloses that address.”)"

def flowStated : List (Stated FindingId) :=
  [ { declarations :=
        [ "Codicil.Exceptions.FallThroughClass"
        , "Codicil.Exceptions.CapableOfFallThrough" ]
      defines := "the instructions capable of fall through"
      cites :=
        [ ftPara "paragraph 1 and its three bullets"
        , ftPara "notes 1 and 2"
        , std .III [1, 8, 1, 1] "the paragraph beginning “With the exception of the \
            unconditional branch instructions, throw, rethrow, and ret”" ]
      leftOut := some "Which class an instruction belongs to is given, not defined here." }
  , { declarations := ["Codicil.Exceptions.NoFilterOrHandlerAtMethodStart"]
      defines := "no filter or handler encloses the first instruction of the method"
      cites :=
        [ ftPara "the paragraph “Entry to filters or handlers can only be accomplished through \
            the CLI exception system”, sentences 1 and 2"
        , std .III [1, 7, 1] "paragraph 1 (“The first instruction is at the first byte (lowest \
            address) of the instruction block.”)" ]
      onFail := some .invalid }
  , { declarations := ["Codicil.Exceptions.NoFallThroughIntoFilterOrHandler"]
      defines := "control does not fall through into a filter or handler"
      cites :=
        [ ftPara "the paragraph “Entry to filters or handlers can only be accomplished through \
            the CLI exception system”, sentences 1 and 2"
        , ftPara "the note after it (“a filter or handler cannot appear immediately following a \
            conditional branch”)"
        , std .I [12, 4] "restriction 1 (“Control transfer is never permitted to enter a catch \
            handler or finally clause (see §I.12.4.2) except through the exception handling \
            mechanism.”)"
        , std .III [3, 34] "Description (“Control cannot be transferred into a filter block \
            except through the exception mechanism.”)"
        , std .III [3, 35] "Description (“Control cannot be transferred into a finally (or fault \
            block) except through the exception mechanism.”)" ]
      onFail := some .invalid }
  , { declarations := ["Codicil.Exceptions.FallThroughEntryStackEmpty"]
      defines := "entry to a protected block by fall through is with an empty stack"
      cites :=
        [ ftPara "the paragraph “Entry to protected blocks can be accomplished by fall-through, \
            at which time the evaluation stack shall be empty.”" ]
      findings := [.fallThroughVerdict, .branchToTryStartStack]
      onFail := some .invalid }
  , { declarations := ["Codicil.Exceptions.NoFallThroughExit"]
      defines := "control does not leave a block by fall through"
      cites :=
        [ ftPara "the paragraph “Exit from protected blocks, filters, or handlers cannot be \
            accomplished via fall through.”"
        , std .III [3, 35] "Description (“it is not valid to “fall out” of a finally (or fault) \
            block”)" ]
      findings := [.fallThroughVerdict]
      onFail := some .invalid }
  , { declarations := ["Codicil.Exceptions.FallThroughAllowed"]
      defines := "the rules on fall through for one instruction"
      cites :=
        [ ftPara "paragraph 1, and the paragraphs on entry and exit"
        , std .I [12, 4, 2, 8, 2, 7] "the second note (“they shall also obey the rules for fall \
            through”)" ]
      findings := [.fallThroughVerdict]
      onFail := some .invalid }
  , { declarations := ["Codicil.Exceptions.ThrowSource", "Codicil.Exceptions.ThrowTarget"]
      defines := "throw and every instruction not listed: no restriction"
      cites :=
        [ std .I [12, 4, 2, 8, 2, 1] "source, rule 1; target, rule 1"
        , std .III [3, 34] "Description (out of a filter “through the use of a throw \
            instruction”)"
        , std .III [3, 35] "Description (out of a finally or fault block “through the use of a \
            throw instruction”)" ]
      findings := [.finallyLastInstruction] }
  , { declarations := ["Codicil.Exceptions.RethrowSource"]
      defines := "rethrow is enclosed in a catch handler"
      cites :=
        [ std .I [12, 4, 2, 8, 2, 2] "source, rule 1, and the note after it"
        , std .III [4, 24] "Description, sentence 1; Correctness" ]
      findings := [.rethrowEmbeddedHandler, .rethrowFilterInCatch, .rethrowFilteredHandler,
        .undefinedResults]
      onFail := some .invalid }
  , { declarations := ["Codicil.Exceptions.RetSource"]
      defines := "ret is enclosed in no protected block, filter or handler"
      cites :=
        [ std .I [12, 4, 2, 8, 2, 3] "source, rule 1, and the first note"
        , std .III [3, 57] "Description, the paragraph beginning “The ret instruction cannot be \
            used to transfer control out of a try, filter, catch, or finally block”; Correctness \
            (“Correct CIL obeys the control constraints describe above.”)"
        , std .III [3, 34] "Description (“it is not valid to execute a ret or leave instruction \
            within a filter block”)"
        , std .III [3, 35] "Description (“or to execute a ret or leave instruction within a \
            finally (or fault) block”)" ]
      onFail := some .invalid }
  , { declarations := ["Codicil.Exceptions.JmpSource"]
      defines := "jmp is enclosed in no protected block, filter or handler"
      cites :=
        [ std .I [12, 4, 2, 8, 2, 4] "source, rule 1"
        , std .III [3, 37] "Description (“If this is done, results are undefined.”); \
            Correctness" ]
      findings := [.undefinedResults]
      onFail := some .invalid }
  , { declarations := ["Codicil.Exceptions.EndfilterSource"]
      defines := "endfilter is the lexically last instruction of the filter enclosing it"
      cites :=
        [ std .I [12, 4, 2, 8, 2, 5] "source, rule 1, and the notes after it"
        , std .III [3, 34] "Description, the paragraph beginning “The entry point of a filter”; \
            Correctness" ]
      onFail := some .invalid }
  , { declarations := ["Codicil.Exceptions.EndfinallySource"]
      defines := "the innermost block enclosing endfinally/endfault is a finally or fault handler"
      cites :=
        [ std .I [12, 4, 2, 8, 2, 6] "source, rule 1"
        , std .III [3, 35] "Description (“An endfinally instruction can only appear lexically \
            within a finally block. … These same restrictions apply to the endfault instruction \
            and the fault block, mutatis mutandis.”); Correctness" ]
      findings := [.innermost]
      onFail := some .invalid }
  , { declarations := ["Codicil.Exceptions.BranchSource"]
      defines := "a branch from within a block targets the same block"
      cites :=
        [ std .I [12, 4, 2, 8, 2, 7] "source, rule 1"
        , cfIntro
        , std .III [3, 15] "Description (“out of”); Correctness" ]
      onFail := some .invalid }
  , { declarations := ["Codicil.Exceptions.BranchTarget1"]
      defines := "a branch into the middle of a protected block comes from within it"
      cites :=
        [ std .I [12, 4, 2, 8, 2, 7] "target, the definition of the target, and rule 1"
        , std .I [12, 4, 2, 8, 2, 7] "the first note (“Code can branch to the first instruction \
            of a protected block, but not into the middle of one.”)"
        , std .I [12, 4, 2, 8, 2, 9] "Examples 1 and 2"
        , cfIntro ]
      findings := [.branchIntoTry, .branchToTryStartStack]
      onFail := some .invalid }
  , { declarations := ["Codicil.Exceptions.BranchTarget2"]
      defines := "a branch into a filter or handler comes from within it"
      cites :=
        [ std .I [12, 4, 2, 8, 2, 7] "target, rule 2"
        , std .I [12, 4] "restriction 1"
        , std .III [3, 15] "Description (“into”); Correctness"
        , cfIntro ]
      onFail := some .invalid }
  , { declarations := ["Codicil.Exceptions.BranchAllowed"]
      defines := "the rules for a branch and all its targets"
      cites :=
        [ std .I [12, 4, 2, 8, 2, 7] "source, rule 1; target, the definition of the targets, and \
            rules 1 and 2"
        , cfIntro ]
      findings := [.branchIntoTry]
      onFail := some .invalid }
  , { declarations := ["Codicil.Exceptions.LeaveSource1"]
      defines := "a leave from within a filter, fault or finally handler stays within it \
        (the library's F-010 and F-020)"
      cites :=
        [ std .I [12, 4, 2, 8, 2, 8] "source, rule 1, and its note"
        , std .III [3, 46] "Description (“It is not valid to use a leave instruction to exit a \
            finally block.”)" ]
      elsewhere := [10, 20]
      onFail := some .invalid }
  , { declarations := ["Codicil.Exceptions.LeaveOutward", "Codicil.Exceptions.LeaveSource2"]
      defines := "where a leave from within a protected block may go (the library's F-005)"
      cites :=
        [ std .I [12, 4, 2, 8, 2, 8] "source, rule 2"
        , std .I [12, 4, 2, 8, 2, 9] "Example 4 (the protected region)"
        , std .III [3, 46] "Description (“The leave instruction can be used to exit multiple \
            nested blocks”)" ]
      findings := [.enclosingProtectedBlock]
      elsewhere := [5]
      onFail := some .invalid }
  , { declarations := ["Codicil.Exceptions.LeaveSource3"]
      defines := "where a leave from within a catch or filtered handler may go (the library's \
        F-005)"
      cites :=
        [ std .I [12, 4, 2, 8, 2, 8] "source, rule 3"
        , std .I [12, 4, 2, 8, 2, 9] "Examples 3 and 4 (the catch handlers)"
        , std .III [3, 46] "Description, the sentence beginning “To ease code generation”" ]
      findings := [.associatedHandler, .enclosingProtectedBlock, .associatedTryPermission]
      elsewhere := [5]
      onFail := some .invalid }
  , { declarations := ["Codicil.Exceptions.LeaveTarget1"]
      defines := "a leave into a filter or handler comes from within it"
      cites :=
        [ std .I [12, 4, 2, 8, 2, 8] "target, the definition of the target, and rule 1"
        , std .I [12, 4] "restriction 1"
        , cfIntro ]
      onFail := some .invalid }
  , { declarations := ["Codicil.Exceptions.LeaveTarget2"]
      defines := "a leave into the middle of a protected block comes from within it or its \
        associated catch or filtered handler"
      cites :=
        [ std .I [12, 4, 2, 8, 2, 8] "target, rule 2, and the two notes after it"
        , std .I [12, 4, 2, 8, 2, 9] "Examples 3 and 4 (the target rules)"
        , std .III [3, 46] "Description, the sentence beginning “To ease code generation”"
        , cfIntro ]
      findings := [.associatedHandler]
      onFail := some .invalid }
  , { declarations := ["Codicil.Exceptions.LeaveAllowed"]
      defines := "the rules of Partition I for a leave: the working choice of the library's \
        F-020"
      cites :=
        [ std .I [12, 4, 2, 8, 2, 8] "source, rules 1 to 3; target, rules 1 and 2"
        , cfIntro ]
      findings := [.associatedTryPermission]
      elsewhere := [4, 20]
      onFail := some .invalid }
  , { declarations := ["Codicil.Exceptions.TailCallSource"]
      defines := "a tail. call is enclosed in no protected block, filter or handler"
      cites :=
        [ std .III [2, 4] "Description (“The tail. call (or calli or callvirt) instruction cannot \
            be used to transfer control out of a try, filter, catch, or finally block.”); \
            Correctness (“Correct CIL obeys the control transfer constraints listed above.”)"
        , std .I [12, 4, 2, 8, 2, 3] "the second note" ]
      onFail := some .invalid }
  , { declarations := ["Codicil.Exceptions.HandlerEndsNormally"]
      defines := "a finally or fault handler completes normally only by endfinally/endfault"
      cites :=
        [ std .II [19, 5] "the sentence after the grammar"
        , std .II [19, 6] "the sentence after the grammar"
        , std .I [12, 4, 2, 8, 2, 6] "the second note"
        , std .III [3, 35] "Description (“Control cannot be transferred out of a finally (or \
            fault) block except through the use of a throw instruction or executing the \
            endfinally (or endfault) instruction.”; “Note that the endfault and endfinally \
            instructions are aliases”)" ]
      findings := [.finallyLastInstruction, .innermost]
      onFail := some .invalid
      leftOut := some "Where a handler completes normally, and which opcode is there, are given, \
        not computed: no analysis of paths is made here." }
  , { declarations :=
        [ "Codicil.Exceptions.LeaveNotInFilterFinallyOrFault"
        , "Codicil.Exceptions.LeaveAllowedWithIII" ]
      defines := "no leave within a filter, finally or fault handler: the other reading of the \
        library's F-020"
      cites :=
        [ std .III [3, 34] "Description (“In particular, it is not valid to execute a ret or \
            leave instruction within a filter block.”); Correctness"
        , std .III [3, 35] "Description (“or to execute a ret or leave instruction within a \
            finally (or fault) block”); Correctness"
        , std .I [12, 4, 2, 8, 2] "paragraph 2, the sentence in parentheses (“Obviously, the \
            instruction shall still follow all other validity rules.”)" ]
      elsewhere := [20]
      onFail := some .invalid }
  , { declarations := ["Codicil.Exceptions.RethrowNotInEmbeddedHandler"]
      defines := "rethrow not within a handler embedded in the catch handler: part of the working \
        choice of F-060"
      cites :=
        [ std .III [4, 24] "Correctness, sentence 1"
        , std .I [4, 2] "the list of markers of informative text, and the last sentence" ]
      findings := [.rethrowEmbeddedHandler]
      onFail := some .invalid }
  , { declarations := ["Codicil.Exceptions.RethrowNotInFilterWithinCatch"]
      defines := "rethrow not within a filter that lies within the catch handler: part of the \
        working choice of F-061"
      cites :=
        [ std .III [4, 24] "Description, sentence 1 (“only permitted within the body of a catch \
            handler”); Correctness"
        , std .III [3, 34] "Description (“Control cannot be transferred out of a filter block \
            except through the use of a throw instruction or executing the final endfilter \
            instruction.”)" ]
      findings := [.rethrowFilterInCatch]
      onFail := some .invalid }
  , { declarations :=
        [ "Codicil.Exceptions.RethrowAllowed"
        , "Codicil.Exceptions.RethrowAllowedPartitionI"
        , "Codicil.Exceptions.RethrowAllowedNoEmbedded" ]
      defines := "the rules for a rethrow: with both sentences of Partition III (the working \
        choice), with the rule of Partition I alone, and with only the sentence on embedded \
        handlers"
      cites :=
        [ std .I [12, 4, 2, 8, 2, 2] "source, rule 1, and the note after it"
        , std .III [4, 24] "Correctness" ]
      findings := [.rethrowEmbeddedHandler, .rethrowFilterInCatch]
      onFail := some .invalid }
  , { declarations := ["Codicil.Exceptions.BranchNoEntryIII"]
      defines := "no branch enters a block, even at its first instruction: the other reading of \
        F-073"
      cites :=
        [ std .III [3, 15] "Description; Correctness"
        , std .III [3, 66] "Description; Correctness" ]
      findings := [.branchIntoTry]
      onFail := some .invalid } ]

theorem flowStated_sourced : Stated.allSourced flowStated = true := by decide

/-! ## Checks on the records -/

/-- What every definition of `Codicil/Exceptions/` rests on. -/
def allStated : List (Stated FindingId) := tableStated ++ regionsStated ++ wellFormedStated ++ flowStated

/-- Every definition cites at least one place. -/
theorem allStated_sourced : Stated.allSourced allStated = true := by decide

/-- Every finding is named by some definition that depends on it. -/
theorem everyFindingUsed :
    FindingId.all.all (fun f => allStated.any fun s => s.findings.contains f) = true := by decide

/-- Every record of the rules of control flow says what a failure makes the
instruction, except the two that state no condition: the classes of instruction, and
the rule for throw and the instructions not listed ("There are no source
restrictions"). -/
theorem flowVerdicts :
    (flowStated.filter (fun s => s.onFail.isNone)).map (·.declarations.headD "") =
      [ "Codicil.Exceptions.FallThroughClass"
      , "Codicil.Exceptions.ThrowSource" ] := by decide

/-- Every condition, on the table or on control flow, is invalid on failure (F-068,
F-071, F-080). -/
theorem allInvalid :
    (allStated.filterMap (·.onFail)).all (· == .invalid) = true := by decide

/-! ## Examples

The four examples of §I.12.4.2.8.2.9, with addresses assigned, tables made to break
one condition each, and the separating inputs of the open questions under both
readings. Lean's kernel checks each by evaluation. They show what the definitions
compute. They are not evidence that the definitions read the standard correctly;
where they agree with the standard's own examples, that agreement is all they show.

Each instruction is given an address of its own, one apart; the sizes of
instructions do not matter to these definitions, since which addresses begin an
instruction is given. -/

namespace Examples

/-- Code whose instructions start at `0, 1, …, n - 1`. -/
def code (n : Nat) : Code := ⟨List.range n, n⟩

def noEndfilter : Nat → Bool := fun _ => false

/-! ### Example 1

```
0  EX1:       br TryStart2
1  TryStart1:
   TryStart2: leave End          // inner try [1,2), outer try [1,3)
2             endfinally         // inner finally [2,3)
3             endfinally         // outer finally [3,4)
4  End:       ret
```
-/

def t1 : Table Nat := [⟨1, 1, 2, 1, .finally⟩, ⟨1, 2, 3, 1, .finally⟩]

example : wellFormed (code 5) noEndfilter t1 = true := by decide
example : noFilterOrHandlerAtMethodStart t1 = true := by decide
-- "the branch instruction at EX1 is valid from the exception-handling perspective"
example : branchAllowed t1 0 [1] = true := by decide
example : leaveAllowed t1 1 4 = true := by decide
example : endfinallySource t1 2 = true := by decide
example : endfinallySource t1 3 = true := by decide
example : retSource t1 4 = true := by decide
example : retSource t1 1 = false := by decide

/-! ### Example 2

```
0             ldc.i4.0
1  EX2:       brtrue TryStart2
2  TryStart1:
   EX3:       br TryStart2       // outer try [2,5)
3  TryStart2: leave End          // inner try [3,4)
4             endfinally         // inner finally [4,5)
5             endfinally         // outer finally [5,6)
6  End:       ret
```
-/

def t2 : Table Nat := [⟨3, 1, 4, 1, .finally⟩, ⟨2, 3, 5, 1, .finally⟩]

example : wellFormed (code 7) noEndfilter t2 = true := by decide
-- "the conditional branch instruction at EX2 is invalid": target rule 1 fails.
example : branchAllowed t2 1 [3] = false := by decide
example : branchTarget1 t2 1 3 = false := by decide
example : branchSource t2 1 3 = true := by decide
-- "the branch instruction at EX3 is valid"
example : branchAllowed t2 2 [3] = true := by decide
-- brtrue at EX2 falls through into the outer protected block: allowed with an empty stack.
example : fallThroughAllowed t2 .switchOrConditional 1 2 true = true := by decide
example : fallThroughAllowed t2 .switchOrConditional 1 2 false = false := by decide
-- The leave at TryStart2 cannot fall through, so the fall-through rules do not bind it.
example : fallThroughAllowed t2 .otherControlFlow 3 4 false = true := by decide
-- An instruction that could fall through, at the end of the inner try, would exit it …
example : noFallThroughExit t2 3 4 = false := by decide
-- … and fall into the inner finally handler.
example : noFallThroughIntoFilterOrHandler t2 3 4 = false := by decide

/-! ### Example 3

```
0             newobj …           // outer try [0,3)
1             throw
2  AfterThrow: leave End
3             newobj …           // outer catch [3,7); inner try [3,5)
4             throw
5  EX4:       leave AfterThrow   // inner catch [5,6)
6             leave End
7  End:       ret
```
-/

def t3 : Table Nat := [⟨3, 2, 5, 1, .catch 0⟩, ⟨0, 3, 3, 4, .catch 0⟩]

example : wellFormed (code 8) noEndfilter t3 = true := by decide
-- "the leave instruction at EX4 is invalid": source rule 3 fails for the inner catch (F-078).
example : leaveAllowed t3 5 2 = false := by decide
example : leaveSource3 t3 5 2 = false := by decide
-- "Leave target rule 2 is satisfied because the source is within a catch block associated with
-- the protected region."
example : leaveTarget2 t3 5 2 = true := by decide
example : leaveTarget1 t3 5 2 = true := by decide

/-! ### Example 4

```
0             newobj …           // outer try [0,5); inner try [0,2)
1             throw
2  EX5:       leave EndOfOuterTry // inner catch [2,3)
3  EndOfOuterTry: …
4             leave End
5             leave End          // outer catch [5,6)
6  End:       ret
```
-/

def t4 : Table Nat := [⟨0, 2, 2, 1, .catch 0⟩, ⟨0, 5, 5, 1, .catch 0⟩]

example : wellFormed (code 7) noEndfilter t4 = true := by decide
-- "the leave instruction at EX5 is valid"
example : leaveAllowed t4 2 3 = true := by decide

/-! ### Tables that break one condition on the table -/

-- Example 1 with its entries in the other order: the outer try block comes first.
example : failedConditions (code 5) noEndfilter t1.reverse = [.innerTryBlocksFirst] := by decide

-- Two entries whose protected blocks overlap without nesting.
example : failedConditions (code 7) noEndfilter
    ([⟨0, 3, 3, 2, .finally⟩, ⟨2, 3, 6, 1, .finally⟩] : Table Nat) = [.pairAllowed] := by decide

-- Mutual protection: allowed for catch handlers, not for finally handlers.
example : wellFormed (code 4) noEndfilter
    ([⟨0, 2, 2, 1, .catch 0⟩, ⟨0, 2, 3, 1, .catch 1⟩] : Table Nat) = true := by decide
example : failedConditions (code 4) noEndfilter
    ([⟨0, 2, 2, 1, .catch 0⟩, ⟨0, 2, 3, 1, .finally⟩] : Table Nat) = [.pairAllowed] := by decide

-- A filter [2,4) whose last instruction (at 3) is, or is not, endfilter.
def tf : Table Nat := [⟨0, 2, 4, 1, .filtered 2⟩]
example : wellFormed (code 5) (fun a => a == 3) tf = true := by decide
-- An endfilter that is not the last instruction breaks both conditions on endfilter, since
-- `SingleEndfilter` is stated, as §III.3.34 words it, as "every endfilter is the last".
example : failedConditions (code 5) (fun a => a == 2) tf =
    [.filterEndsWithEndfilter, .singleEndfilter] := by decide
-- The filter does not precede its handler.
example : failedConditions (code 6) (fun a => a == 4)
    ([⟨0, 2, 2, 1, .filtered 4⟩] : Table Nat) =
      [.filterPrecedesHandler, .filterEndsWithEndfilter] := by decide
-- endfilter at the last instruction of the filter, and elsewhere.
example : endfilterSource tf 3 4 = true := by decide
example : endfilterSource tf 2 3 = false := by decide

-- A filter [2,5) with an endfilter at 2 and at its last instruction, 4: only the condition
-- that a filter has one endfilter fails. The rule for endfilter rejects the one at 2 as well.
def tTwoEnds : Table Nat := [⟨0, 2, 5, 1, .filtered 2⟩]
example : failedConditions (code 6) (fun a => a == 2 || a == 4) tTwoEnds =
    [.singleEndfilter] := by decide
example : wellFormed (code 6) (fun a => a == 4) tTwoEnds = true := by decide
example : endfilterSource tTwoEnds 2 3 = false := by decide

-- An entry nested within the handler of another, both handlers starting at 2: allowed by
-- §I.12.4.2.7, forbidden by §II.19 (F-070).
def tSameStart : Table Nat := [⟨4, 2, 2, 2, .catch 0⟩, ⟨0, 2, 2, 4, .catch 0⟩]
example : failedConditions (code 6) noEndfilter tSameStart = [.handlerStartsDistinct] := by decide

-- A region that ends past the end of the code, and one of length 0 (F-065).
example : failedConditions (code 3) noEndfilter ([⟨0, 2, 2, 2, .finally⟩] : Table Nat) =
    [.endsOnBoundary] := by decide
example : failedConditions (code 3) noEndfilter ([⟨0, 0, 1, 2, .finally⟩] : Table Nat) =
    [.nonEmpty] := by decide
-- A region may end at the end of the code (F-064).
example : wellFormed (code 3) noEndfilter ([⟨0, 1, 1, 2, .finally⟩] : Table Nat) = true := by
  decide

-- A handler at the start of the method.
example : noFilterOrHandlerAtMethodStart ([⟨2, 1, 0, 2, .finally⟩] : Table Nat) = false := by
  decide

/-! ### The open questions, under both readings -/

-- The library's F-020 (question 8): a protected block [0,1) with a finally handler [1,4), and a
-- leave at 1 whose target, 2, is within the same handler. Partition I alone accepts it; with the
-- sentences of §III.3.35 added it is rejected.
def tFin : Table Nat := [⟨0, 1, 1, 3, .finally⟩]
theorem q8_partitionI : leaveAllowed tFin 1 2 = true := by decide
theorem q8_withIII : leaveAllowedWithIII tFin 1 2 = false := by decide
-- The same for a filter: a leave at 2 to 3, within the filter [2,4) of `tf`.
example : leaveAllowed tf 2 3 = true := by decide
example : leaveAllowedWithIII tf 2 3 = false := by decide
-- A leave out of the finally handler is rejected under both readings.
example : leaveAllowed tFin 1 4 = false := by decide
-- The argument recorded at `LeaveNotInFilterFinallyOrFault`: a finally handler [1,6) that
-- contains a nested protected block [2,3) with its own catch handler [3,4), and a leave from
-- inside the nested protected block, at 2, to 5, inside the same finally handler and outside
-- the nested entry. It is the only way, without throwing, out of the nested protected block.
-- Allowed under the working choice; not allowed when the sentences of Partition III are added.
def tNestedInFinally : Table Nat := [⟨2, 1, 3, 1, .catch 0⟩, ⟨0, 1, 1, 5, .finally⟩]
example : wellFormed (code 7) noEndfilter tNestedInFinally = true := by decide
theorem q8_nested_partitionI : leaveAllowed tNestedInFinally 2 5 = true := by decide
theorem q8_nested_withIII : leaveAllowedWithIII tNestedInFinally 2 5 = false := by decide

-- F-060 (question 9): a catch handler [9,12) that contains a protected block [9,10) with a
-- finally handler [10,11), and a rethrow at 10, in the finally handler. Accepted by the rule of
-- Partition I alone; rejected once the sentence on embedded handlers is added, and so by the
-- working choice.
def tQ9 : Table Nat := [⟨9, 1, 10, 1, .finally⟩, ⟨1, 8, 9, 3, .catch 1⟩]
example : wellFormed (code 12) noEndfilter tQ9 = true := by decide
theorem q9_partitionI : rethrowAllowedPartitionI tQ9 10 = true := by decide
theorem q9_noEmbedded : rethrowAllowedNoEmbedded tQ9 10 = false := by decide
theorem q9_working : rethrowAllowed tQ9 10 = false := by decide
example : rethrowNotInEmbeddedHandler tQ9 10 = false := by decide
-- A rethrow within the protected block [9,10) nested in the catch handler stays allowed under
-- every combination: a protected block is not a handler.
example : rethrowAllowedPartitionI tQ9 9 = true := by decide
example : rethrowAllowedNoEmbedded tQ9 9 = true := by decide
example : rethrowAllowed tQ9 9 = true := by decide
-- In the catch handler outside the nested entry, every combination accepts.
example : rethrowAllowed tQ9 11 = true := by decide
-- A rethrow in a catch handler nested within a catch handler: every combination accepts, since
-- it is in the body of the inner one.
def tCatchInCatch : Table Nat := [⟨9, 1, 10, 1, .catch 2⟩, ⟨1, 8, 9, 3, .catch 1⟩]
example : rethrowAllowedPartitionI tCatchInCatch 10 = true := by decide
example : rethrowAllowed tCatchInCatch 10 = true := by decide

-- F-061 (question 10): a catch handler [1,6) that contains a protected block [1,2) with a filter
-- [2,4) and its handler [4,6), and a rethrow at 2, in the filter. The rule of Partition I alone
-- and the sentence on embedded handlers accept it; the sentence on filters rejects it, and so
-- the working choice does.
def tQ10 : Table Nat := [⟨1, 1, 4, 2, .filtered 2⟩, ⟨0, 1, 1, 5, .catch 0⟩]
example : wellFormed (code 6) (fun a => a == 3) tQ10 = true := by decide
theorem q10_partitionI : rethrowAllowedPartitionI tQ10 2 = true := by decide
theorem q10_noEmbedded : rethrowAllowedNoEmbedded tQ10 2 = true := by decide
theorem q10_working : rethrowAllowed tQ10 2 = false := by decide
example : rethrowNotInEmbeddedHandler tQ10 2 = true := by decide
example : rethrowNotInFilterWithinCatch tQ10 2 = false := by decide
-- The rethrow at 4, in the filtered handler nested in the catch handler: an embedded handler.
example : rethrowAllowedPartitionI tQ10 4 = true := by decide
example : rethrowAllowedNoEmbedded tQ10 4 = false := by decide

/-! ### The other findings at work -/

-- F-073: a branch from outside to the first instruction of a protected block (Example 1).
example : branchAllowed t1 0 [1] = true := by decide
example : branchNoEntryIII t1 0 1 = false := by decide

-- F-074: a rethrow within a filtered handler and no catch handler.
example : rethrowSource tf 4 = false := by decide

-- F-075: endfinally within a protected block that lies within a finally handler.
def tEf : Table Nat := [⟨2, 1, 3, 1, .catch 0⟩, ⟨0, 1, 1, 3, .finally⟩]
example : wellFormed (code 4) noEndfilter tEf = true := by decide
example : endfinallySource tEf 1 = true := by decide
example : endfinallySource tEf 2 = false := by decide

-- F-077: two entries mutually protect [0,2); a leave from the second catch handler [3,4) to
-- the middle of the shared protected block.
def tMut : Table Nat := [⟨0, 2, 2, 1, .catch 0⟩, ⟨0, 2, 3, 1, .catch 1⟩]
example : leaveAllowed tMut 3 1 = true := by decide

-- F-079: the inner finally handler of Example 1 completes at 2, by endfinally; a completion by
-- another instruction is rejected; an instruction where the handler does not complete is not
-- bound.
example : handlerEndsNormally t1 2 true true = true := by decide
example : handlerEndsNormally t1 2 true false = false := by decide
example : handlerEndsNormally t1 2 false false = true := by decide
-- A completion by endfinally at an address whose innermost block is not a finally handler.
example : handlerEndsNormally t1 1 true true = false := by decide

end Examples

end Codicil.Exceptions
