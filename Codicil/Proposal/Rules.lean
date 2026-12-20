import Codicil.Proposal.Interface
import Codicil.Proposal.Clauses

/-!
# Format proposal: the six worked rules, as inference rules

Each constructor of `StepOp` and `Step` is one inference rule. Its premises are
tagged with the clause they state (`Clause c p`), and a failure rule has one
premise saying that a clause does not hold (`Violated c p`) and concludes
`fail c`.

For each instruction there is one success rule, which cites every condition of
the instruction, and one failure rule for each condition. A failure rule repeats
only the premises it needs in order to be stated: a type condition on the top of
the stack needs the stack to have a top.

More than one failure rule can apply to the same instruction and state. The
verdict is then computed from all the failed clauses, by `verdictOf`.
-/

namespace Codicil.Proposal

/-! ## Table III.2, for `add` -/

/-- A cell of an operand type table (§III.1.5). -/
inductive Cell where
  /-- The cell holds a result type and is not shaded. -/
  | verifiable (result : Num)
  /-- The cell is shaded: "a CIL instruction that is not verifiable". -/
  | unverifiable
  /-- The cell is marked ✗, or lists instructions that do not include this one. -/
  | invalid
  deriving DecidableEq, Repr

/-- Table III.2 (Binary Numeric Operations), read for `add`: the cell for
`A add B`, where `A` is the type of value1 and `B` the type of value2.
Transcribed from the PDF, printed page 302. -/
def addCell : Kind → Kind → Cell
  | .num .int32,     .num .int32     => .verifiable .int32
  | .num .int32,     .num .nativeInt => .verifiable .nativeInt
  | .num .int32,     .byref          => .unverifiable
  | .num .int64,     .num .int64     => .verifiable .int64
  | .num .nativeInt, .num .int32     => .verifiable .nativeInt
  | .num .nativeInt, .num .nativeInt => .verifiable .nativeInt
  | .num .nativeInt, .byref          => .unverifiable
  | .num .F,         .num .F         => .verifiable .F
  | .byref,          .num .int32     => .unverifiable
  | .byref,          .num .nativeInt => .unverifiable
  | _,               _               => .invalid

/-! ## The exception-handling conditions on `leave` (§I.12.4.2.8.2.8)

"For the source and each target of an instruction, consider each protected
block, filter, or handler that encloses that address" (§I.12.4.2.8.2). Each
condition below therefore ranges over every block of the method. -/

/-- A filter, fault handler or finally handler: the blocks `leave` cannot exit. -/
def BlockKind.isSealed : BlockKind → Bool
  | .filter | .faultHandler | .finallyHandler => true
  | _ => false

/-- A catch handler or filtered handler. -/
def BlockKind.isCatching : BlockKind → Bool
  | .catchHandler | .filteredHandler => true
  | _ => false

/-- The address is not within any protected block. -/
def InNoProtected (blocks : List Block) (a : Nat) : Prop :=
  ∀ q ∈ blocks, q.kind = .tryBlock → q.has a = false

/-- Source, rule 1. -/
def LeaveSrcHandler (blocks : List Block) (src tgt : Nat) : Prop :=
  ∀ b ∈ blocks, b.kind.isSealed = true → b.has src = true → b.has tgt = true

/-- Source, rule 2. -/
def LeaveSrcProtected (blocks : List Block) (src tgt : Nat) : Prop :=
  ∀ b ∈ blocks, b.kind = .tryBlock → b.has src = true →
      b.has tgt = true
    ∨ (∃ q ∈ blocks, q.kind = .tryBlock ∧ q.encloses b = true ∧ q.has tgt = true)
    ∨ (∃ q ∈ blocks, q.kind = .tryBlock ∧ q.disjoint b = true ∧ q.start = tgt)
    ∨ InNoProtected blocks tgt

/-- Source, rule 3. -/
def LeaveSrcCatch (blocks : List Block) (src tgt : Nat) : Prop :=
  ∀ h ∈ blocks, h.kind.isCatching = true → h.has src = true →
      h.has tgt = true
    ∨ (∃ p ∈ blocks, p.kind = .tryBlock ∧ p.entry = h.entry ∧ p.has tgt = true)
    ∨ (∃ q ∈ blocks, q.kind = .tryBlock ∧ q.encloses h = true ∧ q.has tgt = true)
    ∨ (∃ q ∈ blocks, q.kind = .tryBlock ∧ q.disjoint h = true ∧ q.start = tgt)
    ∨ InNoProtected blocks tgt

/-- Target, rule 1. -/
def LeaveTgtHandler (blocks : List Block) (src tgt : Nat) : Prop :=
  ∀ b ∈ blocks, b.kind ≠ .tryBlock → b.has tgt = true → b.has src = true

/-- `h` is a catch handler or filtered handler associated with the protected
block `b`: it belongs to an exception entry whose protected block has the same
addresses as `b`. Two entries can share one protected block ("they mutually
protect", §I.12.4.2.7); the handlers of both are then associated with it. -/
def AssociatedHandler (blocks : List Block) (b h : Block) : Prop :=
  h.kind.isCatching = true
    ∧ ∃ p ∈ blocks, p.kind = .tryBlock ∧ p.entry = h.entry
        ∧ p.start = b.start ∧ p.stop = b.stop

/-- Target, rule 2. -/
def LeaveTgtProtected (blocks : List Block) (src tgt : Nat) : Prop :=
  ∀ b ∈ blocks, b.kind = .tryBlock → b.has tgt = true → tgt ≠ b.start →
      b.has src = true
    ∨ (∃ h ∈ blocks, AssociatedHandler blocks b h ∧ h.has src = true)

/-! ## The rules -/

/-- `Forall₂ R as bs`: the two lists have the same length, and `R` holds of each
pair of corresponding items. -/
inductive Forall₂ {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Forall₂ R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → Forall₂ R as bs → Forall₂ R (a :: as) (b :: bs)

/-- The outcome of one rule: the successors, or the clause that failed. -/
inductive Outcome (Ty : Type) where
  | ok (succ : Succ Ty)
  | fail (clause : ClauseId)

/-- The number of `this` pointers the method takes: one or none. -/
def Callee.thisCount {Ty : Type} (m : Callee Ty) : Nat := m.this.toList.length

/-- The number of items a call pops. -/
def Callee.arity {Ty : Type} (m : Callee Ty) : Nat := m.thisCount + m.params.length

/-- The type `ldind.<type>` pushes, given the type `t` that addr points to. -/
def ldindResult {Ty : Type} (T : Types Ty) (type : IndType) (t : Ty) : Ty :=
  match type with
  | .ref => T.verification t
  | ty => T.intermediate (T.ofInd ty)

/-- The instructions `volatile.` may precede (§III.2.6). Of the worked
instructions only `ldind` is one. -/
def Op.volatileAllowed : Op → Bool
  | .ldind _ => true
  | _ => false

section
variable {Ty : Type} (T : Types Ty) (M : Method Ty)

/-- `StepOp T M pc op s o`: the instruction `op`, without prefixes, at address
`pc` of method `M`, in state `s`, has outcome `o`. -/
inductive StepOp (pc : Nat) : Op → State Ty → Outcome Ty → Prop

  /- ### ldloc — load local variable onto the stack (§III.3.43) -/

  | ldloc_ok {n : Nat} {s s' : State Ty} {t : Ty} :
      Clause .ldloc_index (M.locals[n]? = some t) →
      Clause .ldloc_range (n ≤ 65534) →
      Clause .ldloc_init (M.localsInit = true) →
      Clause .ldloc_result (s' = ⟨T.intermediate t :: s.stack⟩) →
      StepOp pc (.ldloc n) s (.ok ⟨some s', []⟩)
  | ldloc_fail_index {n : Nat} {s : State Ty} :
      Violated .ldloc_index (∃ t, M.locals[n]? = some t) →
      StepOp pc (.ldloc n) s (.fail .ldloc_index)
  | ldloc_fail_range {n : Nat} {s : State Ty} :
      Violated .ldloc_range (n ≤ 65534) →
      StepOp pc (.ldloc n) s (.fail .ldloc_range)
  | ldloc_fail_init {n : Nat} {s : State Ty} :
      Violated .ldloc_init (M.localsInit = true) →
      StepOp pc (.ldloc n) s (.fail .ldloc_init)

  /- ### stloc — pop value from stack to local variable (§III.3.63) -/

  | stloc_ok {n : Nat} {s s' : State Ty} {v t : Ty} {rest : List Ty} :
      Clause .stloc_stack (s.stack = v :: rest) →
      Clause .stloc_index (M.locals[n]? = some t) →
      Clause .stloc_range (n ≤ 65534) →
      Clause .stloc_assignable (T.VerifierAssignableTo v t) →
      Clause .stloc_result (s' = ⟨rest⟩) →
      StepOp pc (.stloc n) s (.ok ⟨some s', []⟩)
  | stloc_fail_stack {n : Nat} {s : State Ty} :
      Violated .stloc_stack (∃ v rest, s.stack = v :: rest) →
      StepOp pc (.stloc n) s (.fail .stloc_stack)
  | stloc_fail_index {n : Nat} {s : State Ty} :
      Violated .stloc_index (∃ t, M.locals[n]? = some t) →
      StepOp pc (.stloc n) s (.fail .stloc_index)
  | stloc_fail_range {n : Nat} {s : State Ty} :
      Violated .stloc_range (n ≤ 65534) →
      StepOp pc (.stloc n) s (.fail .stloc_range)
  | stloc_fail_assignable {n : Nat} {s : State Ty} {v t : Ty} {rest : List Ty} :
      Clause .stloc_stack (s.stack = v :: rest) →
      Clause .stloc_index (M.locals[n]? = some t) →
      Violated .stloc_assignable (T.VerifierAssignableTo v t) →
      StepOp pc (.stloc n) s (.fail .stloc_assignable)

  /- ### add — add numeric values (§III.3.1) -/

  | add_ok {s s' : State Ty} {v1 v2 : Ty} {rest : List Ty} {k1 k2 : Kind} {r : Num} :
      Clause .add_stack (s.stack = v2 :: v1 :: rest) →
      Clause .add_tracked (T.kind v1 = some k1 ∧ T.kind v2 = some k2) →
      Clause .add_valid (addCell k1 k2 ≠ .invalid) →
      Clause .add_verifiable (addCell k1 k2 = .verifiable r) →
      Clause .add_result (s' = ⟨T.ofNum r :: rest⟩) →
      StepOp pc .add s (.ok ⟨some s', []⟩)
  | add_fail_stack {s : State Ty} :
      Violated .add_stack (∃ v2 v1 rest, s.stack = v2 :: v1 :: rest) →
      StepOp pc .add s (.fail .add_stack)
  | add_fail_tracked {s : State Ty} {v1 v2 : Ty} {rest : List Ty} :
      Clause .add_stack (s.stack = v2 :: v1 :: rest) →
      Violated .add_tracked (∃ k1 k2, T.kind v1 = some k1 ∧ T.kind v2 = some k2) →
      StepOp pc .add s (.fail .add_tracked)
  | add_fail_valid {s : State Ty} {v1 v2 : Ty} {rest : List Ty} {k1 k2 : Kind} :
      Clause .add_stack (s.stack = v2 :: v1 :: rest) →
      Clause .add_tracked (T.kind v1 = some k1 ∧ T.kind v2 = some k2) →
      Violated .add_valid (addCell k1 k2 ≠ .invalid) →
      StepOp pc .add s (.fail .add_valid)
  | add_fail_verifiable {s : State Ty} {v1 v2 : Ty} {rest : List Ty} {k1 k2 : Kind} :
      Clause .add_stack (s.stack = v2 :: v1 :: rest) →
      Clause .add_tracked (T.kind v1 = some k1 ∧ T.kind v2 = some k2) →
      Clause .add_valid (addCell k1 k2 ≠ .invalid) →
      Violated .add_verifiable (∃ r, addCell k1 k2 = .verifiable r) →
      StepOp pc .add s (.fail .add_verifiable)

  /- ### call — call a method (§III.3.19), "typical use" only -/

  | call_ok {tok : Nat} {s s' : State Ty} {m : Callee Ty} {actuals rest : List Ty} :
      Clause .call_token (M.callee tok = some m) →
      Clause .call_stack (s.stack = actuals.reverse ++ rest ∧ actuals.length = m.arity) →
      Clause .call_this
        (∀ tt a, m.this = some tt → actuals.head? = some a → T.VerifierAssignableTo a tt) →
      Clause .call_args
        (Forall₂ T.VerifierAssignableTo (actuals.drop m.thisCount) m.params) →
      Clause .call_accessible (m.accessible = true) →
      Clause .call_not_abstract (m.abstract = false) →
      Clause .call_no_byref_return (∀ r, m.ret = some r → T.pointee r = none) →
      Clause .call_result (s' = ⟨(m.ret.map T.intermediate).toList ++ rest⟩) →
      StepOp pc (.call tok) s (.ok ⟨some s', []⟩)
  | call_fail_token {tok : Nat} {s : State Ty} :
      Violated .call_token (∃ m, M.callee tok = some m) →
      StepOp pc (.call tok) s (.fail .call_token)
  | call_fail_stack {tok : Nat} {s : State Ty} {m : Callee Ty} :
      Clause .call_token (M.callee tok = some m) →
      Violated .call_stack
        (∃ actuals rest : List Ty,
          s.stack = actuals.reverse ++ rest ∧ actuals.length = m.arity) →
      StepOp pc (.call tok) s (.fail .call_stack)
  | call_fail_this {tok : Nat} {s : State Ty} {m : Callee Ty} {actuals rest : List Ty} :
      Clause .call_token (M.callee tok = some m) →
      Clause .call_stack (s.stack = actuals.reverse ++ rest ∧ actuals.length = m.arity) →
      Violated .call_this
        (∀ tt a, m.this = some tt → actuals.head? = some a → T.VerifierAssignableTo a tt) →
      StepOp pc (.call tok) s (.fail .call_this)
  | call_fail_args {tok : Nat} {s : State Ty} {m : Callee Ty} {actuals rest : List Ty} :
      Clause .call_token (M.callee tok = some m) →
      Clause .call_stack (s.stack = actuals.reverse ++ rest ∧ actuals.length = m.arity) →
      Violated .call_args
        (Forall₂ T.VerifierAssignableTo (actuals.drop m.thisCount) m.params) →
      StepOp pc (.call tok) s (.fail .call_args)
  | call_fail_accessible {tok : Nat} {s : State Ty} {m : Callee Ty} :
      Clause .call_token (M.callee tok = some m) →
      Violated .call_accessible (m.accessible = true) →
      StepOp pc (.call tok) s (.fail .call_accessible)
  | call_fail_abstract {tok : Nat} {s : State Ty} {m : Callee Ty} :
      Clause .call_token (M.callee tok = some m) →
      Violated .call_not_abstract (m.abstract = false) →
      StepOp pc (.call tok) s (.fail .call_not_abstract)
  | call_fail_byref_return {tok : Nat} {s : State Ty} {m : Callee Ty} :
      Clause .call_token (M.callee tok = some m) →
      Violated .call_no_byref_return (∀ r, m.ret = some r → T.pointee r = none) →
      StepOp pc (.call tok) s (.fail .call_no_byref_return)

  /- ### leave — exit a protected region of code (§III.3.46) -/

  | leave_ok {tgt : Nat} {s : State Ty} {σ : Succ Ty} :
      Clause .leave_target (M.isInstr tgt = true) →
      Clause .leave_src_handler (LeaveSrcHandler M.blocks pc tgt) →
      Clause .leave_src_protected (LeaveSrcProtected M.blocks pc tgt) →
      Clause .leave_src_catch (LeaveSrcCatch M.blocks pc tgt) →
      Clause .leave_tgt_handler (LeaveTgtHandler M.blocks pc tgt) →
      Clause .leave_tgt_protected (LeaveTgtProtected M.blocks pc tgt) →
      Clause .leave_result (σ = ⟨none, [(tgt, ⟨[]⟩)]⟩) →
      StepOp pc (.leave tgt) s (.ok σ)
  | leave_fail_target {tgt : Nat} {s : State Ty} :
      Violated .leave_target (M.isInstr tgt = true) →
      StepOp pc (.leave tgt) s (.fail .leave_target)
  | leave_fail_src_handler {tgt : Nat} {s : State Ty} :
      Violated .leave_src_handler (LeaveSrcHandler M.blocks pc tgt) →
      StepOp pc (.leave tgt) s (.fail .leave_src_handler)
  | leave_fail_src_protected {tgt : Nat} {s : State Ty} :
      Violated .leave_src_protected (LeaveSrcProtected M.blocks pc tgt) →
      StepOp pc (.leave tgt) s (.fail .leave_src_protected)
  | leave_fail_src_catch {tgt : Nat} {s : State Ty} :
      Violated .leave_src_catch (LeaveSrcCatch M.blocks pc tgt) →
      StepOp pc (.leave tgt) s (.fail .leave_src_catch)
  | leave_fail_tgt_handler {tgt : Nat} {s : State Ty} :
      Violated .leave_tgt_handler (LeaveTgtHandler M.blocks pc tgt) →
      StepOp pc (.leave tgt) s (.fail .leave_tgt_handler)
  | leave_fail_tgt_protected {tgt : Nat} {s : State Ty} :
      Violated .leave_tgt_protected (LeaveTgtProtected M.blocks pc tgt) →
      StepOp pc (.leave tgt) s (.fail .leave_tgt_protected)

  /- ### ldind.<type> — load value indirect onto the stack (§III.3.42) -/

  | ldind_ok {type : IndType} {s s' : State Ty} {addr t : Ty} {rest : List Ty} :
      Clause .ldind_stack (s.stack = addr :: rest) →
      Clause .ldind_address
        ((∃ t', T.pointee addr = some t') ∨ T.kind addr = some (.num .nativeInt)) →
      Clause .ldind_managed (T.pointee addr = some t) →
      Clause .ldind_ref_not_generic (type = .ref → T.isGenericParam t = false) →
      Clause .ldind_ref_reference (type = .ref → T.isReference t = true) →
      Clause .ldind_assignable (type ≠ .ref → T.AssignableTo t (T.ofInd type)) →
      Clause .ldind_result (s' = ⟨ldindResult T type t :: rest⟩) →
      StepOp pc (.ldind type) s (.ok ⟨some s', []⟩)
  | ldind_fail_stack {type : IndType} {s : State Ty} :
      Violated .ldind_stack (∃ addr rest, s.stack = addr :: rest) →
      StepOp pc (.ldind type) s (.fail .ldind_stack)
  | ldind_fail_address {type : IndType} {s : State Ty} {addr : Ty} {rest : List Ty} :
      Clause .ldind_stack (s.stack = addr :: rest) →
      Violated .ldind_address
        ((∃ t', T.pointee addr = some t') ∨ T.kind addr = some (.num .nativeInt)) →
      StepOp pc (.ldind type) s (.fail .ldind_address)
  | ldind_fail_managed {type : IndType} {s : State Ty} {addr : Ty} {rest : List Ty} :
      Clause .ldind_stack (s.stack = addr :: rest) →
      Clause .ldind_address
        ((∃ t', T.pointee addr = some t') ∨ T.kind addr = some (.num .nativeInt)) →
      Violated .ldind_managed (∃ t, T.pointee addr = some t) →
      StepOp pc (.ldind type) s (.fail .ldind_managed)
  | ldind_fail_ref_not_generic {type : IndType} {s : State Ty} {addr t : Ty} {rest : List Ty} :
      Clause .ldind_stack (s.stack = addr :: rest) →
      Clause .ldind_managed (T.pointee addr = some t) →
      Violated .ldind_ref_not_generic (type = .ref → T.isGenericParam t = false) →
      StepOp pc (.ldind type) s (.fail .ldind_ref_not_generic)
  | ldind_fail_ref_reference {type : IndType} {s : State Ty} {addr t : Ty} {rest : List Ty} :
      Clause .ldind_stack (s.stack = addr :: rest) →
      Clause .ldind_managed (T.pointee addr = some t) →
      Violated .ldind_ref_reference (type = .ref → T.isReference t = true) →
      StepOp pc (.ldind type) s (.fail .ldind_ref_reference)
  | ldind_fail_assignable {type : IndType} {s : State Ty} {addr t : Ty} {rest : List Ty} :
      Clause .ldind_stack (s.stack = addr :: rest) →
      Clause .ldind_managed (T.pointee addr = some t) →
      Violated .ldind_assignable (type ≠ .ref → T.AssignableTo t (T.ofInd type)) →
      StepOp pc (.ldind type) s (.fail .ldind_assignable)

/-- `Step T M pc i s o`: the instruction `i`, with its prefixes, at address `pc`
of method `M`, in state `s`, has outcome `o`. -/
inductive Step (pc : Nat) : Instr → State Ty → Outcome Ty → Prop
  | plain {op : Op} {s : State Ty} {o : Outcome Ty} :
      StepOp T M pc op s o →
      Step pc ⟨[], op⟩ s o

  /- ### volatile. — pointer reference is volatile (§III.2.6) -/

  | volatile_ok {ps : List Prefix} {op : Op} {s : State Ty} {σ : Succ Ty} :
      Clause .volatile_follows (op.volatileAllowed = true) →
      Clause .volatile_transparent (Step pc ⟨ps, op⟩ s (.ok σ)) →
      Step pc ⟨.volatile :: ps, op⟩ s (.ok σ)
  | volatile_fail_follows {ps : List Prefix} {op : Op} {s : State Ty} :
      Violated .volatile_follows (op.volatileAllowed = true) →
      Step pc ⟨.volatile :: ps, op⟩ s (.fail .volatile_follows)
  | volatile_fail_inner {ps : List Prefix} {op : Op} {s : State Ty} {c : ClauseId} :
      Clause .volatile_transparent (Step pc ⟨ps, op⟩ s (.fail c)) →
      Step pc ⟨.volatile :: ps, op⟩ s (.fail c)

/-- `Rejected T M pc i s v`: the instruction is rejected, with verdict `v`.

"Only valid programs shall be verifiable" (§III.1.8.1, last paragraph). So the
verdict is `invalid` if any failed clause makes the code invalid, and
`unverifiable` if some clause fails and none of the failed clauses does. -/
inductive Rejected (pc : Nat) (i : Instr) (s : State Ty) : Verdict → Prop
  | invalid {c : ClauseId} :
      Step T M pc i s (.fail c) →
      c.onFail = .invalid →
      Rejected pc i s .invalid
  | unverifiable {c : ClauseId} :
      Step T M pc i s (.fail c) →
      (∀ c', Step T M pc i s (.fail c') → c'.onFail ≠ .invalid) →
      Rejected pc i s .unverifiable

end

end Codicil.Proposal
