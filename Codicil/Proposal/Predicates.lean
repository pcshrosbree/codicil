import Codicil.Proposal.Interface
import Codicil.Proposal.Tree

/-!
# Format proposal: the tables and predicates the worked rules use

A clause's condition is often a named predicate, function or table. Those names
hold part of the reading, so they are defined here, in one place, and the
generated documentation prints each definition beside the rules that use it.

A predicate over the exception table is written twice, as a proposition and as a
function to `Bool`, with a proof that the two agree; the `Decidable` instance a
rule needs is built from that proof.
-/

namespace Codicil.Proposal

/-! ## Reading the stack -/

/-- The top item of a stack and the rest, if the stack is not empty. -/
def top1 {α : Type} : List α → Option (α × List α)
  | a :: rest => some (a, rest)
  | [] => none

/-- The top two items of a stack and the rest: the top item first. -/
def top2 {α : Type} : List α → Option (α × α × List α)
  | a :: b :: rest => some (a, b, rest)
  | _ => none

/-- The top `n` items of a stack, in the order they were pushed, and the rest. -/
def popN {α : Type} (n : Nat) (stack : List α) : Option (List α × List α) :=
  if n ≤ stack.length then some ((stack.take n).reverse, stack.drop n) else none

/-- For a call through an object: the object, the `n` arguments above it in the
order they were pushed, and the rest of the stack. -/
def popCall {α : Type} (n : Nat) (stack : List α) : Option (α × List α × List α) :=
  match popN (n + 1) stack with
  | some (obj :: args, rest) => some (obj, args, rest)
  | _ => none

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

/-- The result type of a cell that is not shaded and not marked ✗. -/
def Cell.result? : Cell → Option Num
  | .verifiable r => some r
  | _ => none

/-- What a cell gives an instruction it admits: its result type, or nothing if the
cell is shaded. `none` for a cell that is marked ✗ or does not admit the
instruction. -/
def Cell.valid? : Cell → Option (Option Num)
  | .verifiable r => some (some r)
  | .unverifiable => some none
  | .invalid => none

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

/-- The types tracked by the CLI for two operands, if both have one. -/
def kinds2 {Ty : Type} (T : Types Ty) (v1 v2 : Ty) : Option (Kind × Kind) :=
  match T.kind v1, T.kind v2 with
  | some k1, some k2 => some (k1, k2)
  | _, _ => none

/-! ## `call` -/

/-- The number of `this` pointers the method takes: one or none. -/
def Callee.thisCount {Ty : Type} (m : Callee Ty) : Nat := m.this.toList.length

/-- The number of items a call pops. -/
def Callee.arity {Ty : Type} (m : Callee Ty) : Nat := m.thisCount + m.params.length

/-- `Forall₂ R as bs`: the two lists have the same length, and `R` holds of each
pair of corresponding items. -/
inductive Forall₂ {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Forall₂ R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → Forall₂ R as bs → Forall₂ R (a :: as) (b :: bs)

/-- Do two lists have the same length, with `p` true of each pair? -/
def all2 {α β : Type} (p : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => p a b && all2 p as bs
  | _, _ => false

theorem all2_iff {α β : Type} {p : α → β → Bool} {R : α → β → Prop}
    (h : ∀ a b, p a b = true ↔ R a b) :
    ∀ as bs, all2 p as bs = true ↔ Forall₂ R as bs
  | [], [] => by simp [all2, Forall₂.nil]
  | a :: as, b :: bs => by
    simp only [all2, Bool.and_eq_true, h, all2_iff h as bs]
    constructor
    · intro ⟨h1, h2⟩
      exact .cons h1 h2
    · intro h'
      cases h' with
      | cons h1 h2 => exact ⟨h1, h2⟩
  | [], _ :: _ => by
    simp only [all2]
    constructor
    · intro h'; cases h'
    · intro h'; cases h'
  | _ :: _, [] => by
    simp only [all2]
    constructor
    · intro h'; cases h'
    · intro h'; cases h'

section
variable {Ty : Type} (T : Types Ty)

/-- If the method takes a `this` pointer, the first of the actual arguments is
verifier-assignable-to the method's `this` type. -/
def ThisAssignable (m : Callee Ty) (actuals : List Ty) : Prop :=
  ∀ tt a, m.this = some tt → actuals.head? = some a → T.VerifierAssignableTo a tt

def thisAssignable (m : Callee Ty) (actuals : List Ty) : Bool :=
  match m.this, actuals.head? with
  | some tt, some a => T.verifierAssignableTo a tt
  | _, _ => true

theorem thisAssignable_iff {m : Callee Ty} {actuals : List Ty} :
    thisAssignable T m actuals = true ↔ ThisAssignable T m actuals := by
  unfold thisAssignable ThisAssignable
  cases hth : m.this <;> cases hh : actuals.head? <;> simp [T.verifierAssignableTo_iff]

/-- The method does not return a managed pointer. -/
def NoByrefReturn (m : Callee Ty) : Prop :=
  ∀ r, m.ret = some r → T.pointee r = none

def noByrefReturn (m : Callee Ty) : Bool :=
  match m.ret with
  | none => true
  | some r => (T.pointee r).isNone

theorem noByrefReturn_iff {m : Callee Ty} :
    noByrefReturn T m = true ↔ NoByrefReturn T m := by
  unfold noByrefReturn NoByrefReturn
  cases hr : m.ret <;> simp

/-- The type `ldind.<type>` pushes, given the type `t` that addr points to. -/
def ldindResult (type : IndType) (t : Ty) : Ty :=
  match type with
  | .ref => T.verification t
  | ty => T.intermediate (T.ofInd ty)

instance (t u : Ty) : Decidable (T.AssignableTo t u) :=
  decidable_of_iff _ (T.assignableTo_iff t u)

instance (t u : Ty) : Decidable (T.VerifierAssignableTo t u) :=
  decidable_of_iff _ (T.verifierAssignableTo_iff t u)

instance (as bs : List Ty) : Decidable (Forall₂ T.VerifierAssignableTo as bs) :=
  decidable_of_iff _ (all2_iff T.verifierAssignableTo_iff as bs)

instance (m : Callee Ty) (actuals : List Ty) : Decidable (ThisAssignable T m actuals) :=
  decidable_of_iff _ (thisAssignable_iff T)

instance (m : Callee Ty) : Decidable (NoByrefReturn T m) :=
  decidable_of_iff _ (noByrefReturn_iff T)

end

/-! ## `volatile.` -/

/-- The instructions `volatile.` may precede (§III.2.6). Of the worked
instructions only `ldind` is one. -/
def Op.volatileAllowed : Op → Bool
  | .ldind _ => true
  | _ => false

/-! ## `constrained.` -/

def Prefix.isConstrained : Prefix → Bool
  | .constrained _ => true
  | _ => false

/-- If the instruction is `constrained. thisType callvirt method`, with the prefix
immediately before the `callvirt` and no other `constrained.` prefix: the type
token and the method token. -/
def Instr.constrainedCallvirt? (i : Instr) : Option (Nat × Nat) :=
  match i.prefixes.reverse, i.op with
  | .constrained thisType :: before, .callvirt method =>
    if before.any Prefix.isConstrained then none else some (thisType, method)
  | _, _ => none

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

/-! ### The same conditions, computed -/

def inNoProtected (blocks : List Block) (a : Nat) : Bool :=
  blocks.all fun q => !(decide (q.kind = .tryBlock) && q.has a)

def leaveSrcHandler (blocks : List Block) (src tgt : Nat) : Bool :=
  blocks.all fun b => !(b.kind.isSealed && b.has src) || b.has tgt

def leaveSrcProtected (blocks : List Block) (src tgt : Nat) : Bool :=
  blocks.all fun b =>
    !(decide (b.kind = .tryBlock) && b.has src)
    || b.has tgt
    || blocks.any (fun q => decide (q.kind = .tryBlock) && q.encloses b && q.has tgt)
    || blocks.any (fun q => decide (q.kind = .tryBlock) && q.disjoint b && decide (q.start = tgt))
    || inNoProtected blocks tgt

def leaveSrcCatch (blocks : List Block) (src tgt : Nat) : Bool :=
  blocks.all fun h =>
    !(h.kind.isCatching && h.has src)
    || h.has tgt
    || blocks.any (fun p => decide (p.kind = .tryBlock) && decide (p.entry = h.entry) && p.has tgt)
    || blocks.any (fun q => decide (q.kind = .tryBlock) && q.encloses h && q.has tgt)
    || blocks.any (fun q => decide (q.kind = .tryBlock) && q.disjoint h && decide (q.start = tgt))
    || inNoProtected blocks tgt

def leaveTgtHandler (blocks : List Block) (src tgt : Nat) : Bool :=
  blocks.all fun b => decide (b.kind = .tryBlock) || !b.has tgt || b.has src

def associatedHandler (blocks : List Block) (b h : Block) : Bool :=
  h.kind.isCatching
    && blocks.any (fun p =>
        decide (p.kind = .tryBlock) && decide (p.entry = h.entry)
          && decide (p.start = b.start) && decide (p.stop = b.stop))

def leaveTgtProtected (blocks : List Block) (src tgt : Nat) : Bool :=
  blocks.all fun b =>
    !(decide (b.kind = .tryBlock) && b.has tgt && decide (tgt ≠ b.start))
    || b.has src
    || blocks.any (fun h => associatedHandler blocks b h && h.has src)

theorem inNoProtected_iff {blocks : List Block} {a : Nat} :
    inNoProtected blocks a = true ↔ InNoProtected blocks a := by
  simp [inNoProtected, InNoProtected]
  grind

theorem leaveSrcHandler_iff {blocks : List Block} {src tgt : Nat} :
    leaveSrcHandler blocks src tgt = true ↔ LeaveSrcHandler blocks src tgt := by
  simp [leaveSrcHandler, LeaveSrcHandler]
  grind

theorem leaveSrcProtected_iff {blocks : List Block} {src tgt : Nat} :
    leaveSrcProtected blocks src tgt = true ↔ LeaveSrcProtected blocks src tgt := by
  simp [leaveSrcProtected, LeaveSrcProtected, inNoProtected_iff]
  grind

theorem leaveSrcCatch_iff {blocks : List Block} {src tgt : Nat} :
    leaveSrcCatch blocks src tgt = true ↔ LeaveSrcCatch blocks src tgt := by
  simp [leaveSrcCatch, LeaveSrcCatch, inNoProtected_iff]
  grind

theorem leaveTgtHandler_iff {blocks : List Block} {src tgt : Nat} :
    leaveTgtHandler blocks src tgt = true ↔ LeaveTgtHandler blocks src tgt := by
  simp [leaveTgtHandler, LeaveTgtHandler]
  grind

theorem associatedHandler_iff {blocks : List Block} {b h : Block} :
    associatedHandler blocks b h = true ↔ AssociatedHandler blocks b h := by
  simp [associatedHandler, AssociatedHandler]
  grind

theorem leaveTgtProtected_iff {blocks : List Block} {src tgt : Nat} :
    leaveTgtProtected blocks src tgt = true ↔ LeaveTgtProtected blocks src tgt := by
  simp [leaveTgtProtected, LeaveTgtProtected, associatedHandler_iff]
  grind

instance (blocks : List Block) (src tgt : Nat) : Decidable (LeaveSrcHandler blocks src tgt) :=
  decidable_of_iff _ leaveSrcHandler_iff

instance (blocks : List Block) (src tgt : Nat) : Decidable (LeaveSrcProtected blocks src tgt) :=
  decidable_of_iff _ leaveSrcProtected_iff

instance (blocks : List Block) (src tgt : Nat) : Decidable (LeaveSrcCatch blocks src tgt) :=
  decidable_of_iff _ leaveSrcCatch_iff

instance (blocks : List Block) (src tgt : Nat) : Decidable (LeaveTgtHandler blocks src tgt) :=
  decidable_of_iff _ leaveTgtHandler_iff

instance (blocks : List Block) (src tgt : Nat) : Decidable (LeaveTgtProtected blocks src tgt) :=
  decidable_of_iff _ leaveTgtProtected_iff

end Codicil.Proposal
