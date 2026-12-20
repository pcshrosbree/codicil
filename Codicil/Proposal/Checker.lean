import Codicil.Proposal.Rules

/-!
# Format proposal: the six worked rules, as an executable checker

`step` computes what `Step` relates. Where a rule can fail it returns every
clause that failed, not only the first, so that the answer does not depend on
the order in which conditions are tested. `Codicil.Proposal.Agreement` proves
that `step` and `Step` agree exactly.
-/

namespace Codicil.Proposal

/-- The result of checking one instruction: the successors, or every clause that
failed. -/
inductive Result (Ty : Type) where
  | ok (succ : Succ Ty)
  | fail (clauses : List ClauseId)

/-- `[c]` if the condition is false, `[]` if it is true. -/
def check (c : ClauseId) (holds : Bool) : List ClauseId :=
  if holds then [] else [c]

/-- Succeed with `σ` if no clause failed. -/
def Result.of {Ty : Type} (failed : List ClauseId) (σ : Succ Ty) : Result Ty :=
  match failed with
  | [] => .ok σ
  | c :: cs => .fail (c :: cs)

/-- The verdict of a result, when it is a failure. -/
def Result.verdict? {Ty : Type} : Result Ty → Option Verdict
  | .ok _ => none
  | .fail cs => some (verdictOf cs)

/-- Do two lists have the same length, with `p` true of each pair? -/
def all2 {α β : Type} (p : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => p a b && all2 p as bs
  | _, _ => false

/-! ## The exception-handling conditions on `leave`, computed -/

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

/-! ## The checker -/

section
variable {Ty : Type} (T : Types Ty) (M : Method Ty)

/-- Is the `this` pointer among the actual arguments, if the method takes one,
verifier-assignable-to the method's `this` type? -/
def thisOk (m : Callee Ty) (actuals : List Ty) : Bool :=
  match m.this, actuals.head? with
  | some tt, some a => T.verifierAssignableTo a tt
  | _, _ => true

/-- Does the method return something other than a managed pointer? -/
def noByrefReturn (m : Callee Ty) : Bool :=
  match m.ret with
  | none => true
  | some r => (T.pointee r).isNone

/-- Check one instruction without prefixes. -/
def stepOp (pc : Nat) : Op → State Ty → Result Ty
  | .ldloc n, s =>
    let others :=
      check .ldloc_range (decide (n ≤ 65534)) ++ check .ldloc_init M.localsInit
    match M.locals[n]? with
    | some t => .of others ⟨some ⟨T.intermediate t :: s.stack⟩, []⟩
    | none => .fail (.ldloc_index :: others)
  | .stloc n, s =>
    let range := check .stloc_range (decide (n ≤ 65534))
    match s.stack, M.locals[n]? with
    | v :: rest, some t =>
      .of (range ++ check .stloc_assignable (T.verifierAssignableTo v t)) ⟨some ⟨rest⟩, []⟩
    | [], some _ => .fail (.stloc_stack :: range)
    | _ :: _, none => .fail (.stloc_index :: range)
    | [], none => .fail (.stloc_stack :: .stloc_index :: range)
  | .add, s =>
    match s.stack with
    | v2 :: v1 :: rest =>
      match T.kind v1, T.kind v2 with
      | some k1, some k2 =>
        match addCell k1 k2 with
        | .verifiable r => .ok ⟨some ⟨T.ofNum r :: rest⟩, []⟩
        | .unverifiable => .fail [.add_verifiable]
        | .invalid => .fail [.add_valid]
      | _, _ => .fail [.add_tracked]
    | _ => .fail [.add_stack]
  | .call tok, s =>
    match M.callee tok with
    | none => .fail [.call_token]
    | some m =>
      let facts :=
        check .call_accessible m.accessible
        ++ check .call_not_abstract (!m.abstract)
        ++ check .call_no_byref_return (noByrefReturn T m)
      if m.arity ≤ s.stack.length then
        let actuals := (s.stack.take m.arity).reverse
        let rest := s.stack.drop m.arity
        .of (check .call_this (thisOk T m actuals)
              ++ check .call_args
                  (all2 T.verifierAssignableTo (actuals.drop m.thisCount) m.params)
              ++ facts)
          ⟨some ⟨(m.ret.map T.intermediate).toList ++ rest⟩, []⟩
      else .fail (.call_stack :: facts)
  | .leave tgt, _ =>
    .of (check .leave_target (M.isInstr tgt)
          ++ check .leave_src_handler (leaveSrcHandler M.blocks pc tgt)
          ++ check .leave_src_protected (leaveSrcProtected M.blocks pc tgt)
          ++ check .leave_src_catch (leaveSrcCatch M.blocks pc tgt)
          ++ check .leave_tgt_handler (leaveTgtHandler M.blocks pc tgt)
          ++ check .leave_tgt_protected (leaveTgtProtected M.blocks pc tgt))
      ⟨none, [(tgt, ⟨[]⟩)]⟩
  | .ldind type, s =>
    match s.stack with
    | [] => .fail [.ldind_stack]
    | addr :: rest =>
      match T.pointee addr with
      | none =>
        if T.kind addr = some (.num .nativeInt) then .fail [.ldind_managed]
        else .fail [.ldind_address]
      | some t =>
        if type = .ref then
          .of (check .ldind_ref_not_generic (!T.isGenericParam t)
                ++ check .ldind_ref_reference (T.isReference t))
            ⟨some ⟨ldindResult T type t :: rest⟩, []⟩
        else
          .of (check .ldind_assignable (T.assignableTo t (T.ofInd type)))
            ⟨some ⟨ldindResult T type t :: rest⟩, []⟩

/-- Check one instruction with its prefixes. -/
def stepPrefixed (pc : Nat) (op : Op) (s : State Ty) : List Prefix → Result Ty
  | [] => stepOp T M pc op s
  | .volatile :: ps =>
    let misplaced := check .volatile_follows op.volatileAllowed
    match stepPrefixed pc op s ps with
    | .ok σ => .of misplaced σ
    | .fail cs => .fail (misplaced ++ cs)

/-- Check one instruction. -/
def step (pc : Nat) (i : Instr) (s : State Ty) : Result Ty :=
  stepPrefixed T M pc i.op s i.prefixes

end

end Codicil.Proposal
