import Codicil.Proposal.Predicates

/-!
# Format proposal: the six worked rules

Each rule is written once, as a clause tree: one line per clause, giving the
clause and the condition it states. Read a rule from the top; the last line is
the result.

* `.bind c found fun x => …` — clause `c` holds when `found` yields a value, and
  the lines below may use it as `x`. They need this clause.
* `.test c p` — clause `c` holds when `p` does. The lines below do not need it.
* `.note c` — clause `c` always holds.
* `.done c result` — clause `c` defines the result.

Before each rule comes its *shape*: the same clauses with the conditions left
out. The shape is the declared record of which clause needs which, and Lean
rejects a rule that does not have the shape declared for it.

Nothing else is written per instruction. When a rule accepts, which clauses
fail, the verdict, the checker, and the proofs that these agree, all come from
`Codicil.Proposal.Tree`.
-/

namespace Codicil.Proposal

section
variable {Ty : Type} (T : Types Ty) (M : Method Ty)

/-! ## ldloc — load local variable onto the stack (§III.3.43) -/

def ldlocShape : Shape :=
  .test .ldloc_range <|
  .test .ldloc_init <|
  .bind .ldloc_index <|
  .done .ldloc_result

def ldlocRule (n : Nat) (s : State Ty) : Rule (Succ Ty) ldlocShape :=
  .test .ldloc_range (n ≤ 65534) <|
  .test .ldloc_init (M.localsInit = true) <|
  .bind .ldloc_index M.locals[n]? fun t =>
  .done .ldloc_result ⟨some ⟨T.intermediate t :: s.stack⟩, []⟩

/-! ## stloc — pop value from stack to local variable (§III.3.63) -/

def stlocShape : Shape :=
  .test .stloc_range <|
  .bind .stloc_stack <|
  .bind .stloc_index <|
  .test .stloc_assignable <|
  .done .stloc_result

def stlocRule (n : Nat) (s : State Ty) : Rule (Succ Ty) stlocShape :=
  .test .stloc_range (n ≤ 65534) <|
  .bind .stloc_stack (top1 s.stack) fun (v, rest) =>
  .bind .stloc_index M.locals[n]? fun t =>
  .test .stloc_assignable (T.VerifierAssignableTo v t) <|
  .done .stloc_result ⟨some ⟨rest⟩, []⟩

/-! ## add — add numeric values (§III.3.1) -/

def addShape : Shape :=
  .bind .add_stack <|
  .bind .add_tracked <|
  .test .add_valid <|
  .bind .add_verifiable <|
  .done .add_result

def addRule (s : State Ty) : Rule (Succ Ty) addShape :=
  .bind .add_stack (top2 s.stack) fun (v2, v1, rest) =>
  .bind .add_tracked (kinds2 T v1 v2) fun (k1, k2) =>
  .test .add_valid (addCell k1 k2 ≠ .invalid) <|
  .bind .add_verifiable (addCell k1 k2).result? fun r =>
  .done .add_result ⟨some ⟨T.ofNum r :: rest⟩, []⟩

/-! ## call — call a method (§III.3.19), "typical use" only -/

def callShape : Shape :=
  .bind .call_token <|
  .test .call_accessible <|
  .test .call_not_abstract <|
  .test .call_no_byref_return <|
  .bind .call_stack <|
  .test .call_this <|
  .test .call_args <|
  .done .call_result

def callRule (token : Nat) (s : State Ty) : Rule (Succ Ty) callShape :=
  .bind .call_token (M.callee token) fun m =>
  .test .call_accessible (m.accessible = true) <|
  .test .call_not_abstract (m.abstract = false) <|
  .test .call_no_byref_return (NoByrefReturn T m) <|
  .bind .call_stack (popN m.arity s.stack) fun (actuals, rest) =>
  .test .call_this (ThisAssignable T m actuals) <|
  .test .call_args (Forall₂ T.VerifierAssignableTo (actuals.drop m.thisCount) m.params) <|
  .done .call_result ⟨some ⟨(m.ret.map T.intermediate).toList ++ rest⟩, []⟩

/-! ## leave — exit a protected region of code (§III.3.46) -/

def leaveShape : Shape :=
  .test .leave_target <|
  .test .leave_src_handler <|
  .test .leave_src_protected <|
  .test .leave_src_catch <|
  .test .leave_tgt_handler <|
  .test .leave_tgt_protected <|
  .done .leave_result

def leaveRule (pc target : Nat) : Rule (Succ Ty) leaveShape :=
  .test .leave_target (M.isInstr target = true) <|
  .test .leave_src_handler (LeaveSrcHandler M.blocks pc target) <|
  .test .leave_src_protected (LeaveSrcProtected M.blocks pc target) <|
  .test .leave_src_catch (LeaveSrcCatch M.blocks pc target) <|
  .test .leave_tgt_handler (LeaveTgtHandler M.blocks pc target) <|
  .test .leave_tgt_protected (LeaveTgtProtected M.blocks pc target) <|
  .done .leave_result ⟨none, [(target, ⟨[]⟩)]⟩

/-! ## ldind.<type> — load value indirect onto the stack (§III.3.42) -/

def ldindShape : Shape :=
  .bind .ldind_stack <|
  .test .ldind_address <|
  .bind .ldind_managed <|
  .test .ldind_ref_not_generic <|
  .test .ldind_ref_reference <|
  .test .ldind_assignable <|
  .done .ldind_result

def ldindRule (type : IndType) (s : State Ty) : Rule (Succ Ty) ldindShape :=
  .bind .ldind_stack (top1 s.stack) fun (addr, rest) =>
  .test .ldind_address
    ((T.pointee addr).isSome = true ∨ T.kind addr = some (.num .nativeInt)) <|
  .bind .ldind_managed (T.pointee addr) fun t =>
  .test .ldind_ref_not_generic (type = .ref → T.isGenericParam t = false) <|
  .test .ldind_ref_reference (type = .ref → T.isReference t = true) <|
  .test .ldind_assignable (type ≠ .ref → T.AssignableTo t (T.ofInd type)) <|
  .done .ldind_result ⟨some ⟨ldindResult T type t :: rest⟩, []⟩

/-! ## volatile. — pointer reference is volatile (§III.2.6)

A prefix adds its clauses in front of the rule of the instruction it precedes.
`volatile.` changes nothing about that instruction, so it adds one condition and
two notes. A prefix that changes what the instruction requires or produces, such
as `constrained.` or `readonly.`, is written as a rule of its own for the
prefixed instruction, not in this way. -/

def prefixShape : List Prefix → Shape → Shape
  | [], sh => sh
  | .volatile :: ps, sh =>
    .test .volatile_follows <|
    .note .volatile_repeat <|
    .note .volatile_transparent <|
    prefixShape ps sh

def prefixRule {σ : Type} (op : Op) :
    (ps : List Prefix) → {sh : Shape} → Rule σ sh → Rule σ (prefixShape ps sh)
  | [], _, r => r
  | .volatile :: ps, _, r =>
    .test .volatile_follows (op.volatileAllowed = true) <|
    .note .volatile_repeat <|
    .note .volatile_transparent <|
    prefixRule op ps r

/-! ## Every instruction -/

/-- The shape of the rule for an instruction without prefixes. -/
def Op.shape : Op → Shape
  | .ldloc _ => ldlocShape
  | .stloc _ => stlocShape
  | .add => addShape
  | .call _ => callShape
  | .leave _ => leaveShape
  | .ldind _ => ldindShape

/-- The rule for an instruction without prefixes, at address `pc`, in state `s`. -/
def opRule (pc : Nat) (s : State Ty) : (op : Op) → Rule (Succ Ty) op.shape
  | .ldloc n => ldlocRule T M n s
  | .stloc n => stlocRule T M n s
  | .add => addRule T s
  | .call token => callRule T M token s
  | .leave target => leaveRule M pc target
  | .ldind type => ldindRule T type s

/-- The shape of the rule for an instruction with its prefixes. -/
def Instr.shape (i : Instr) : Shape := prefixShape i.prefixes i.op.shape

/-- The rule for an instruction with its prefixes. -/
def rule (pc : Nat) (i : Instr) (s : State Ty) : Rule (Succ Ty) i.shape :=
  prefixRule i.op i.prefixes (opRule T M pc s i.op)

/-- `Accepted T M pc i s σ`: instruction `i` at address `pc` of method `M`, in
state `s`, is accepted, with successors `σ`. -/
def Accepted (pc : Nat) (i : Instr) (s : State Ty) (σ : Succ Ty) : Prop :=
  (rule T M pc i s).Accepts σ

/-- `Failed T M pc i s c`: clause `c` fails for instruction `i`. -/
def Failed (pc : Nat) (i : Instr) (s : State Ty) (c : ClauseId) : Prop :=
  (rule T M pc i s).Fails c

/-- `Rejected T M pc i s v`: instruction `i` is rejected, with verdict `v`. -/
def Rejected (pc : Nat) (i : Instr) (s : State Ty) (v : Verdict) : Prop :=
  (rule T M pc i s).Rejects v

/-- The checker: the successors, or every clause that failed. -/
def step (pc : Nat) (i : Instr) (s : State Ty) : Result (Succ Ty) :=
  (rule T M pc i s).run

end

/-- The conventions an instruction rests on when it is accepted: the clauses of
its rule that the sources do not supply. -/
def Instr.restsOn (i : Instr) : List ClauseId :=
  i.shape.clauses.filter ClauseId.isConvention

/-! ## Agreement

Each is an instance of a theorem proved once in `Codicil.Proposal.Tree`. -/

section
variable {Ty : Type} {T : Types Ty} {M : Method Ty} {pc : Nat} {i : Instr} {s : State Ty}

/-- **Agreement on acceptance.** -/
theorem step_ok_iff {σ : Succ Ty} : Accepted T M pc i s σ ↔ step T M pc i s = .ok σ :=
  Rule.run_ok_iff _ _

/-- **Agreement on failed clauses.** -/
theorem step_fail_iff {c : ClauseId} :
    Failed T M pc i s c ↔ c ∈ (step T M pc i s).failed :=
  Rule.run_fail_iff _ _

/-- **Agreement on the verdict.** -/
theorem rejected_iff {v : Verdict} :
    Rejected T M pc i s v ↔ (step T M pc i s).verdict? = some v :=
  Rule.run_verdict_iff _ _

/-- **The rules are total.** -/
theorem step_total : (∃ σ, Accepted T M pc i s σ) ∨ (∃ c, Failed T M pc i s c) :=
  Rule.total _

/-- **Acceptance is deterministic.** -/
theorem accepted_unique {σ σ' : Succ Ty}
    (h : Accepted T M pc i s σ) (h' : Accepted T M pc i s σ') : σ = σ' :=
  Rule.accepts_unique _ h h'

/-- **Acceptance and failure exclude each other.** -/
theorem accepted_not_failed {σ : Succ Ty} {c : ClauseId}
    (h : Accepted T M pc i s σ) : ¬ Failed T M pc i s c :=
  Rule.accepts_not_fails _ h

end

/-! ## Checks on the form of the rules, as theorems -/

/-- The shape of every worked rule, and of the `volatile.` prefix. -/
def allShapes : List Shape :=
  [ ldlocShape, stlocShape, addShape, callShape, leaveShape
  , prefixShape [.volatile] ldindShape ]

/-- Every clause belongs to exactly one rule. -/
theorem every_clause_in_one_rule :
    ∀ c ∈ ClauseId.all, ((allShapes.flatMap Shape.clauses).filter (· == c)).length = 1 := by
  decide

/-- A `bind` or `test` line carries a condition; a `note` line and the last line
carry a clause that cannot fail; and the last line defines the result. -/
def Shape.wellKinded : Shape → Bool
  | .done c => c.info.kind == .defines
  | .bind c rest | .test c rest =>
    (match c.info.kind with
      | .requires _ => true
      | _ => false) && rest.wellKinded
  | .note c rest =>
    (match c.info.kind with
      | .requires _ => false
      | _ => true) && rest.wellKinded

theorem shapes_wellKinded : ∀ sh ∈ allShapes, sh.wellKinded = true := by
  decide

/-- Each place where a validity clause needs a verifiability clause, with the
reason it has to. When the verifiability clause fails, the validity clause is
not checked, and the verdict is *unverifiable* although the instruction might
also have been *invalid*. -/
def crossVerdictNotes : List (ClauseId × ClauseId × String) :=
  [ ( .ldind_ref_not_generic, .ldind_managed
    , "The condition is about T, the type addr points to. T exists only when addr is a \
       managed pointer; for a native int address there is no T to test." ) ]

/-- `crossVerdictNotes` lists every such place, and no other. -/
theorem crossVerdict_all_justified :
    allShapes.flatMap Shape.crossVerdict = crossVerdictNotes.map (fun n => (n.1, n.2.1)) := by
  decide

/-! ## One rule restated as a classical inference rule

A tree can be restated in the usual form, premises above and conclusion below,
and the restatement proved. This is `stloc`. -/

theorem stloc_accepts_iff {Ty : Type} {T : Types Ty} {M : Method Ty} {n : Nat} {s : State Ty}
    {σ : Succ Ty} :
    (stlocRule T M n s).Accepts σ ↔
      ∃ v rest t,
        s.stack = v :: rest
        ∧ M.locals[n]? = some t
        ∧ n ≤ 65534
        ∧ T.VerifierAssignableTo v t
        ∧ σ = ⟨some ⟨rest⟩, []⟩ := by
  cases hs : s.stack with
  | nil => simp [stlocRule, Rule.Accepts, top1, hs]
  | cons v rest =>
    simp only [stlocRule, Rule.Accepts, top1, hs]
    constructor
    · intro ⟨hr, a, ha, t, ht, hv, hσ⟩
      cases ha
      exact ⟨v, rest, t, rfl, ht, hr, hv, hσ⟩
    · intro ⟨v', rest', t, hvr, ht, hr, hv, hσ⟩
      cases hvr
      exact ⟨hr, (v, rest), rfl, t, ht, hv, hσ⟩

end Codicil.Proposal
