import Codicil.Proposal.Checker

/-!
# Format proposal: the rules and the checker agree exactly

For every instruction, state and outcome:

* `Step … (.ok σ)` holds if and only if `step …` returns `.ok σ`;
* `Step … (.fail c)` holds if and only if `step …` returns a failure whose list
  of clauses contains `c`.

So the checker accepts exactly what the rules accept, with the same successors,
and reports exactly the clauses the rules say have failed.
-/

namespace Codicil.Proposal

/-- The clauses a result reports as failed; none for a success. -/
def Result.failed {Ty : Type} : Result Ty → List ClauseId
  | .ok _ => []
  | .fail cs => cs

/-! ## Small facts about the checker's helpers -/

@[simp] theorem mem_check {c c' : ClauseId} {b : Bool} :
    c ∈ check c' b ↔ c = c' ∧ b = false := by
  cases b <;> simp [check]

@[simp] theorem check_eq_nil {c : ClauseId} {b : Bool} : check c b = [] ↔ b = true := by
  cases b <;> simp [check]

theorem Result.of_eq_ok {Ty : Type} {fs : List ClauseId} {σ σ' : Succ Ty} :
    Result.of fs σ = .ok σ' ↔ fs = [] ∧ σ = σ' := by
  cases fs <;> simp [Result.of]

@[simp] theorem Result.failed_of {Ty : Type} {fs : List ClauseId} {σ : Succ Ty} :
    (Result.of fs σ).failed = fs := by
  cases fs <;> rfl

@[simp] theorem Result.failed_fail {Ty : Type} {cs : List ClauseId} :
    (Result.fail cs : Result Ty).failed = cs := rfl

@[simp] theorem Result.failed_ok {Ty : Type} {σ : Succ Ty} :
    (Result.ok σ).failed = [] := rfl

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

/-- The top `n` items of a stack, in the order they were pushed, are determined
by the stack. -/
theorem split_iff {α : Type} {st actuals rest : List α} {n : Nat} :
    (st = actuals.reverse ++ rest ∧ actuals.length = n) ↔
      (n ≤ st.length ∧ actuals = (st.take n).reverse ∧ rest = st.drop n) := by
  constructor
  · intro ⟨h, hn⟩
    subst h
    subst hn
    simp
  · intro ⟨hle, ha, hr⟩
    subst ha
    subst hr
    simp
    omega

/-! ## The exception-handling conditions on `leave` -/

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

theorem leaveTgtProtected_iff {blocks : List Block} {src tgt : Nat} :
    leaveTgtProtected blocks src tgt = true ↔ LeaveTgtProtected blocks src tgt := by
  simp [leaveTgtProtected, LeaveTgtProtected]
  grind

/-! ## Per-instruction agreement -/

/-- A function to `Bool` that decides `P` is `false` exactly when `P` fails. -/
theorem eq_false_iff_not {b : Bool} {P : Prop} (h : b = true ↔ P) : b = false ↔ ¬ P := by
  cases b <;> simp_all

section
variable {Ty : Type} {T : Types Ty} {M : Method Ty} {pc : Nat}

theorem thisOk_iff {m : Callee Ty} {actuals : List Ty} :
    thisOk T m actuals = true ↔
      ∀ tt a, m.this = some tt → actuals.head? = some a → T.VerifierAssignableTo a tt := by
  unfold thisOk
  cases hth : m.this <;> cases hh : actuals.head? <;> simp [T.verifierAssignableTo_iff]

theorem noByrefReturn_iff {m : Callee Ty} :
    noByrefReturn T m = true ↔ ∀ r, m.ret = some r → T.pointee r = none := by
  unfold noByrefReturn
  cases hr : m.ret <;> simp

/-! ## ldloc -/

theorem ldloc_ok_iff {n : Nat} {s : State Ty} {σ : Succ Ty} :
    StepOp T M pc (.ldloc n) s (.ok σ) ↔ stepOp T M pc (.ldloc n) s = .ok σ := by
  constructor
  · intro h
    cases h with
    | ldloc_ok hi hr hinit hres =>
      subst hres
      simp_all [stepOp, Result.of_eq_ok, Clause]
  · intro h
    cases hL : M.locals[n]? with
    | none => simp [stepOp, hL] at h
    | some t =>
      simp [stepOp, hL, Result.of_eq_ok] at h
      obtain ⟨⟨hr, hinit⟩, rfl⟩ := h
      exact .ldloc_ok hL hr hinit rfl

theorem ldloc_fail_iff {n : Nat} {s : State Ty} {c : ClauseId} :
    StepOp T M pc (.ldloc n) s (.fail c) ↔ c ∈ (stepOp T M pc (.ldloc n) s).failed := by
  constructor
  · intro h
    cases h with
    | ldloc_fail_index hv =>
      cases hL : M.locals[n]? with
      | none => simp [stepOp, hL]
      | some t => exact absurd ⟨t, hL⟩ hv
    | ldloc_fail_range hv =>
      cases hL : M.locals[n]? <;> simp_all [stepOp, Violated]
    | ldloc_fail_init hv =>
      cases hL : M.locals[n]? <;> simp_all [stepOp, Violated]
  · intro h
    cases hL : M.locals[n]? with
    | none =>
      simp [stepOp, hL] at h
      rcases h with rfl | ⟨rfl, hr⟩ | ⟨rfl, hi⟩
      · exact .ldloc_fail_index (by simp [Violated, hL])
      · exact .ldloc_fail_range (by simpa [Violated] using hr)
      · exact .ldloc_fail_init (by simpa [Violated] using hi)
    | some t =>
      simp [stepOp, hL] at h
      rcases h with ⟨rfl, hr⟩ | ⟨rfl, hi⟩
      · exact .ldloc_fail_range (by simpa [Violated] using hr)
      · exact .ldloc_fail_init (by simpa [Violated] using hi)

/-! ## stloc -/

theorem stloc_ok_iff {n : Nat} {s : State Ty} {σ : Succ Ty} :
    StepOp T M pc (.stloc n) s (.ok σ) ↔ stepOp T M pc (.stloc n) s = .ok σ := by
  constructor
  · intro h
    cases h with
    | stloc_ok hs hi hr ha hres =>
      subst hres
      have ha' := (T.verifierAssignableTo_iff _ _).2 ha
      simp_all [stepOp, Result.of_eq_ok, Clause]
  · intro h
    rcases hS : s.stack with _ | ⟨v, rest⟩ <;> cases hL : M.locals[n]? <;>
      simp [stepOp, hS, hL, Result.of_eq_ok] at h
    obtain ⟨⟨hr, ha⟩, rfl⟩ := h
    exact .stloc_ok hS hL hr ((T.verifierAssignableTo_iff _ _).1 ha) rfl

theorem stloc_fail_iff {n : Nat} {s : State Ty} {c : ClauseId} :
    StepOp T M pc (.stloc n) s (.fail c) ↔ c ∈ (stepOp T M pc (.stloc n) s).failed := by
  constructor
  · intro h
    cases h with
    | stloc_fail_stack hv =>
      rcases hS : s.stack with _ | ⟨v, rest⟩
      · cases hL : M.locals[n]? <;> simp [stepOp, hS, hL]
      · exact absurd ⟨v, rest, hS⟩ hv
    | stloc_fail_index hv =>
      cases hL : M.locals[n]? with
      | none => rcases hS : s.stack with _ | ⟨v, rest⟩ <;> simp [stepOp, hS, hL]
      | some t => exact absurd ⟨t, hL⟩ hv
    | stloc_fail_range hv =>
      rcases hS : s.stack with _ | ⟨v, rest⟩ <;> cases hL : M.locals[n]? <;>
        simp_all [stepOp, Violated]
    | stloc_fail_assignable hs hi hv =>
      have hv' := (eq_false_iff_not (T.verifierAssignableTo_iff _ _)).2 hv
      simp_all [stepOp, Clause]
  · intro h
    rcases hS : s.stack with _ | ⟨v, rest⟩ <;> cases hL : M.locals[n]? <;>
      simp [stepOp, hS, hL] at h
    · rcases h with rfl | rfl | ⟨rfl, hr⟩
      · exact .stloc_fail_stack (by simp [Violated, hS])
      · exact .stloc_fail_index (by simp [Violated, hL])
      · exact .stloc_fail_range (by simpa [Violated] using hr)
    · rcases h with rfl | ⟨rfl, hr⟩
      · exact .stloc_fail_stack (by simp [Violated, hS])
      · exact .stloc_fail_range (by simpa [Violated] using hr)
    · rcases h with rfl | ⟨rfl, hr⟩
      · exact .stloc_fail_index (by simp [Violated, hL])
      · exact .stloc_fail_range (by simpa [Violated] using hr)
    · rcases h with ⟨rfl, hr⟩ | ⟨rfl, ha⟩
      · exact .stloc_fail_range (by simpa [Violated] using hr)
      · exact .stloc_fail_assignable hS hL
          ((eq_false_iff_not (T.verifierAssignableTo_iff _ _)).1 ha)

/-! ## add -/

theorem add_ok_iff {s : State Ty} {σ : Succ Ty} :
    StepOp T M pc .add s (.ok σ) ↔ stepOp T M pc .add s = .ok σ := by
  constructor
  · intro h
    cases h with
    | add_ok hs ht hv hver hres =>
      subst hres
      obtain ⟨h1, h2⟩ := ht
      simp_all [stepOp, Clause]
  · intro h
    rcases hS : s.stack with _ | ⟨v2, _ | ⟨v1, rest⟩⟩
    · simp [stepOp, hS] at h
    · simp [stepOp, hS] at h
    · cases hk1 : T.kind v1 <;> cases hk2 : T.kind v2 <;>
        simp [stepOp, hS, hk1, hk2] at h
      rename_i k1 k2
      cases hc : addCell k1 k2 <;> simp [hc] at h
      subst h
      exact .add_ok hS ⟨hk1, hk2⟩ (by simp [Clause, hc]) hc rfl

theorem add_fail_iff {s : State Ty} {c : ClauseId} :
    StepOp T M pc .add s (.fail c) ↔ c ∈ (stepOp T M pc .add s).failed := by
  constructor
  · intro h
    cases h with
    | add_fail_stack hv =>
      rcases hS : s.stack with _ | ⟨v2, _ | ⟨v1, rest⟩⟩
      · simp [stepOp, hS]
      · simp [stepOp, hS]
      · exact absurd ⟨v2, v1, rest, hS⟩ hv
    | add_fail_tracked hs hv =>
      rename_i v1 v2 rest
      cases hk1 : T.kind v1 <;> cases hk2 : T.kind v2 <;> simp_all [stepOp, Violated, Clause]
    | add_fail_valid hs ht hv =>
      obtain ⟨h1, h2⟩ := ht
      simp_all [stepOp, Violated, Clause]
    | add_fail_verifiable hs ht hval hv =>
      obtain ⟨h1, h2⟩ := ht
      rename_i k1 k2
      cases hc : addCell k1 k2 <;> simp_all [stepOp, Violated, Clause]
  · intro h
    rcases hS : s.stack with _ | ⟨v2, _ | ⟨v1, rest⟩⟩
    · simp [stepOp, hS] at h
      subst h
      exact .add_fail_stack (by simp [Violated, hS])
    · simp [stepOp, hS] at h
      subst h
      exact .add_fail_stack (by simp [Violated, hS])
    · cases hk1 : T.kind v1 <;> cases hk2 : T.kind v2 <;>
        simp [stepOp, hS, hk1, hk2] at h
      · subst h
        exact .add_fail_tracked hS (by simp [Violated, hk1])
      · subst h
        exact .add_fail_tracked hS (by simp [Violated, hk1])
      · subst h
        exact .add_fail_tracked hS (by simp [Violated, hk2])
      · rename_i k1 k2
        cases hc : addCell k1 k2 <;> simp [hc] at h
        · subst h
          exact .add_fail_verifiable hS ⟨hk1, hk2⟩ (by simp [Clause, hc]) (by simp [Violated, hc])
        · subst h
          exact .add_fail_valid hS ⟨hk1, hk2⟩ (by simp [Violated, hc])

/-! ## call -/

theorem call_ok_iff {tok : Nat} {s : State Ty} {σ : Succ Ty} :
    StepOp T M pc (.call tok) s (.ok σ) ↔ stepOp T M pc (.call tok) s = .ok σ := by
  constructor
  · intro h
    cases h with
    | call_ok htok hst hthis hargs hacc habs hby hres =>
      subst hres
      obtain ⟨hle, ha, hr⟩ := split_iff.1 hst
      subst ha
      subst hr
      have htok : M.callee tok = some _ := htok
      have hacc : _ = true := hacc
      have habs : _ = false := habs
      have h1 := thisOk_iff.2 hthis
      have h2 := (all2_iff T.verifierAssignableTo_iff _ _).2 hargs
      have h3 := noByrefReturn_iff.2 hby
      simp [stepOp, htok, hle, Result.of_eq_ok, hacc, habs, h1, h2, h3]
  · intro h
    cases htok : M.callee tok with
    | none => simp [stepOp, htok] at h
    | some m =>
      by_cases hle : m.arity ≤ s.stack.length
      · simp [stepOp, htok, hle, Result.of_eq_ok] at h
        obtain ⟨⟨hthis, hargs, hacc, habs, hby⟩, rfl⟩ := h
        exact .call_ok htok (split_iff.2 ⟨hle, rfl, rfl⟩) (thisOk_iff.1 hthis)
          ((all2_iff T.verifierAssignableTo_iff _ _).1 hargs) hacc habs
          (noByrefReturn_iff.1 hby) rfl
      · simp [stepOp, htok, hle] at h

theorem call_fail_iff {tok : Nat} {s : State Ty} {c : ClauseId} :
    StepOp T M pc (.call tok) s (.fail c) ↔ c ∈ (stepOp T M pc (.call tok) s).failed := by
  constructor
  · intro h
    cases h with
    | call_fail_token hv =>
      cases htok : M.callee tok with
      | none => simp [stepOp, htok]
      | some m => exact absurd ⟨m, htok⟩ hv
    | call_fail_stack htok hv =>
      rename_i m
      have htok : M.callee tok = some m := htok
      by_cases hle : m.arity ≤ s.stack.length
      · exact absurd ⟨_, _, split_iff.2 ⟨hle, rfl, rfl⟩⟩ hv
      · simp [stepOp, htok, hle]
    | call_fail_this htok hst hv =>
      have htok : M.callee tok = some _ := htok
      obtain ⟨hle, ha, hr⟩ := split_iff.1 hst
      subst ha
      subst hr
      have h1 := (eq_false_iff_not thisOk_iff).2 hv
      simp [stepOp, htok, hle, h1]
    | call_fail_args htok hst hv =>
      have htok : M.callee tok = some _ := htok
      obtain ⟨hle, ha, hr⟩ := split_iff.1 hst
      subst ha
      subst hr
      have h1 := (eq_false_iff_not (all2_iff T.verifierAssignableTo_iff _ _)).2 hv
      simp [stepOp, htok, hle, h1]
    | call_fail_accessible htok hv =>
      rename_i m
      have htok : M.callee tok = some m := htok
      have hv' : m.accessible = false := by simpa [Violated] using hv
      by_cases hle : m.arity ≤ s.stack.length <;> simp [stepOp, htok, hle, hv']
    | call_fail_abstract htok hv =>
      rename_i m
      have htok : M.callee tok = some m := htok
      have hv' : m.abstract = true := by simpa [Violated] using hv
      by_cases hle : m.arity ≤ s.stack.length <;> simp [stepOp, htok, hle, hv']
    | call_fail_byref_return htok hv =>
      rename_i m
      have htok : M.callee tok = some m := htok
      have h1 := (eq_false_iff_not noByrefReturn_iff).2 hv
      by_cases hle : m.arity ≤ s.stack.length <;> simp [stepOp, htok, hle, h1]
  · intro h
    cases htok : M.callee tok with
    | none =>
      simp [stepOp, htok] at h
      subst h
      exact .call_fail_token (by simp [Violated, htok])
    | some m =>
      have facts : ∀ {c : ClauseId},
          (c = .call_accessible ∧ m.accessible = false)
          ∨ (c = .call_not_abstract ∧ m.abstract = true)
          ∨ (c = .call_no_byref_return ∧ noByrefReturn T m = false) →
          StepOp T M pc (.call tok) s (.fail c) := by
        intro c hc
        rcases hc with ⟨rfl, hacc⟩ | ⟨rfl, habs⟩ | ⟨rfl, hby⟩
        · exact .call_fail_accessible htok (by simp [Violated, hacc])
        · exact .call_fail_abstract htok (by simp [Violated, habs])
        · exact .call_fail_byref_return htok ((eq_false_iff_not noByrefReturn_iff).1 hby)
      by_cases hle : m.arity ≤ s.stack.length
      · simp [stepOp, htok, hle] at h
        rcases h with ⟨rfl, hthis⟩ | ⟨rfl, hargs⟩ | hrest
        · exact .call_fail_this htok (split_iff.2 ⟨hle, rfl, rfl⟩)
            ((eq_false_iff_not thisOk_iff).1 hthis)
        · exact .call_fail_args htok (split_iff.2 ⟨hle, rfl, rfl⟩)
            ((eq_false_iff_not (all2_iff T.verifierAssignableTo_iff _ _)).1 hargs)
        · exact facts hrest
      · simp [stepOp, htok, hle] at h
        rcases h with rfl | hrest
        · refine .call_fail_stack htok ?_
          intro ⟨actuals, rest, hst⟩
          exact hle (split_iff.1 hst).1
        · exact facts hrest

/-! ## leave -/

theorem leave_ok_iff {tgt : Nat} {s : State Ty} {σ : Succ Ty} :
    StepOp T M pc (.leave tgt) s (.ok σ) ↔ stepOp T M pc (.leave tgt) s = .ok σ := by
  constructor
  · intro h
    cases h with
    | leave_ok h1 h2 h3 h4 h5 h6 hres =>
      subst hres
      have h2 := leaveSrcHandler_iff.2 h2
      have h3 := leaveSrcProtected_iff.2 h3
      have h4 := leaveSrcCatch_iff.2 h4
      have h5 := leaveTgtHandler_iff.2 h5
      have h6 := leaveTgtProtected_iff.2 h6
      simp_all [stepOp, Result.of_eq_ok, Clause]
  · intro h
    simp [stepOp, Result.of_eq_ok] at h
    obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, rfl⟩ := h
    exact .leave_ok h1 (leaveSrcHandler_iff.1 h2) (leaveSrcProtected_iff.1 h3)
      (leaveSrcCatch_iff.1 h4) (leaveTgtHandler_iff.1 h5) (leaveTgtProtected_iff.1 h6) rfl

theorem leave_fail_iff {tgt : Nat} {s : State Ty} {c : ClauseId} :
    StepOp T M pc (.leave tgt) s (.fail c) ↔ c ∈ (stepOp T M pc (.leave tgt) s).failed := by
  constructor
  · intro h
    cases h with
    | leave_fail_target hv => simp_all [stepOp, Violated]
    | leave_fail_src_handler hv =>
      have := (eq_false_iff_not leaveSrcHandler_iff).2 hv
      simp_all [stepOp]
    | leave_fail_src_protected hv =>
      have := (eq_false_iff_not leaveSrcProtected_iff).2 hv
      simp_all [stepOp]
    | leave_fail_src_catch hv =>
      have := (eq_false_iff_not leaveSrcCatch_iff).2 hv
      simp_all [stepOp]
    | leave_fail_tgt_handler hv =>
      have := (eq_false_iff_not leaveTgtHandler_iff).2 hv
      simp_all [stepOp]
    | leave_fail_tgt_protected hv =>
      have := (eq_false_iff_not leaveTgtProtected_iff).2 hv
      simp_all [stepOp]
  · intro h
    simp [stepOp] at h
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact .leave_fail_target (by simp [Violated, h])
    · exact .leave_fail_src_handler ((eq_false_iff_not leaveSrcHandler_iff).1 h)
    · exact .leave_fail_src_protected ((eq_false_iff_not leaveSrcProtected_iff).1 h)
    · exact .leave_fail_src_catch ((eq_false_iff_not leaveSrcCatch_iff).1 h)
    · exact .leave_fail_tgt_handler ((eq_false_iff_not leaveTgtHandler_iff).1 h)
    · exact .leave_fail_tgt_protected ((eq_false_iff_not leaveTgtProtected_iff).1 h)

/-! ## ldind -/

theorem ldind_ok_iff {type : IndType} {s : State Ty} {σ : Succ Ty} :
    StepOp T M pc (.ldind type) s (.ok σ) ↔ stepOp T M pc (.ldind type) s = .ok σ := by
  constructor
  · intro h
    cases h with
    | ldind_ok hs haddr hm hng hrr has hres =>
      subst hres
      have hs : s.stack = _ := hs
      have hm : T.pointee _ = some _ := hm
      by_cases htype : type = .ref
      · have h1 := hng htype
        have h2 := hrr htype
        simp [stepOp, hs, hm, htype, h1, h2, Result.of_eq_ok]
      · have h1 := (T.assignableTo_iff _ _).2 (has htype)
        simp [stepOp, hs, hm, htype, h1, Result.of_eq_ok]
  · intro h
    rcases hS : s.stack with _ | ⟨addr, rest⟩
    · simp [stepOp, hS] at h
    · cases hp : T.pointee addr with
      | none =>
        by_cases hk : T.kind addr = some (.num .nativeInt) <;>
          simp [stepOp, hS, hp, hk] at h
      | some t =>
        by_cases htype : type = .ref
        · subst htype
          by_cases hg : T.isGenericParam t = true
          · simp [stepOp, hS, hp, hg] at h
          · simp [stepOp, hS, hp, hg, Result.of_eq_ok] at h
            obtain ⟨hr, rfl⟩ := h
            exact .ldind_ok hS (.inl ⟨t, hp⟩) hp (fun _ => by simpa using hg) (fun _ => hr)
              (fun hne => absurd rfl hne) rfl
        · simp [stepOp, hS, hp, htype, Result.of_eq_ok] at h
          obtain ⟨ha, rfl⟩ := h
          exact .ldind_ok hS (.inl ⟨t, hp⟩) hp (fun h' => absurd h' htype)
            (fun h' => absurd h' htype) (fun _ => (T.assignableTo_iff _ _).1 ha) rfl

theorem ldind_fail_iff {type : IndType} {s : State Ty} {c : ClauseId} :
    StepOp T M pc (.ldind type) s (.fail c) ↔ c ∈ (stepOp T M pc (.ldind type) s).failed := by
  constructor
  · intro h
    cases h with
    | ldind_fail_stack hv =>
      rcases hS : s.stack with _ | ⟨addr, rest⟩
      · simp [stepOp, hS]
      · exact absurd ⟨addr, rest, hS⟩ hv
    | ldind_fail_address hs hv =>
      rename_i addr rest
      have hs : s.stack = addr :: rest := hs
      cases hp : T.pointee addr with
      | some t => exact absurd (.inl ⟨t, hp⟩) hv
      | none =>
        have hk : ¬ T.kind addr = some (.num .nativeInt) := fun hk => hv (.inr hk)
        simp [stepOp, hs, hp, hk]
    | ldind_fail_managed hs haddr hv =>
      rename_i addr rest
      have hs : s.stack = addr :: rest := hs
      cases hp : T.pointee addr with
      | some t => exact absurd ⟨t, hp⟩ hv
      | none =>
        have hk : T.kind addr = some (.num .nativeInt) := by
          rcases haddr with ⟨t', ht'⟩ | hk
          · simp [hp] at ht'
          · exact hk
        simp [stepOp, hs, hp, hk]
    | ldind_fail_ref_not_generic hs hm hv =>
      rename_i addr t rest
      have hs : s.stack = addr :: rest := hs
      have hm : T.pointee addr = some t := hm
      have hv' : type = .ref ∧ T.isGenericParam t = true := by
        simpa [Violated] using hv
      simp [stepOp, hs, hm, hv'.1, hv'.2]
    | ldind_fail_ref_reference hs hm hng hv =>
      rename_i addr t rest
      have hs : s.stack = addr :: rest := hs
      have hm : T.pointee addr = some t := hm
      have hv' : type = .ref ∧ T.isReference t = false := by
        simpa [Violated] using hv
      have hg := hng hv'.1
      simp [stepOp, hs, hm, hv'.1, hv'.2, hg]
    | ldind_fail_assignable hs hm hv =>
      rename_i addr t rest
      have hs : s.stack = addr :: rest := hs
      have hm : T.pointee addr = some t := hm
      have hv' : type ≠ .ref ∧ ¬ T.AssignableTo t (T.ofInd type) := by
        simpa [Violated] using hv
      have h1 := (eq_false_iff_not (T.assignableTo_iff _ _)).2 hv'.2
      simp [stepOp, hs, hm, hv'.1, h1]
  · intro h
    rcases hS : s.stack with _ | ⟨addr, rest⟩
    · simp [stepOp, hS] at h
      subst h
      exact .ldind_fail_stack (by simp [Violated, hS])
    · cases hp : T.pointee addr with
      | none =>
        by_cases hk : T.kind addr = some (.num .nativeInt)
        · simp [stepOp, hS, hp, hk] at h
          subst h
          exact .ldind_fail_managed hS (.inr hk) (by simp [Violated, hp])
        · simp [stepOp, hS, hp, hk] at h
          subst h
          exact .ldind_fail_address hS (by simp [Violated, hp, hk])
      | some t =>
        by_cases htype : type = .ref
        · subst htype
          by_cases hg : T.isGenericParam t = true
          · simp [stepOp, hS, hp, hg] at h
            subst h
            exact .ldind_fail_ref_not_generic hS hp (by simp [Violated, hg])
          · simp [stepOp, hS, hp, hg] at h
            obtain ⟨rfl, hr⟩ := h
            exact .ldind_fail_ref_reference hS hp (fun _ => by simpa using hg)
              (by simp [Violated, hr])
        · simp [stepOp, hS, hp, htype] at h
          obtain ⟨rfl, ha⟩ := h
          refine .ldind_fail_assignable hS hp ?_
          intro himp
          exact (eq_false_iff_not (T.assignableTo_iff _ _)).1 ha (himp htype)

/-! ## Every instruction without prefixes -/

/-- The rules accept an unprefixed instruction, with given successors, exactly
when the checker does. -/
theorem stepOp_ok_iff {op : Op} {s : State Ty} {σ : Succ Ty} :
    StepOp T M pc op s (.ok σ) ↔ stepOp T M pc op s = .ok σ := by
  cases op with
  | ldloc n => exact ldloc_ok_iff
  | stloc n => exact stloc_ok_iff
  | add => exact add_ok_iff
  | call tok => exact call_ok_iff
  | leave tgt => exact leave_ok_iff
  | ldind type => exact ldind_ok_iff

/-- The rules say clause `c` fails for an unprefixed instruction exactly when
the checker reports `c`. -/
theorem stepOp_fail_iff {op : Op} {s : State Ty} {c : ClauseId} :
    StepOp T M pc op s (.fail c) ↔ c ∈ (stepOp T M pc op s).failed := by
  cases op with
  | ldloc n => exact ldloc_fail_iff
  | stloc n => exact stloc_fail_iff
  | add => exact add_fail_iff
  | call tok => exact call_fail_iff
  | leave tgt => exact leave_fail_iff
  | ldind type => exact ldind_fail_iff

/-! ## Prefixed instructions -/

theorem stepPrefixed_ok_iff {op : Op} {s : State Ty} {σ : Succ Ty} :
    ∀ ps, Step T M pc ⟨ps, op⟩ s (.ok σ) ↔ stepPrefixed T M pc op s ps = .ok σ
  | [] => by
    constructor
    · intro h
      cases h with
      | plain h => exact stepOp_ok_iff.1 h
    · intro h
      exact .plain (stepOp_ok_iff.2 h)
  | .volatile :: ps => by
    have ih := stepPrefixed_ok_iff (op := op) (s := s) (σ := σ) ps
    constructor
    · intro h
      cases h with
      | volatile_ok hf ht =>
        have hf : op.volatileAllowed = true := hf
        simp [stepPrefixed, ih.1 ht, Result.of_eq_ok, hf]
    · intro h
      simp only [stepPrefixed] at h
      cases hr : stepPrefixed T M pc op s ps with
      | ok σ' =>
        simp [hr, Result.of_eq_ok] at h
        obtain ⟨hf, rfl⟩ := h
        exact .volatile_ok hf (stepPrefixed_ok_iff ps |>.2 hr)
      | fail cs => simp [hr] at h

theorem stepPrefixed_fail_iff {op : Op} {s : State Ty} {c : ClauseId} :
    ∀ ps, Step T M pc ⟨ps, op⟩ s (.fail c) ↔ c ∈ (stepPrefixed T M pc op s ps).failed
  | [] => by
    constructor
    · intro h
      cases h with
      | plain h => exact stepOp_fail_iff.1 h
    · intro h
      exact .plain (stepOp_fail_iff.2 h)
  | .volatile :: ps => by
    have ih := stepPrefixed_fail_iff (op := op) (s := s) (c := c) ps
    constructor
    · intro h
      cases h with
      | volatile_fail_follows hv =>
        have hv : op.volatileAllowed = false := by simpa [Violated] using hv
        cases hr : stepPrefixed T M pc op s ps <;> simp [stepPrefixed, hr, hv]
      | volatile_fail_inner ht =>
        have hmem := ih.1 ht
        cases hr : stepPrefixed T M pc op s ps with
        | ok σ' => simp [hr] at hmem
        | fail cs =>
          simp [hr] at hmem
          simp [stepPrefixed, hr, hmem]
    · intro h
      cases hr : stepPrefixed T M pc op s ps with
      | ok σ' =>
        simp [stepPrefixed, hr] at h
        obtain ⟨rfl, hf⟩ := h
        exact .volatile_fail_follows (by simp [Violated, hf])
      | fail cs =>
        simp [stepPrefixed, hr] at h
        rcases h with ⟨rfl, hf⟩ | hmem
        · exact .volatile_fail_follows (by simp [Violated, hf])
        · exact .volatile_fail_inner (ih.2 (by simp [hr, hmem]))

/-! ## The agreement theorems -/

/-- **Agreement on acceptance.** The rules accept an instruction, with given
successors, exactly when the checker returns those successors. -/
theorem step_ok_iff {i : Instr} {s : State Ty} {σ : Succ Ty} :
    Step T M pc i s (.ok σ) ↔ step T M pc i s = .ok σ := by
  cases i with
  | mk ps op => exact stepPrefixed_ok_iff ps

/-- **Agreement on failed clauses.** The rules say clause `c` fails exactly when
the checker reports `c` among the failed clauses. -/
theorem step_fail_iff {i : Instr} {s : State Ty} {c : ClauseId} :
    Step T M pc i s (.fail c) ↔ c ∈ (step T M pc i s).failed := by
  cases i with
  | mk ps op => exact stepPrefixed_fail_iff ps

/-! ## Consequences -/

theorem Result.of_ne_fail_nil {fs : List ClauseId} {σ : Succ Ty} :
    Result.of fs σ ≠ .fail [] := by
  cases fs <;> simp [Result.of]

/-- A failure the checker reports for an unprefixed instruction names at least
one clause. -/
theorem stepOp_fail_ne_nil {op : Op} {s : State Ty} {cs : List ClauseId}
    (h : stepOp T M pc op s = .fail cs) : cs ≠ [] := by
  intro hnil
  subst hnil
  cases op <;> simp only [stepOp] at h <;> (repeat' split at h) <;>
    first
    | exact absurd h Result.of_ne_fail_nil
    | simp at h

theorem stepPrefixed_fail_ne_nil {op : Op} {s : State Ty} :
    ∀ ps {cs : List ClauseId}, stepPrefixed T M pc op s ps = .fail cs → cs ≠ []
  | [], _, h => stepOp_fail_ne_nil h
  | .volatile :: ps, cs, h => by
    intro hnil
    subst hnil
    simp only [stepPrefixed] at h
    cases hr : stepPrefixed T M pc op s ps with
    | ok σ' =>
      rw [hr] at h
      exact absurd h Result.of_ne_fail_nil
    | fail cs' =>
      rw [hr] at h
      have := stepPrefixed_fail_ne_nil ps hr
      simp at h
      exact this h.2

/-- A failure the checker reports names at least one clause. -/
theorem step_fail_ne_nil {i : Instr} {s : State Ty} {cs : List ClauseId}
    (h : step T M pc i s = .fail cs) : cs ≠ [] :=
  stepPrefixed_fail_ne_nil i.prefixes h

/-- **The rules are total.** Every instruction in every state is accepted or has
a failed clause. -/
theorem step_total (i : Instr) (s : State Ty) :
    (∃ σ, Step T M pc i s (.ok σ)) ∨ (∃ c, Step T M pc i s (.fail c)) := by
  cases hres : step T M pc i s with
  | ok σ => exact .inl ⟨σ, step_ok_iff.2 hres⟩
  | fail cs =>
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil cs (step_fail_ne_nil hres)
    exact .inr ⟨c, step_fail_iff.2 (by simp [hres, hc])⟩

/-- **Acceptance is deterministic.** An instruction has at most one set of
successors. -/
theorem step_ok_unique {i : Instr} {s : State Ty} {σ σ' : Succ Ty}
    (h : Step T M pc i s (.ok σ)) (h' : Step T M pc i s (.ok σ')) : σ = σ' := by
  have h1 := step_ok_iff.1 h
  have h2 := step_ok_iff.1 h'
  rw [h1] at h2
  exact Result.ok.inj h2

/-- **Acceptance and failure exclude each other.** -/
theorem step_ok_not_fail {i : Instr} {s : State Ty} {σ : Succ Ty} {c : ClauseId}
    (h : Step T M pc i s (.ok σ)) : ¬ Step T M pc i s (.fail c) := by
  intro h'
  have h1 := step_ok_iff.1 h
  have h2 := step_fail_iff.1 h'
  simp [h1] at h2

/-- **Agreement on the verdict.** The rules reject an instruction with verdict
`v` exactly when the checker's verdict is `v`. -/
theorem rejected_iff {i : Instr} {s : State Ty} {v : Verdict} :
    Rejected T M pc i s v ↔ (step T M pc i s).verdict? = some v := by
  have hmem : ∀ c, Step T M pc i s (.fail c) ↔ c ∈ (step T M pc i s).failed :=
    fun _ => step_fail_iff
  cases hres : step T M pc i s with
  | ok σ =>
    simp only [hres, Result.failed_ok, List.not_mem_nil, iff_false] at hmem
    simp only [Result.verdict?]
    constructor
    · intro h
      cases h with
      | invalid h1 _ => exact absurd h1 (hmem _)
      | unverifiable h1 _ => exact absurd h1 (hmem _)
    · intro h
      cases h
  | fail cs =>
    have hne := step_fail_ne_nil hres
    simp only [hres, Result.failed_fail] at hmem
    simp only [Result.verdict?, verdictOf, Option.some.injEq]
    constructor
    · intro h
      cases h with
      | invalid h1 h2 =>
        have hany : cs.any (fun c => decide (c.onFail = .invalid)) = true := by
          simp only [List.any_eq_true, decide_eq_true_eq]
          exact ⟨_, (hmem _).1 h1, h2⟩
        simp [hany]
      | unverifiable h1 h2 =>
        have hany : cs.any (fun c => decide (c.onFail = .invalid)) = false := by
          simp only [List.any_eq_false, decide_eq_true_eq]
          intro c hc
          exact h2 c ((hmem c).2 hc)
        simp [hany]
    · intro h
      by_cases hany : cs.any (fun c => decide (c.onFail = .invalid)) = true
      · simp [hany] at h
        subst h
        simp only [List.any_eq_true, decide_eq_true_eq] at hany
        obtain ⟨c, hc, hinv⟩ := hany
        exact .invalid ((hmem c).2 hc) hinv
      · simp [hany] at h
        subst h
        obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil cs hne
        refine .unverifiable ((hmem c).2 hc) ?_
        intro c' hc' hinv
        apply hany
        simp only [List.any_eq_true, decide_eq_true_eq]
        exact ⟨c', (hmem c').1 hc', hinv⟩

end

end Codicil.Proposal
