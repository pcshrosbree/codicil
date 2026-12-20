import Codicil.Proposal.Clauses

/-!
# Format proposal: rules as clause trees

An instruction's rule is written once, as a *clause tree*: its clauses in order,
each with the condition it states. From a tree come, by definitions given once
in this file and not per instruction:

* `Rule.Accepts`: when the rule accepts, and with what result;
* `Rule.Fails`: which clauses fail. A clause fails when the clauses it needs
  hold and its own condition does not;
* `Rule.run`: the executable checker.

The theorems at the end prove, once for every tree, that `run` agrees exactly
with `Accepts` and `Fails`.

**What a clause needs is part of the tree's type.** A `bind` clause finds a
value that later clauses use: the top of the stack, the type of a local. The
clauses below a `bind` need it; if it fails they cannot be stated, and are not
reported. A `test` clause binds nothing, and the clauses after it are checked
whether or not it holds. The `Shape` of a tree records this, and Lean checks
every tree against its declared shape.
-/

namespace Codicil.Proposal

/-- The result of checking: a value, or every clause that failed. -/
inductive Result (σ : Type) where
  | ok (value : σ)
  | fail (clauses : List ClauseId)

/-- The clauses a result reports as failed; none for a success. -/
def Result.failed {σ : Type} : Result σ → List ClauseId
  | .ok _ => []
  | .fail cs => cs

/-- Add one more failed clause to a result. -/
def Result.addFailure {σ : Type} (c : ClauseId) : Result σ → Result σ
  | .ok _ => .fail [c]
  | .fail cs => .fail (c :: cs)

/-- The verdict of a result, when it is a failure. -/
def Result.verdict? {σ : Type} : Result σ → Option Verdict
  | .ok _ => none
  | .fail cs => some (verdictOf cs)

/-- The clauses of a rule, in order, and what each does. -/
inductive Shape where
  /-- The last clause: it defines the result. -/
  | done (c : ClauseId)
  /-- A condition that finds a value the later clauses use. They need it. -/
  | bind (c : ClauseId) (rest : Shape)
  /-- A condition that finds nothing. The later clauses do not need it. -/
  | test (c : ClauseId) (rest : Shape)
  /-- A clause that always holds: a definition, or a recorded choice to accept. -/
  | note (c : ClauseId) (rest : Shape)
  deriving DecidableEq, Repr

/-- A rule with results in `σ`, of a given shape. -/
inductive Rule (σ : Type) : Shape → Type 1 where
  /-- Clause `c` defines the result. -/
  | done (c : ClauseId) (result : σ) : Rule σ (.done c)
  /-- Clause `c` holds when `found` is `some a`; the rest of the rule may use `a`. -/
  | bind (c : ClauseId) {α : Type} (found : Option α) {rest : Shape}
      (next : α → Rule σ rest) : Rule σ (.bind c rest)
  /-- Clause `c` holds when `p` does. -/
  | test (c : ClauseId) (p : Prop) [Decidable p] {rest : Shape}
      (next : Rule σ rest) : Rule σ (.test c rest)
  /-- Clause `c` always holds. -/
  | note (c : ClauseId) {rest : Shape} (next : Rule σ rest) : Rule σ (.note c rest)

/-- `r.Accepts x`: every clause of `r` holds, and the result is `x`. -/
def Rule.Accepts {σ : Type} : {sh : Shape} → Rule σ sh → σ → Prop
  | _, .done _ result, x => x = result
  | _, .bind _ found next, x => ∃ a, found = some a ∧ (next a).Accepts x
  | _, @Rule.test _ _ p _ _ next, x => p ∧ next.Accepts x
  | _, .note _ next, x => next.Accepts x

/-- `r.Fails c`: clause `c` of `r` fails. Its condition does not hold, although
every `bind` clause above it does. -/
def Rule.Fails {σ : Type} : {sh : Shape} → Rule σ sh → ClauseId → Prop
  | _, .done _ _, _ => False
  | _, .bind c found next, c' =>
    (found = none ∧ c' = c) ∨ ∃ a, found = some a ∧ (next a).Fails c'
  | _, @Rule.test _ c p _ _ next, c' => (¬ p ∧ c' = c) ∨ next.Fails c'
  | _, .note _ next, c' => next.Fails c'

/-- Check a rule: the result, or every clause that fails. -/
def Rule.run {σ : Type} : {sh : Shape} → Rule σ sh → Result σ
  | _, .done _ result => .ok result
  | _, .bind c found next =>
    match found with
    | none => .fail [c]
    | some a => (next a).run
  | _, @Rule.test _ c p inst _ next =>
    @ite _ p inst next.run (next.run.addFailure c)
  | _, .note _ next => next.run

/-! ## What a shape says -/

/-- Every clause of the shape, in order. -/
def Shape.clauses : Shape → List ClauseId
  | .done c => [c]
  | .bind c rest | .test c rest | .note c rest => c :: rest.clauses

/-- For each clause of the shape, the clauses it needs: the `bind` clauses
above it. -/
def Shape.needs : Shape → List (ClauseId × List ClauseId)
  | .done c => [(c, [])]
  | .bind c rest => (c, []) :: rest.needs.map fun (d, ns) => (d, c :: ns)
  | .test c rest | .note c rest => (c, []) :: rest.needs

/-- The clauses of each kind in a shape. -/
def Shape.binds : Shape → List ClauseId
  | .done _ => []
  | .bind c rest => c :: rest.binds
  | .test _ rest | .note _ rest => rest.binds

def Shape.notes : Shape → List ClauseId
  | .done _ => []
  | .note c rest => c :: rest.notes
  | .bind _ rest | .test _ rest => rest.notes

def Shape.last : Shape → ClauseId
  | .done c => c
  | .bind _ rest | .test _ rest | .note _ rest => rest.last

/-- The pairs `(c, b)` where `c` is a validity clause that needs `b`, and `b` is
a verifiability clause. When `b` fails, `c` is not checked, so the verdict is
*unverifiable* although `c` might have made it *invalid*. Each such pair must be
justified; see `crossVerdictNotes`. -/
def Shape.crossVerdict (sh : Shape) : List (ClauseId × ClauseId) :=
  sh.needs.flatMap fun (c, ns) =>
    if c.info.kind = .requires .invalid then
      (ns.filter fun b => b.info.kind = .requires .unverifiable).map fun b => (c, b)
    else []

/-! ## Agreement, proved once for every rule -/

@[simp] theorem Result.failed_addFailure {σ : Type} {c : ClauseId} {r : Result σ} :
    (r.addFailure c).failed = c :: r.failed := by
  cases r <;> rfl

theorem Result.addFailure_ne_ok {σ : Type} {c : ClauseId} {r : Result σ} {x : σ} :
    r.addFailure c ≠ .ok x := by
  cases r <;> simp [Result.addFailure]

/-- **Agreement on acceptance.** A rule accepts with result `x` exactly when the
checker returns `x`. -/
theorem Rule.run_ok_iff {σ : Type} {sh : Shape} (r : Rule σ sh) (x : σ) :
    r.Accepts x ↔ r.run = .ok x := by
  induction r with
  | done c result =>
    simp only [Rule.Accepts, Rule.run, Result.ok.injEq]
    exact eq_comm
  | bind c found next ih =>
    cases found with
    | none => simp [Rule.Accepts, Rule.run]
    | some a => simp [Rule.Accepts, Rule.run, ih]
  | test c p next ih =>
    by_cases hp : p
    · simp [Rule.Accepts, Rule.run, hp, ih]
    · simp [Rule.Accepts, Rule.run, hp, Result.addFailure_ne_ok]
  | note c next ih => simp [Rule.Accepts, Rule.run, ih]

/-- **Agreement on failed clauses.** Clause `c` of a rule fails exactly when the
checker reports `c`. -/
theorem Rule.run_fail_iff {σ : Type} {sh : Shape} (r : Rule σ sh) (c' : ClauseId) :
    r.Fails c' ↔ c' ∈ r.run.failed := by
  induction r with
  | done c result => simp [Rule.Fails, Rule.run, Result.failed]
  | bind c found next ih =>
    cases found with
    | none => simp [Rule.Fails, Rule.run, Result.failed]
    | some a => simp [Rule.Fails, Rule.run, ih]
  | test c p next ih =>
    by_cases hp : p
    · simp [Rule.Fails, Rule.run, hp, ih]
    · simp [Rule.Fails, Rule.run, hp, ih]
  | note c next ih => simp [Rule.Fails, Rule.run, ih]

/-- A failure the checker reports names at least one clause. -/
theorem Rule.run_fail_ne_nil {σ : Type} {sh : Shape} (r : Rule σ sh) {cs : List ClauseId}
    (h : r.run = .fail cs) : cs ≠ [] := by
  induction r generalizing cs with
  | done c result => simp [Rule.run] at h
  | bind c found next ih =>
    cases found with
    | none =>
      simp [Rule.run] at h
      subst h
      simp
    | some a => exact ih a (by simpa [Rule.run] using h)
  | test c p next ih =>
    by_cases hp : p
    · exact ih (by simpa [Rule.run, hp] using h)
    · simp only [Rule.run, hp, ite_false] at h
      cases hn : next.run with
      | ok x =>
        simp [hn, Result.addFailure] at h
        subst h
        simp
      | fail ds =>
        simp [hn, Result.addFailure] at h
        subst h
        simp
  | note c next ih => exact ih (by simpa [Rule.run] using h)

/-- **Every rule is total:** it accepts, or some clause fails. -/
theorem Rule.total {σ : Type} {sh : Shape} (r : Rule σ sh) :
    (∃ x, r.Accepts x) ∨ (∃ c, r.Fails c) := by
  cases hr : r.run with
  | ok x => exact .inl ⟨x, (r.run_ok_iff x).2 hr⟩
  | fail cs =>
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil cs (r.run_fail_ne_nil hr)
    exact .inr ⟨c, (r.run_fail_iff c).2 (by simp [hr, Result.failed, hc])⟩

/-- **Acceptance is deterministic.** -/
theorem Rule.accepts_unique {σ : Type} {sh : Shape} (r : Rule σ sh) {x y : σ}
    (hx : r.Accepts x) (hy : r.Accepts y) : x = y := by
  have h1 := (r.run_ok_iff x).1 hx
  have h2 := (r.run_ok_iff y).1 hy
  rw [h1] at h2
  exact Result.ok.inj h2

/-- **Acceptance and failure exclude each other.** -/
theorem Rule.accepts_not_fails {σ : Type} {sh : Shape} (r : Rule σ sh) {x : σ} {c : ClauseId}
    (hx : r.Accepts x) : ¬ r.Fails c := by
  intro hc
  have h1 := (r.run_ok_iff x).1 hx
  have h2 := (r.run_fail_iff c).1 hc
  simp [h1, Result.failed] at h2

/-- `r.Rejects v`: the rule rejects, with verdict `v`. "Only valid programs
shall be verifiable" (§III.1.8.1, last paragraph): the verdict is `invalid` if
any failed clause is a validity condition, and `unverifiable` if some clause
fails and no failed clause is a validity condition. -/
inductive Rule.Rejects {σ : Type} {sh : Shape} (r : Rule σ sh) : Verdict → Prop
  | invalid {c : ClauseId} : r.Fails c → c.onFail = .invalid → r.Rejects .invalid
  | unverifiable {c : ClauseId} :
      r.Fails c → (∀ c', r.Fails c' → c'.onFail ≠ .invalid) → r.Rejects .unverifiable

/-- **Agreement on the verdict.** -/
theorem Rule.run_verdict_iff {σ : Type} {sh : Shape} (r : Rule σ sh) (v : Verdict) :
    r.Rejects v ↔ r.run.verdict? = some v := by
  have hmem : ∀ c, r.Fails c ↔ c ∈ r.run.failed := r.run_fail_iff
  cases hres : r.run with
  | ok x =>
    simp only [hres, Result.failed, List.not_mem_nil, iff_false] at hmem
    simp only [Result.verdict?]
    constructor
    · intro h
      cases h with
      | invalid h1 _ => exact absurd h1 (hmem _)
      | unverifiable h1 _ => exact absurd h1 (hmem _)
    · intro h
      cases h
  | fail cs =>
    have hne := r.run_fail_ne_nil hres
    simp only [hres, Result.failed] at hmem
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

end Codicil.Proposal
