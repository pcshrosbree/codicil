import Codicil.Source

/-!
# Rules as clause trees

An instruction's rule is written once, as a *clause tree*: its clauses in order,
each with the condition it states. From a tree come, by definitions given once
in this file and not per instruction:

* `Rule.Accepts`: when the rule accepts, and with what result;
* `Rule.Fails`: which clauses fail. A clause fails when the clauses it needs
  hold and its own condition does not;
* `Rule.Rejects`: when the rule rejects, and with which verdict;
* `Rule.run`: the executable checker.

The theorems at the end prove, once for every tree, that `run` agrees exactly
with `Accepts`, `Fails` and `Rejects`. They show that the checker computes the
tree's meaning. They are not a second statement of any rule.

**What a clause needs is part of the tree's type.** A `bind` clause finds a
value that later clauses use: the top of the stack, the type of a local. The
clauses below a `bind` need it; if it fails they cannot be stated, and are not
reported. A `test` clause binds nothing, and the clauses after it are checked
whether or not it holds. The `Shape` of a tree records this, and Lean checks
every tree against its declared shape.

Everything here is generic in `C`, the type of clause identifiers. Each family
of rules has its own.
-/

namespace Codicil

variable {C : Type}

/-- The result of checking: a value, or every clause that failed. -/
inductive Result (C : Type) (σ : Type) where
  | ok (value : σ)
  | fail (clauses : List C)
  deriving DecidableEq, Repr

/-- The clauses a result reports as failed; none for a success. -/
def Result.failed {σ : Type} : Result C σ → List C
  | .ok _ => []
  | .fail cs => cs

/-- Add one more failed clause to a result. -/
def Result.addFailure {σ : Type} (c : C) : Result C σ → Result C σ
  | .ok _ => .fail [c]
  | .fail cs => .fail (c :: cs)

/-- The verdict of a result, when it is a failure. -/
def Result.verdict? {F σ : Type} [Clauses C F] : Result C σ → Option Verdict
  | .ok _ => none
  | .fail cs => some (verdictOf cs)

/-- The clauses of a rule, in order, and what each does. -/
inductive Shape (C : Type) where
  /-- The last clause: it defines the result. -/
  | done (c : C)
  /-- A condition that finds a value the later clauses use. They need it. -/
  | bind (c : C) (rest : Shape C)
  /-- A condition that finds nothing. The later clauses do not need it. -/
  | test (c : C) (rest : Shape C)
  /-- A clause that always holds: a definition, or a recorded choice to accept. -/
  | note (c : C) (rest : Shape C)
  deriving DecidableEq, Repr

/-- A rule with results in `σ`, of a given shape. -/
inductive Rule (C : Type) (σ : Type) : Shape C → Type 1 where
  /-- Clause `c` defines the result. -/
  | done (c : C) (result : σ) : Rule C σ (.done c)
  /-- Clause `c` holds when `found` is `some a`; the rest of the rule may use `a`. -/
  | bind (c : C) {α : Type} (found : Option α) {rest : Shape C}
      (next : α → Rule C σ rest) : Rule C σ (.bind c rest)
  /-- Clause `c` holds when `p` does. -/
  | test (c : C) (p : Prop) [Decidable p] {rest : Shape C}
      (next : Rule C σ rest) : Rule C σ (.test c rest)
  /-- Clause `c` always holds. -/
  | note (c : C) {rest : Shape C} (next : Rule C σ rest) : Rule C σ (.note c rest)

/-- `r.Accepts x`: every clause of `r` holds, and the result is `x`. -/
def Rule.Accepts {σ : Type} : {sh : Shape C} → Rule C σ sh → σ → Prop
  | _, .done _ result, x => x = result
  | _, .bind _ found next, x => ∃ a, found = some a ∧ (next a).Accepts x
  | _, @Rule.test _ _ _ p _ _ next, x => p ∧ next.Accepts x
  | _, .note _ next, x => next.Accepts x

/-- `r.Fails c`: clause `c` of `r` fails. Its condition does not hold, although
every `bind` clause above it does. -/
def Rule.Fails {σ : Type} : {sh : Shape C} → Rule C σ sh → C → Prop
  | _, .done _ _, _ => False
  | _, .bind c found next, c' =>
    (found = none ∧ c' = c) ∨ ∃ a, found = some a ∧ (next a).Fails c'
  | _, @Rule.test _ _ c p _ _ next, c' => (¬ p ∧ c' = c) ∨ next.Fails c'
  | _, .note _ next, c' => next.Fails c'

/-- Check a rule: the result, or every clause that fails. -/
def Rule.run {σ : Type} : {sh : Shape C} → Rule C σ sh → Result C σ
  | _, .done _ result => .ok result
  | _, .bind c found next =>
    match found with
    | none => .fail [c]
    | some a => (next a).run
  | _, @Rule.test _ _ c p inst _ next =>
    @ite _ p inst next.run (next.run.addFailure c)
  | _, .note _ next => next.run

/-! ## What a shape says -/

/-- Every clause of the shape, in order. -/
def Shape.clauses : Shape C → List C
  | .done c => [c]
  | .bind c rest | .test c rest | .note c rest => c :: rest.clauses

/-- For each clause of the shape, the clauses it needs: the `bind` clauses
above it. -/
def Shape.needs : Shape C → List (C × List C)
  | .done c => [(c, [])]
  | .bind c rest => (c, []) :: rest.needs.map fun (d, ns) => (d, c :: ns)
  | .test c rest | .note c rest => (c, []) :: rest.needs

/-- How each clause stands in the shape: as a `bind`, `test`, `note` or `done`
line. -/
def Shape.lines : Shape C → List (C × String)
  | .done c => [(c, "done")]
  | .bind c rest => (c, "bind") :: rest.lines
  | .test c rest => (c, "test") :: rest.lines
  | .note c rest => (c, "note") :: rest.lines

/-- The shape with each clause renamed. The rule for an instruction is built in
this way from the rules of the families: each family's clauses are renamed as
clauses of an instruction. -/
def Shape.map {D : Type} (f : C → D) : Shape C → Shape D
  | .done c => .done (f c)
  | .bind c rest => .bind (f c) (rest.map f)
  | .test c rest => .test (f c) (rest.map f)
  | .note c rest => .note (f c) (rest.map f)

section
variable {F : Type} [Clauses C F]

/-- A `bind` or `test` line carries a condition; a `note` line and the last line
carry a clause that cannot fail; and the last line defines the result. -/
def Shape.wellKinded : Shape C → Bool
  | .done c => (Clauses.info c).kind == .defines
  | .bind c rest | .test c rest =>
    (match (Clauses.info c).kind with
      | .requires _ => true
      | _ => false) && rest.wellKinded
  | .note c rest =>
    (match (Clauses.info c).kind with
      | .requires _ => false
      | _ => true) && rest.wellKinded

/-- The pairs `(c, b)` where `c` is a validity clause that needs `b`, and `b` is
a verifiability clause. When `b` fails, `c` is not checked, so the verdict can be
*unverifiable* where `c` would have made it *invalid*. Each such pair must be
listed by its family with the reason it has to be so. -/
def Shape.crossVerdict (sh : Shape C) : List (C × C) :=
  sh.needs.flatMap fun (c, ns) =>
    if (Clauses.info c).kind = .requires .invalid then
      (ns.filter fun b => (Clauses.info b).kind = .requires .unverifiable).map fun b => (c, b)
    else []

end

/-! ## Agreement, proved once for every rule -/

@[simp] theorem Result.failed_addFailure {σ : Type} {c : C} {r : Result C σ} :
    (r.addFailure c).failed = c :: r.failed := by
  cases r <;> rfl

theorem Result.addFailure_ne_ok {σ : Type} {c : C} {r : Result C σ} {x : σ} :
    r.addFailure c ≠ .ok x := by
  cases r <;> simp [Result.addFailure]

/-- **Agreement on acceptance.** A rule accepts with result `x` exactly when the
checker returns `x`. -/
theorem Rule.run_ok_iff {σ : Type} {sh : Shape C} (r : Rule C σ sh) (x : σ) :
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
theorem Rule.run_fail_iff {σ : Type} {sh : Shape C} (r : Rule C σ sh) (c' : C) :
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
theorem Rule.run_fail_ne_nil {σ : Type} {sh : Shape C} (r : Rule C σ sh) {cs : List C}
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
theorem Rule.total {σ : Type} {sh : Shape C} (r : Rule C σ sh) :
    (∃ x, r.Accepts x) ∨ (∃ c, r.Fails c) := by
  cases hr : r.run with
  | ok x => exact .inl ⟨x, (r.run_ok_iff x).2 hr⟩
  | fail cs =>
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil cs (r.run_fail_ne_nil hr)
    exact .inr ⟨c, (r.run_fail_iff c).2 (by simp [hr, Result.failed, hc])⟩

/-- **Acceptance is deterministic.** -/
theorem Rule.accepts_unique {σ : Type} {sh : Shape C} (r : Rule C σ sh) {x y : σ}
    (hx : r.Accepts x) (hy : r.Accepts y) : x = y := by
  have h1 := (r.run_ok_iff x).1 hx
  have h2 := (r.run_ok_iff y).1 hy
  rw [h1] at h2
  exact Result.ok.inj h2

/-- **Acceptance and failure exclude each other.** -/
theorem Rule.accepts_not_fails {σ : Type} {sh : Shape C} (r : Rule C σ sh) {x : σ} {c : C}
    (hx : r.Accepts x) : ¬ r.Fails c := by
  intro hc
  have h1 := (r.run_ok_iff x).1 hx
  have h2 := (r.run_fail_iff c).1 hc
  simp [h1, Result.failed] at h2

/-! ## Renaming the clauses of a rule

Each family has its own type of clause. The rule for an instruction is one of
the families' rules with its clauses renamed as clauses of an instruction.
Renaming changes neither what a rule accepts nor which clauses fail.

A group of clauses shared by several families does not use renaming. Its lines
are functions that take the family's name for each shared clause, so that each
family's rule states the shared lines itself. -/

/-- A result with each failed clause renamed. -/
def Result.mapClauses {D σ : Type} (f : C → D) : Result C σ → Result D σ
  | .ok x => .ok x
  | .fail cs => .fail (cs.map f)

/-- A rule with each clause renamed. -/
def Rule.map {D σ : Type} (f : C → D) : {sh : Shape C} → Rule C σ sh → Rule D σ (sh.map f)
  | _, .done c result => .done (f c) result
  | _, .bind c found next => .bind (f c) found fun a => (next a).map f
  | _, @Rule.test _ _ c p inst _ next => @Rule.test _ _ (f c) p inst _ (next.map f)
  | _, .note c next => .note (f c) (next.map f)

theorem Result.mapClauses_addFailure {D σ : Type} (f : C → D) (c : C) (r : Result C σ) :
    (r.addFailure c).mapClauses f = (r.mapClauses f).addFailure (f c) := by
  cases r <;> rfl

/-- **Renaming and the checker.** Checking a renamed rule gives the renamed result. -/
theorem Rule.map_run {D σ : Type} (f : C → D) {sh : Shape C} (r : Rule C σ sh) :
    (r.map f).run = r.run.mapClauses f := by
  induction r with
  | done c result => rfl
  | bind c found next ih =>
    cases found with
    | none => rfl
    | some a => simpa [Rule.map, Rule.run] using ih a
  | test c p next ih =>
    by_cases hp : p
    · simp [Rule.map, Rule.run, hp, ih]
    · simp [Rule.map, Rule.run, hp, ih, Result.mapClauses_addFailure]
  | note c next ih => simpa [Rule.map, Rule.run] using ih

/-- **Renaming keeps acceptance.** -/
theorem Rule.map_accepts {D σ : Type} (f : C → D) {sh : Shape C} (r : Rule C σ sh) (x : σ) :
    (r.map f).Accepts x ↔ r.Accepts x := by
  rw [Rule.run_ok_iff, Rule.run_ok_iff, Rule.map_run]
  cases r.run <;> simp [Result.mapClauses]

/-- **Renaming keeps failure.** A clause of the renamed rule fails exactly when it
is the new name of a clause that fails. -/
theorem Rule.map_fails {D σ : Type} (f : C → D) {sh : Shape C} (r : Rule C σ sh) (d : D) :
    (r.map f).Fails d ↔ ∃ c, r.Fails c ∧ f c = d := by
  rw [Rule.run_fail_iff, Rule.map_run]
  constructor
  · intro h
    cases hr : r.run with
    | ok x => simp [hr, Result.mapClauses, Result.failed] at h
    | fail cs =>
      simp only [hr, Result.mapClauses, Result.failed, List.mem_map] at h
      obtain ⟨c, hc, rfl⟩ := h
      exact ⟨c, (r.run_fail_iff c).2 (by simp [hr, Result.failed, hc]), rfl⟩
  · rintro ⟨c, hc, rfl⟩
    have := (r.run_fail_iff c).1 hc
    cases hr : r.run with
    | ok x => simp [hr, Result.failed] at this
    | fail cs =>
      simp only [hr, Result.failed] at this
      simp only [Result.mapClauses, Result.failed, List.mem_map]
      exact ⟨c, this, rfl⟩

section
variable {F : Type} [Clauses C F]

/-- `r.Rejects v`: the rule rejects, with verdict `v`. "Only valid programs
shall be verifiable" (§III.1.8.1, last paragraph): the verdict is `invalid` if
any failed clause is a validity condition, and `unverifiable` if some clause
fails and no failed clause is a validity condition. -/
inductive Rule.Rejects {σ : Type} {sh : Shape C} (r : Rule C σ sh) : Verdict → Prop
  | invalid {c : C} : r.Fails c → Clauses.onFail c = .invalid → r.Rejects .invalid
  | unverifiable {c : C} :
      r.Fails c → (∀ c', r.Fails c' → Clauses.onFail c' ≠ .invalid) → r.Rejects .unverifiable

/-- **Agreement on the verdict.** -/
theorem Rule.run_verdict_iff {σ : Type} {sh : Shape C} (r : Rule C σ sh) (v : Verdict) :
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
        have hany : cs.any (fun c => decide (Clauses.onFail c = .invalid)) = true := by
          simp only [List.any_eq_true, decide_eq_true_eq]
          exact ⟨_, (hmem _).1 h1, h2⟩
        simp [hany]
      | unverifiable h1 h2 =>
        have hany : cs.any (fun c => decide (Clauses.onFail c = .invalid)) = false := by
          simp only [List.any_eq_false, decide_eq_true_eq]
          intro c hc
          exact h2 c ((hmem c).2 hc)
        simp [hany]
    · intro h
      by_cases hany : cs.any (fun c => decide (Clauses.onFail c = .invalid)) = true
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

/-! ## What an outcome rests on

Computed from the outcome, not from the rule's shape. A rejection rests on the
findings its failed clauses cite. An acceptance rests only on those findings,
among the ones its clauses cite, that have a reading which would reject. -/

variable [Findings F] [DecidableEq F]

/-- The findings an outcome rests on. `sh` is the shape of the rule that gave
the outcome. -/
def Result.restsOn {σ : Type} (sh : Shape C) : Result C σ → List F
  | .fail cs => (cs.flatMap Clauses.findingsOf).eraseDups
  | .ok _ =>
    ((sh.clauses.flatMap Clauses.findingsOf).filter fun f =>
      (Findings.info f).couldReject).eraseDups

/-- The weakest basis an outcome rests on. -/
def Result.basis {σ : Type} (sh : Shape C) (r : Result C σ) : Basis :=
  Basis.weakest ((r.restsOn sh).map fun f => (Findings.info f).basis)

end

end Codicil
