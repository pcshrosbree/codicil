import Codicil.Types.Decide.Universe.Decide

/-!
# The instances against the rules

Drafted by author 1.

Two facts about `instances` (`Universe/Decide.lean`), on which soundness and
completeness rest:

* `instances_sound`: each instance is an application of a rule of `Holds`. If every
  goal of an instance holds, so does the goal it concludes.
* `holds_derives`: every derivation of `Holds` can be rewritten as a derivation by the
  instances, with the same intermediate types; so a judgment that holds has a
  derivation by the instances for some finite universe, namely one that contains the
  intermediate types of a derivation of it.

The second needs the rewriting of chains of transitivity into the form the instances
use: a single step first, then the rest of the chain (`transSig`, `transAssign`,
`transVer`).
-/

namespace Codicil.Types.Decide.Universe

open Codicil Codicil.Types

theorem mem_if {β : Type} {c : Prop} [Decidable c] {x : β} {l : List β} :
    x ∈ (if c then l else []) ↔ c ∧ x ∈ l := by
  split <;> simp_all

/-! ## Membership in the instances of one rule -/

theorem mem_vectorsInst {t u : Ty} {inst : List Goal} :
    inst ∈ vectorsInst t u ↔
      ∃ v w, t = .array .vector v ∧ u = .array .vector w ∧ inst = [.fact (.elem v w)] := by
  constructor
  · intro h; unfold vectorsInst at h; split at h
    · simp at h; exact ⟨_, _, rfl, rfl, h⟩
    · simp at h
  · rintro ⟨v, w, rfl, rfl, rfl⟩; simp [vectorsInst]

theorem mem_arraysInst {rd : Reading} {t u : Ty} {inst : List Goal} :
    inst ∈ arraysInst rd t u ↔
      ∃ s z v w, t = .array s v ∧ u = .array z w ∧ rule6Shapes rd s z = true ∧
        inst = [.fact (.elem v w)] := by
  constructor
  · intro h; unfold arraysInst at h; split at h
    · rw [mem_if] at h; simp at h; exact ⟨_, _, _, _, rfl, rfl, h.1, h.2⟩
    · simp at h
  · rintro ⟨s, z, v, w, rfl, rfl, hs, rfl⟩; simp [arraysInst, hs]

theorem mem_listInst {p : Program} {t u : Ty} {inst : List Goal} :
    inst ∈ listInst p t u ↔
      ∃ v w, t = .array .vector v ∧ u = .named .iface p.listName (.cons w .nil) ∧
        inst = [.fact (.elem v w)] := by
  constructor
  · intro h; unfold listInst at h; split at h
    · rw [mem_if] at h; simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨_, _, rfl, rfl, rfl⟩
    · simp at h
  · rintro ⟨v, w, rfl, rfl, rfl⟩; simp [listInst]

theorem mem_variantInst {p : Program} {t u : Ty} {inst : List Goal} :
    inst ∈ variantInst p t u ↔
      ∃ k n a b, t = .named k n a ∧ u = .named k n b ∧ (k = .iface ∨ k = .delegate) ∧
        inst = [.fact (.args (p.variance n) a b)] := by
  constructor
  · intro h; unfold variantInst at h; split at h
    · rw [mem_if] at h; simp at h
      obtain ⟨⟨rfl, rfl, hk⟩, rfl⟩ := h
      exact ⟨_, _, _, _, rfl, rfl, hk, rfl⟩
    · simp at h
  · rintro ⟨k, n, a, b, rfl, rfl, hk, rfl⟩; simp [variantInst, hk]

theorem mem_argsInst {ds : List Variance} {a b : Args} {inst : List Goal} :
    inst ∈ argsInst ds a b ↔
      (ds = [] ∧ a = .nil ∧ b = .nil ∧ inst = []) ∨
      (∃ ds' t a' b', ds = .invariant :: ds' ∧ a = .cons t a' ∧ b = .cons t b' ∧
        inst = [.fact (.args ds' a' b')]) ∨
      (∃ ds' t u a' b', ds = .covariant :: ds' ∧ a = .cons t a' ∧ b = .cons u b' ∧
        inst = [.fact (.sig t u), .fact (.args ds' a' b')]) ∨
      (∃ ds' t u a' b', ds = .contravariant :: ds' ∧ a = .cons t a' ∧ b = .cons u b' ∧
        inst = [.fact (.sig u t), .fact (.args ds' a' b')]) := by
  constructor
  · intro h; unfold argsInst at h; split at h
    · simp at h; exact .inl ⟨rfl, rfl, rfl, h⟩
    · rw [mem_if] at h; simp at h; obtain ⟨rfl, rfl⟩ := h
      exact .inr (.inl ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩)
    · simp at h; exact .inr (.inr (.inl ⟨_, _, _, _, _, rfl, rfl, rfl, h⟩))
    · simp at h; exact .inr (.inr (.inr ⟨_, _, _, _, _, rfl, rfl, rfl, h⟩))
    · simp at h
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨ds', t, a', b', rfl, rfl, rfl, rfl⟩ |
      ⟨ds', t, u, a', b', rfl, rfl, rfl, rfl⟩ | ⟨ds', t, u, a', b', rfl, rfl, rfl, rfl⟩) <;>
      simp [argsInst]

theorem receiverOk_iff {i : Receiver} : receiverOk i = true ↔ (i = .staticMethod ∨ i = .included) := by
  cases i <;> simp [receiverOk]

theorem mem_methodInst {t u : Ty} {inst : List Goal} :
    inst ∈ methodInst t u ↔
      ∃ c i j a b r s, t = .method c i a r ∧ u = .method c j b s ∧
        (i = .staticMethod ∨ i = .included) ∧ (j = .staticMethod ∨ j = .included) ∧
        inst = [.fact (.params a b), .fact (.assign s r)] := by
  constructor
  · intro h; unfold methodInst at h; split at h
    · rw [mem_if] at h; simp only [List.mem_singleton] at h
      obtain ⟨⟨rfl, hi, hj⟩, rfl⟩ := h
      exact ⟨_, _, _, _, _, _, _, rfl, rfl, receiverOk_iff.1 hi, receiverOk_iff.1 hj, rfl⟩
    · simp at h
  · rintro ⟨c, i, j, a, b, r, s, rfl, rfl, hi, hj, rfl⟩
    simp [methodInst, receiverOk_iff.2 hi, receiverOk_iff.2 hj]

theorem mem_paramsInst {a b : Args} {inst : List Goal} :
    inst ∈ paramsInst a b ↔
      (a = .nil ∧ b = .nil ∧ inst = []) ∨
      (∃ t u a' b', a = .cons t a' ∧ b = .cons u b' ∧
        inst = [.fact (.assign t u), .fact (.params a' b')]) := by
  constructor
  · intro h; unfold paramsInst at h; split at h
    · simp at h; exact .inl ⟨rfl, rfl, h⟩
    · simp at h; exact .inr ⟨_, _, _, _, rfl, rfl, h⟩
    · simp at h
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨t, u, a', b', rfl, rfl, rfl⟩) <;> simp [paramsInst]

theorem mem_pointersInst {t u : Ty} {inst : List Goal} :
    inst ∈ pointersInst t u ↔
      ∃ v w, t = .byref v ∧ u = .byref w ∧ inst = [.fact (.pointer (.byref v) (.byref w))] := by
  constructor
  · intro h; unfold pointersInst at h; split at h
    · simp at h; exact ⟨_, _, rfl, rfl, h⟩
    · simp at h
  · rintro ⟨v, w, rfl, rfl, rfl⟩; simp [pointersInst]

theorem mem_pointerInst {rd : Reading} {t u : Ty} {inst : List Goal} :
    inst ∈ pointerInst rd t u ↔
      ∃ v w, t = .byref v ∧ u = .byref w ∧
        verificationIn rd (.byref v) = verificationIn rd (.byref w) ∧ inst = [] := by
  constructor
  · intro h; unfold pointerInst at h; split at h
    · rw [mem_if] at h; simp at h; exact ⟨_, _, rfl, rfl, h⟩
    · simp at h
  · rintro ⟨v, w, rfl, rfl, e, rfl⟩; simp [pointerInst, e]

theorem mem_mutabilityInst {t u : Ty} {inst : List Goal} :
    inst ∈ mutabilityInst t u ↔
      (∃ v w, t = .controlled v ∧ u = .controlled w ∧
        inst = [.fact (.pointer (.byref v) (.byref w))]) ∨
      (∃ v w, t = .byref v ∧ u = .controlled w ∧
        inst = [.fact (.pointer (.byref v) (.byref w))]) := by
  constructor
  · intro h; unfold mutabilityInst at h; split at h
    · simp at h; exact .inl ⟨_, _, rfl, rfl, h⟩
    · simp at h; exact .inr ⟨_, _, rfl, rfl, h⟩
    · simp at h
  · rintro (⟨v, w, rfl, rfl, rfl⟩ | ⟨v, w, rfl, rfl, rfl⟩) <;> simp [mutabilityInst]

theorem mem_constraintInst {p : Program} {v u : Ty} {inst : List Goal} :
    inst ∈ constraintInst p v u ↔ ∃ n, v = .param n ∧ u ∈ p.constraints n ∧ inst = [] := by
  constructor
  · intro h; unfold constraintInst at h; split at h
    · rw [mem_if] at h; simp at h; exact ⟨_, rfl, h⟩
    · simp at h
  · rintro ⟨n, rfl, hu, rfl⟩; simp [constraintInst, hu]

theorem mem_boxInst {p : Program} {t u : Ty} {inst : List Goal} :
    inst ∈ boxInst p t u ↔
      ∃ v, t = .boxed v ∧ inst = [] ∧
        (directBase p (.boxed v) = some u ∨ (boxableValue v = true ∧ u ∈ interfaces p v) ∨
          ∃ n, v = .param n ∧ u ∈ p.constraints n) := by
  constructor
  · intro h; unfold boxInst at h; split at h
    · simp only [List.mem_append, mem_if, List.mem_singleton, mem_constraintInst] at h
      rcases h with (⟨h, rfl⟩ | ⟨h, rfl⟩) | ⟨n, rfl, hu, rfl⟩
      · exact ⟨_, rfl, rfl, .inl h⟩
      · exact ⟨_, rfl, rfl, .inr (.inl h)⟩
      · exact ⟨_, rfl, rfl, .inr (.inr ⟨n, rfl, hu⟩)⟩
    · simp at h
  · rintro ⟨v, rfl, rfl, h⟩
    simp only [boxInst, List.mem_append, mem_if, List.mem_singleton, mem_constraintInst]
    rcases h with h | h | ⟨n, rfl, hu⟩
    · exact .inl (.inl ⟨h, trivial⟩)
    · exact .inl (.inr ⟨h, trivial⟩)
    · exact .inr ⟨n, rfl, hu, trivial⟩

theorem mem_nullInst {t u : Ty} {inst : List Goal} :
    inst ∈ nullInst t u ↔ t = .null ∧ reference u = true ∧ inst = [] := by
  constructor
  · intro h; unfold nullInst at h; split at h
    · rw [mem_if] at h; simp at h; exact ⟨rfl, h⟩
    · simp at h
  · rintro ⟨rfl, hu, rfl⟩; simp [nullInst, hu]

/-! ## Soundness of the instances -/

section
variable {p : Program} {rd : Reading}

/-- What a goal means: its judgment holds. -/
abbrev Means (p : Program) (rd : Reading) (g : Goal) : Prop := Holds p rd g.judgment

theorem stepInst_sound {f : Fact} {inst : List Goal} (hi : inst ∈ stepInst p rd f)
    (H : ∀ g ∈ inst, Means p rd g) : Holds p rd f := by
  have H1 : ∀ {g}, inst = [g] → Holds p rd g.judgment := fun e => H _ (by simp [e])
  have H2 : ∀ {g h}, inst = [g, h] → Holds p rd g.judgment ∧ Holds p rd h.judgment :=
    fun e => ⟨H _ (by simp [e]), H _ (by simp [e])⟩
  cases f with
  | sig t u =>
    simp only [stepInst, List.mem_append, mem_if, List.mem_singleton, mem_vectorsInst,
      mem_arraysInst, mem_listInst, mem_variantInst] at hi
    rcases hi with ((((((⟨rfl, -⟩ | ⟨⟨hr, hb⟩, -⟩) | ⟨⟨hr, hm⟩, -⟩) | ⟨v, w, rfl, rfl, e⟩) |
      ⟨s, z, v, w, rfl, rfl, hs, e⟩) | ⟨v, w, rfl, rfl, e⟩) | ⟨k, n, a, b, rfl, rfl, hk, e⟩) | e
    · exact .same
    · exact .parent hr hb
    · exact .implements hr hm
    · exact .vectors (H1 e)
    · exact .arrays ((rule6Shapes_iff rd s z).2 hs) (H1 e)
    · exact .list (H1 e)
    · exact .variant hk (H1 e)
    · exact .methods (H1 e)
  | args ds a b =>
    simp only [stepInst] at hi
    rw [mem_argsInst] at hi
    rcases hi with ⟨rfl, rfl, rfl, -⟩ | ⟨ds', t, a', b', rfl, rfl, rfl, e⟩ |
      ⟨ds', t, u, a', b', rfl, rfl, rfl, e⟩ | ⟨ds', t, u, a', b', rfl, rfl, rfl, e⟩
    · exact .empty
    · exact .invariant (H1 e)
    · exact .covariant (H2 e).1 (H2 e).2
    · exact .contravariant (H2 e).1 (H2 e).2
  | elem t u =>
    simp only [stepInst, List.mem_append, mem_if, List.mem_singleton] at hi
    rcases hi with e | ⟨h, -⟩
    · exact .elements (H1 e)
    · exact .bits h
  | method t u =>
    simp only [stepInst, mem_methodInst] at hi
    obtain ⟨c, i, j, a, b, r, s, rfl, rfl, hi', hj, e⟩ := hi
    exact .signature hi' hj (H2 e).1 (H2 e).2
  | params a b =>
    simp only [stepInst, mem_paramsInst] at hi
    rcases hi with ⟨rfl, rfl, -⟩ | ⟨t, u, a', b', rfl, rfl, e⟩
    · exact .noParams
    · exact .nextParam (H2 e).1 (H2 e).2
  | loc t u =>
    simp only [stepInst, List.mem_append, mem_if, List.mem_singleton, mem_pointersInst] at hi
    rcases hi with ⟨⟨h1, h2⟩, e⟩ | ⟨v, w, rfl, rfl, e⟩
    · exact .ordinary h1 h2 (H1 e)
    · exact .pointers (H1 e)
  | pointer t u =>
    simp only [stepInst, mem_pointerInst] at hi
    obtain ⟨v, w, rfl, rfl, e, -⟩ := hi
    exact .pointerEq e
  | assign t u =>
    simp only [stepInst, List.mem_append, mem_if, List.mem_singleton] at hi
    rcases hi with (((⟨rfl, -⟩ | ⟨h, -⟩) | ⟨⟨h1, h2⟩, -⟩) | ⟨⟨h1, h2⟩, -⟩) | e
    · exact .identity
    · exact .representation h
    · exact .native32 h1 h2
    · exact .toNative h1 h2
    · exact .compatible (H1 e)
  | ver t u =>
    simp only [stepInst, List.mem_append, mem_if, List.mem_singleton, mem_mutabilityInst,
      mem_boxInst, mem_nullInst] at hi
    rcases hi with ((((⟨rfl, -⟩ | e) | ⟨v, w, rfl, rfl, e⟩ | ⟨v, w, rfl, rfl, e⟩) |
      ⟨v, rfl, -, hb | ⟨hb, hm⟩ | ⟨n, rfl, hc⟩⟩) | ⟨rfl, hr, -⟩)
    · exact .equal
    · exact .assignment (H1 e)
    · exact .controlled (H1 e)
    · exact .restrict (H1 e)
    · exact .boxParent hb
    · exact .boxInterface hb hm
    · exact .constraintType hc
    · exact .nullRef hr

theorem instances_sound {U : List Ty} {g : Goal} {inst : List Goal}
    (hi : inst ∈ instances p rd U g) (H : ∀ h ∈ inst, Means p rd h) : Means p rd g := by
  cases g with
  | step f => exact stepInst_sound hi H
  | fact f =>
    simp only [instances, List.mem_cons] at hi
    rcases hi with rfl | hi
    · exact H (.step f) (by simp)
    · cases f with
      | sig t u =>
        simp only [chainInst, List.mem_map] at hi
        obtain ⟨v, -, rfl⟩ := hi
        exact .through (H (.step (.sig t v)) (by simp)) (H (.fact (.sig v u)) (by simp))
      | assign t u =>
        simp only [chainInst, List.mem_map] at hi
        obtain ⟨v, -, rfl⟩ := hi
        exact .chain (H (.step (.assign t v)) (by simp)) (H (.fact (.assign v u)) (by simp))
      | ver t u =>
        simp only [chainInst, List.mem_map] at hi
        obtain ⟨v, -, rfl⟩ := hi
        exact .via (v := v) (H (.step (.ver _ _)) (by simp)) (H (.fact (.ver _ _)) (by simp))
      | _ => simp [chainInst] at hi

/-- A judgment derivable by the instances holds, whatever the universe. -/
theorem HoldsIn.sound {U : List Ty} {f : Fact} (h : HoldsIn p rd U f) : Holds p rd f :=
  Derives.sound (M := Means p rd) (fun _ _ hi H => instances_sound hi H) h

end

/-! ## From derivations of `Holds` to derivations by the instances -/

section
variable {p : Program} {rd : Reading}

/-- Derivable by the instances, with the universe `U`. -/
abbrev D (p : Program) (rd : Reading) (U : List Ty) (g : Goal) : Prop :=
  Derives (instances p rd U) g

theorem instances_mono {U U' : List Ty} (sub : ∀ x ∈ U, x ∈ U') (g : Goal) (inst : List Goal)
    (hi : inst ∈ instances p rd U g) : inst ∈ instances p rd U' g := by
  cases g with
  | step f => exact hi
  | fact f =>
    simp only [instances, List.mem_cons] at hi ⊢
    rcases hi with rfl | hi
    · exact .inl rfl
    · right
      cases f with
      | sig t u =>
        simp only [chainInst, List.mem_map] at hi ⊢
        obtain ⟨v, hv, rfl⟩ := hi; exact ⟨v, sub v hv, rfl⟩
      | assign t u =>
        simp only [chainInst, List.mem_map] at hi ⊢
        obtain ⟨v, hv, rfl⟩ := hi; exact ⟨v, sub v hv, rfl⟩
      | ver t u =>
        simp only [chainInst, List.mem_map] at hi ⊢
        obtain ⟨v, hv, rfl⟩ := hi; exact ⟨v, sub v hv, rfl⟩
      | _ => simp [chainInst] at hi

theorem D.mono {U U' : List Ty} (sub : ∀ x ∈ U, x ∈ U') {g : Goal} (h : D p rd U g) :
    D p rd U' g :=
  Derives.mono (instances_mono sub) h

/-- A judgment by one rule, from the goals the rule needs. -/
theorem D.byStep {U : List Ty} {f : Fact} {inst : List Goal} (hi : inst ∈ stepInst p rd f)
    (hs : ∀ h ∈ inst, D p rd U h) : D p rd U (.fact f) :=
  .mk (inst := [.step f]) (by simp [instances]) (by simpa using Derives.mk (I := instances p rd U) hi hs)

/-- A judgment by one rule that needs one goal. -/
theorem D.byStep1 {U : List Ty} {f : Fact} {g : Goal} (hi : [g] ∈ stepInst p rd f)
    (d : D p rd U g) : D p rd U (.fact f) :=
  D.byStep hi (by simpa using d)

/-- A judgment by one rule that needs two goals. -/
theorem D.byStep2 {U : List Ty} {f : Fact} {g h : Goal} (hi : [g, h] ∈ stepInst p rd f)
    (d1 : D p rd U g) (d2 : D p rd U h) : D p rd U (.fact f) :=
  D.byStep hi (by simpa using ⟨d1, d2⟩)

/-- A judgment by one rule that needs nothing. -/
theorem D.byAxiom {U : List Ty} {f : Fact} (hi : [] ∈ stepInst p rd f) : D p rd U (.fact f) :=
  D.byStep hi (by simp)

theorem transSig {U : List Ty} {t v u : Ty} (h1 : D p rd U (.fact (.sig t v))) (hv : v ∈ U)
    (h2 : D p rd U (.fact (.sig v u))) : D p rd U (.fact (.sig t u)) := by
  generalize e : Goal.fact (.sig t v) = g at h1
  induction h1 generalizing t with
  | @mk g inst hi hs ih =>
    subst e
    simp only [instances, chainInst, List.mem_cons, List.mem_map] at hi
    rcases hi with rfl | ⟨w, hw, rfl⟩
    · exact .mk (inst := [.step (.sig t v), .fact (.sig v u)])
        (by simp [instances, chainInst, hv]) (by simpa using ⟨hs _ (by simp), h2⟩)
    · have := ih (.fact (.sig w v)) (by simp) rfl
      exact .mk (inst := [.step (.sig t w), .fact (.sig w u)])
        (by simp [instances, chainInst, hw]) (by simpa using ⟨hs _ (by simp), this⟩)

theorem transAssign {U : List Ty} {t v u : Ty} (h1 : D p rd U (.fact (.assign t v))) (hv : v ∈ U)
    (h2 : D p rd U (.fact (.assign v u))) : D p rd U (.fact (.assign t u)) := by
  generalize e : Goal.fact (.assign t v) = g at h1
  induction h1 generalizing t with
  | @mk g inst hi hs ih =>
    subst e
    simp only [instances, chainInst, List.mem_cons, List.mem_map] at hi
    rcases hi with rfl | ⟨w, hw, rfl⟩
    · exact .mk (inst := [.step (.assign t v), .fact (.assign v u)])
        (by simp [instances, chainInst, hv]) (by simpa using ⟨hs _ (by simp), h2⟩)
    · have := ih (.fact (.assign w v)) (by simp) rfl
      exact .mk (inst := [.step (.assign t w), .fact (.assign w u)])
        (by simp [instances, chainInst, hw]) (by simpa using ⟨hs _ (by simp), this⟩)

/-- The chain of rule 2 of verifier-assignable-to, at the level of verification types. -/
theorem transVer {U : List Ty} {x y z : Ty} (h1 : D p rd U (.fact (.ver x y)))
    (hx : verificationIn rd x = x) (hy : ∃ v ∈ U, verificationIn rd v = y)
    (h2 : D p rd U (.fact (.ver y (verificationIn rd z)))) :
    D p rd U (.fact (.ver x (verificationIn rd z))) := by
  obtain ⟨v0, hv0, rfl⟩ := hy
  generalize e : Goal.fact (.ver x (verificationIn rd v0)) = g at h1
  induction h1 generalizing x with
  | @mk g inst hi hs ih =>
    subst e
    simp only [instances, chainInst, List.mem_cons, List.mem_map] at hi
    rcases hi with rfl | ⟨w, hw, rfl⟩
    · refine .mk (inst := [.step (.ver x (verificationIn rd v0)),
          .fact (.ver (verificationIn rd v0) (verificationIn rd z))]) ?_ ?_
      · refine List.mem_cons_of_mem _ (List.mem_map.2 ⟨v0, hv0, ?_⟩)
        simp [hx, verification_fixed]
      · simpa using ⟨hs _ (by simp), h2⟩
    · have := ih (.fact (.ver (verificationIn rd w) (verificationIn rd (verificationIn rd v0))))
        (by simp) (verification_fixed rd w) (by rw [verification_fixed])
      refine .mk (inst := [.step (.ver (verificationIn rd x) (verificationIn rd w)),
          .fact (.ver (verificationIn rd w) (verificationIn rd z))]) ?_ ?_
      · refine List.mem_cons_of_mem _ (List.mem_map.2 ⟨w, hw, ?_⟩)
        simp [verification_fixed]
      · simpa using ⟨hs _ (by simp), this⟩

/-- Two universes, joined, with some types added. -/
theorem join {g1 g2 : Goal} (extra : List Ty) (h1 : ∃ U, D p rd U g1) (h2 : ∃ U, D p rd U g2) :
    ∃ U, (∀ x ∈ extra, x ∈ U) ∧ D p rd U g1 ∧ D p rd U g2 := by
  obtain ⟨U1, d1⟩ := h1
  obtain ⟨U2, d2⟩ := h2
  exact ⟨extra ++ U1 ++ U2, fun x hx => by simp [hx],
    d1.mono fun x hx => by simp [hx], d2.mono fun x hx => by simp [hx]⟩

/-- Every derivation of `Holds` gives a derivation by the instances, for a universe
that holds its intermediate types. -/
theorem holds_derives {f : Fact} (h : Holds p rd f) : ∃ U, D p rd U (.fact f) := by
  induction h with
  | same => exact ⟨[], D.byAxiom (by simp [stepInst])⟩
  | @through t v u _ _ ih1 ih2 =>
    obtain ⟨U, hv, d1, d2⟩ := join [v] ih1 ih2
    exact ⟨U, transSig d1 (hv v (by simp)) d2⟩
  | parent hr hb => exact ⟨[], D.byAxiom (by simp [stepInst, hr, hb])⟩
  | implements hr hm => exact ⟨[], D.byAxiom (by simp [stepInst, hr, hm])⟩
  | vectors _ ih =>
    obtain ⟨U, d⟩ := ih
    exact ⟨U, D.byStep1 (by simp [stepInst, vectorsInst]) d⟩
  | @arrays s z v w hs _ ih =>
    obtain ⟨U, d⟩ := ih
    have hs' := (rule6Shapes_iff rd s z).1 hs
    exact ⟨U, D.byStep1 (by simp [stepInst, arraysInst, hs']) d⟩
  | list _ ih =>
    obtain ⟨U, d⟩ := ih
    exact ⟨U, D.byStep1 (by simp [stepInst, listInst]) d⟩
  | variant hk _ ih =>
    obtain ⟨U, d⟩ := ih
    exact ⟨U, D.byStep1 (by simp [stepInst, variantInst, hk]) d⟩
  | empty => exact ⟨[], D.byAxiom (by simp [stepInst, argsInst])⟩
  | invariant _ ih =>
    obtain ⟨U, d⟩ := ih
    exact ⟨U, D.byStep1 (by simp [stepInst, argsInst]) d⟩
  | covariant _ _ ih1 ih2 =>
    obtain ⟨U, -, d1, d2⟩ := join [] ih1 ih2
    exact ⟨U, D.byStep2 (by simp [stepInst, argsInst]) d1 d2⟩
  | contravariant _ _ ih1 ih2 =>
    obtain ⟨U, -, d1, d2⟩ := join [] ih1 ih2
    exact ⟨U, D.byStep2 (by simp [stepInst, argsInst]) d1 d2⟩
  | methods _ ih =>
    obtain ⟨U, d⟩ := ih
    exact ⟨U, D.byStep1 (by simp [stepInst]) d⟩
  | elements _ ih =>
    obtain ⟨U, d⟩ := ih
    exact ⟨U, D.byStep1 (by simp [stepInst]) d⟩
  | bits h => exact ⟨[], D.byAxiom (by simp [stepInst, h])⟩
  | signature hi hj _ _ ih1 ih2 =>
    obtain ⟨U, -, d1, d2⟩ := join [] ih1 ih2
    exact ⟨U, D.byStep2 (by simp [stepInst, methodInst, receiverOk_iff.2 hi, receiverOk_iff.2 hj]) d1 d2⟩
  | noParams => exact ⟨[], D.byAxiom (by simp [stepInst, paramsInst])⟩
  | nextParam _ _ ih1 ih2 =>
    obtain ⟨U, -, d1, d2⟩ := join [] ih1 ih2
    exact ⟨U, D.byStep2 (by simp [stepInst, paramsInst]) d1 d2⟩
  | ordinary h1 h2 _ ih =>
    obtain ⟨U, d⟩ := ih
    exact ⟨U, D.byStep1 (by simp [stepInst, h1, h2]) d⟩
  | pointers _ ih =>
    obtain ⟨U, d⟩ := ih
    exact ⟨U, D.byStep1 (by simp [stepInst, pointersInst]) d⟩
  | pointerEq e => exact ⟨[], D.byAxiom (by simp [stepInst, pointerInst, e])⟩
  | identity => exact ⟨[], D.byAxiom (by simp [stepInst])⟩
  | @chain t v u _ _ ih1 ih2 =>
    obtain ⟨U, hv, d1, d2⟩ := join [v] ih1 ih2
    exact ⟨U, transAssign d1 (hv v (by simp)) d2⟩
  | representation e => exact ⟨[], D.byAxiom (by simp [stepInst, e])⟩
  | native32 e1 e2 => exact ⟨[], D.byAxiom (by simp [stepInst, e1, e2])⟩
  | toNative e1 e2 => exact ⟨[], D.byAxiom (by simp [stepInst, e1, e2])⟩
  | compatible _ ih =>
    obtain ⟨U, d⟩ := ih
    exact ⟨U, D.byStep1 (by simp [stepInst]) d⟩
  | equal => exact ⟨[], D.byAxiom (by simp [stepInst])⟩
  | @via t v u _ _ ih1 ih2 =>
    obtain ⟨U, hv, d1, d2⟩ := join [v] ih1 ih2
    have hvU := hv v (by simp)
    refine ⟨U, ?_⟩
    cases d1 with
    | @mk _ inst hi hs =>
      simp only [instances, chainInst, List.mem_cons, List.mem_map] at hi
      rcases hi with rfl | ⟨w, hw, rfl⟩
      · refine .mk (inst := [.step (.ver (verificationIn rd t) (verificationIn rd v)),
            .fact (.ver (verificationIn rd v) (verificationIn rd u))]) ?_ ?_
        · exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨v, hvU, rfl⟩)
        · simpa using ⟨hs _ (by simp), d2⟩
      · have h3 := hs (.fact (.ver (verificationIn rd w)
          (verificationIn rd (verificationIn rd v)))) (by simp)
        rw [verification_fixed] at h3
        have h4 := transVer h3 (verification_fixed rd w) ⟨v, hvU, rfl⟩ d2
        refine .mk (inst := [.step (.ver (verificationIn rd t) (verificationIn rd w)),
            .fact (.ver (verificationIn rd w) (verificationIn rd u))]) ?_ ?_
        · exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨w, hw, rfl⟩)
        · have h5 := hs (.step (.ver (verificationIn rd (verificationIn rd t))
            (verificationIn rd w))) (by simp)
          rw [verification_fixed] at h5
          simpa using ⟨h5, h4⟩
  | assignment _ ih =>
    obtain ⟨U, d⟩ := ih
    exact ⟨U, D.byStep1 (by simp [stepInst]) d⟩
  | controlled _ ih =>
    obtain ⟨U, d⟩ := ih
    exact ⟨U, D.byStep1 (by simp [stepInst, mutabilityInst]) d⟩
  | restrict _ ih =>
    obtain ⟨U, d⟩ := ih
    exact ⟨U, D.byStep1 (by simp [stepInst, mutabilityInst]) d⟩
  | boxParent hb => exact ⟨[], D.byAxiom (by simp [stepInst, boxInst, hb])⟩
  | boxInterface hb hm => exact ⟨[], D.byAxiom (by simp [stepInst, boxInst, hb, hm])⟩
  | constraintType hc => exact ⟨[], D.byAxiom (by simp [stepInst, boxInst, constraintInst, hc])⟩
  | nullRef hr => exact ⟨[], D.byAxiom (by simp [stepInst, nullInst, hr])⟩

end

end Codicil.Types.Decide.Universe
