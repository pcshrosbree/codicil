/-!
# A search for derivations, in general

Drafted by author 1.

This module knows nothing of types. It is given a set of *goals* and, for each goal,
the finite list of ways to conclude it: each way is a list of goals that must all hold
(an *instance*). A goal holds when some instance has all its goals holding, and only
then; that is `Derives`, the least such relation.

`search` looks for a derivation, depth first, with two limits:

* *fuel*: the depth of the search. When it runs out the answer is `Tri.cut`.
* *a loop check*: a goal that is already being sought further up the same branch is
  not sought again, and that branch fails. A derivation of least height never needs
  such a goal (`derives_avoids`), so the check loses nothing.

What is proved here, for every instance function:

* `search_yes`: if the search answers `yes`, the goal is derivable;
* `search_no_not_derives`: if the search, started with no goal being sought, answers
  `no`, the goal is not derivable (no fuel ran out on any branch that could matter).
  `search_no` is the general form, for a search under goals already being sought: no
  derivation avoids them;
* `derives_search`: if the goal is derivable, the search answers `yes` with enough
  fuel, and with any greater fuel.

So the search decides `Derives` whenever it does not run out of fuel, and it runs out
only for want of fuel, never by giving a wrong answer.
-/

namespace Codicil.Types.Decide.Universe

/-- Three answers: found, refuted, or out of fuel. -/
inductive Tri where
  | yes | no | cut
  deriving DecidableEq, Repr

/-- Either of two answers: `yes` if one is `yes`, `no` if both are `no`. -/
def Tri.or : Tri → Tri → Tri
  | .yes, _ => .yes
  | _, .yes => .yes
  | .no, .no => .no
  | _, _ => .cut

/-- Both of two answers: `no` if one is `no`, `yes` if both are `yes`. -/
def Tri.and : Tri → Tri → Tri
  | .no, _ => .no
  | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .cut

/-- Some element of a list gives `yes`. -/
def anyTri {β : Type} (f : β → Tri) : List β → Tri
  | [] => .no
  | x :: xs =>
    match f x with
    | .yes => .yes
    | r => r.or (anyTri f xs)

/-- Every element of a list gives `yes`. -/
def allTri {β : Type} (f : β → Tri) : List β → Tri
  | [] => .yes
  | x :: xs =>
    match f x with
    | .no => .no
    | r => r.and (allTri f xs)

theorem Tri.or_yes {a b : Tri} : a.or b = .yes ↔ a = .yes ∨ b = .yes := by
  cases a <;> cases b <;> simp [Tri.or]

theorem Tri.or_no {a b : Tri} : a.or b = .no ↔ a = .no ∧ b = .no := by
  cases a <;> cases b <;> simp [Tri.or]

theorem Tri.and_yes {a b : Tri} : a.and b = .yes ↔ a = .yes ∧ b = .yes := by
  cases a <;> cases b <;> simp [Tri.and]

theorem Tri.and_no {a b : Tri} : a.and b = .no ↔ a = .no ∨ b = .no := by
  cases a <;> cases b <;> simp [Tri.and]

theorem anyTri_yes {β : Type} {f : β → Tri} {l : List β} :
    anyTri f l = .yes ↔ ∃ x ∈ l, f x = .yes := by
  induction l with
  | nil => simp [anyTri]
  | cons x xs ih => cases h : f x <;> simp [anyTri, Tri.or_yes, ih, h]

theorem anyTri_no {β : Type} {f : β → Tri} {l : List β} :
    anyTri f l = .no ↔ ∀ x ∈ l, f x = .no := by
  induction l with
  | nil => simp [anyTri]
  | cons x xs ih => cases h : f x <;> simp [anyTri, Tri.or_no, ih, h]

theorem allTri_yes {β : Type} {f : β → Tri} {l : List β} :
    allTri f l = .yes ↔ ∀ x ∈ l, f x = .yes := by
  induction l with
  | nil => simp [allTri]
  | cons x xs ih => cases h : f x <;> simp [allTri, Tri.and_yes, ih, h]

theorem allTri_no {β : Type} {f : β → Tri} {l : List β} :
    allTri f l = .no ↔ ∃ x ∈ l, f x = .no := by
  induction l with
  | nil => simp [allTri]
  | cons x xs ih => cases h : f x <;> simp [allTri, Tri.and_no, ih, h]

section
variable {α : Type} [DecidableEq α] (I : α → List (List α))

/-- The goals that are derivable: the least set that contains a goal as soon as it
contains every goal of one of its instances. -/
inductive Derives : α → Prop where
  | mk {g : α} {inst : List α} : inst ∈ I g → (∀ h ∈ inst, Derives h) → Derives g

/-- The search: depth first, with fuel, and with the goals sought further up the
branch as `path`. -/
def search : Nat → List α → α → Tri
  | 0, _, _ => .cut
  | n + 1, path, g =>
    if g ∈ path then .no
    else anyTri (fun inst => allTri (fun h => search n (g :: path) h) inst) (I g)

/-- Derivable with height at most `n`. -/
inductive DerivesH : Nat → α → Prop where
  | mk {n : Nat} {g : α} {inst : List α} : inst ∈ I g → (∀ h ∈ inst, DerivesH n h) →
      DerivesH (n + 1) g

/-- Derivable without using any goal of `path`, nor any goal twice on one branch. -/
inductive Avoids : List α → α → Prop where
  | mk {path : List α} {g : α} {inst : List α} : g ∉ path → inst ∈ I g →
      (∀ h ∈ inst, Avoids (g :: path) h) → Avoids path g

end

section
variable {α : Type} [DecidableEq α] {I : α → List (List α)}

theorem search_yes : ∀ {n : Nat} {path : List α} {g : α},
    search I n path g = .yes → Derives I g
  | 0, _, _, h => by simp [search] at h
  | n + 1, path, g, h => by
    simp only [search] at h
    split at h
    · cases h
    · obtain ⟨inst, hi, hy⟩ := anyTri_yes.1 h
      exact .mk hi fun x hx => search_yes (allTri_yes.1 hy x hx)

theorem search_no : ∀ {n : Nat} {path : List α} {g : α},
    search I n path g = .no → ¬ Avoids I path g
  | 0, _, _, h => by simp [search] at h
  | n + 1, path, g, h => by
    intro av
    cases av with
    | mk hp hi hs =>
      simp only [search] at h
      split at h
      · contradiction
      · have := anyTri_no.1 h _ hi
        obtain ⟨x, hx, hn⟩ := allTri_no.1 this
        exact search_no hn (hs x hx)

omit [DecidableEq α] in
theorem DerivesH.mono : ∀ {n m : Nat} {g : α}, DerivesH I n g → n ≤ m → DerivesH I m g
  | _, m, _, .mk (n := n) hi hs, hle => by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact .mk hi fun x hx => DerivesH.mono (hs x hx) (by omega)

omit [DecidableEq α] in
theorem DerivesH.not_zero {g : α} : ¬ DerivesH I 0 g := by
  intro h; cases h

/-- A bound for finitely many goals, each with its own. -/
theorem bound_list {β : Type} (P : Nat → β → Prop) (mono : ∀ n m x, P n x → n ≤ m → P m x) :
    ∀ (l : List β), (∀ x ∈ l, ∃ n, P n x) → ∃ N, ∀ x ∈ l, P N x
  | [], _ => ⟨0, by simp⟩
  | x :: xs, h => by
    obtain ⟨n, hn⟩ := h x (by simp)
    obtain ⟨N, hN⟩ := bound_list P mono xs (fun y hy => h y (by simp [hy]))
    refine ⟨max n N, fun y hy => ?_⟩
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact mono _ _ _ hn (by omega)
    · exact mono _ _ _ (hN y hy) (by omega)

omit [DecidableEq α] in
theorem Derives.height {g : α} (h : Derives I g) : ∃ n, DerivesH I n g := by
  induction h with
  | @mk g inst hi _ ih =>
    obtain ⟨N, hN⟩ := bound_list (fun n x => DerivesH I n x)
      (fun _ _ _ a b => DerivesH.mono a b) inst ih
    exact ⟨N + 1, .mk hi hN⟩

omit [DecidableEq α] in
theorem DerivesH.derives : ∀ {n : Nat} {g : α}, DerivesH I n g → Derives I g
  | _, _, .mk hi hs => .mk hi fun x hx => DerivesH.derives (hs x hx)

omit [DecidableEq α] in
/-- The heart of the loop check: a goal derivable with height `n` is derivable without
the goals of a path none of which is derivable with height `n`. The proof takes a
derivation of least height. -/
theorem avoids_of_height : ∀ (n : Nat) {g : α} {path : List α}, DerivesH I n g →
    (∀ a ∈ path, ¬ DerivesH I n a) → Avoids I path g := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro g path hg hpath
    by_cases low : ∃ m, m < n ∧ DerivesH I m g
    · obtain ⟨m, hm, hd⟩ := low
      exact ih m hm hd fun a ha hma => hpath a ha (hma.mono (by omega))
    · cases hg with
      | @mk k _ inst hi hs =>
        refine .mk (fun hm => hpath g hm (.mk hi hs)) hi fun x hx => ?_
        refine ih k (by omega) (hs x hx) fun a ha hka => ?_
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · exact low ⟨k, by omega, hka⟩
        · exact hpath a ha (hka.mono (by omega))

omit [DecidableEq α] in
theorem derives_avoids {g : α} (h : Derives I g) : Avoids I [] g := by
  obtain ⟨n, hn⟩ := h.height
  exact avoids_of_height n hn (by simp)

theorem avoids_search {path : List α} {g : α} (h : Avoids I path g) :
    ∃ n, ∀ m, n ≤ m → search I m path g = .yes := by
  induction h with
  | @mk path g inst hp hi _ ih =>
    obtain ⟨N, hN⟩ := bound_list
      (fun n x => ∀ m, n ≤ m → search I m (g :: path) x = .yes)
      (fun n m x a b k hk => a k (by omega)) inst ih
    refine ⟨N + 1, fun m hm => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [search, hp, ite_false]
    exact anyTri_yes.2 ⟨inst, hi, allTri_yes.2 fun x hx => hN x hx k (by omega)⟩

/-- A derivable goal is found, with enough fuel and with any more. -/
theorem derives_search {g : α} (h : Derives I g) :
    ∃ n, ∀ m, n ≤ m → search I m [] g = .yes :=
  avoids_search (derives_avoids h)

/-- A `no` from the search refutes the goal. -/
theorem search_no_not_derives {n : Nat} {g : α} (h : search I n [] g = .no) :
    ¬ Derives I g :=
  fun d => search_no h (derives_avoids d)

/-- The search agrees with derivability: `yes` exactly for the derivable goals, given
fuel enough. -/
theorem derives_iff_search {g : α} : Derives I g ↔ ∃ n, search I n [] g = .yes :=
  ⟨fun h => let ⟨n, hn⟩ := derives_search h; ⟨n, hn n (Nat.le_refl n)⟩,
   fun ⟨_, h⟩ => search_yes h⟩

omit [DecidableEq α] in
/-- Derivability is monotone in the instances. -/
theorem Derives.mono {J : α → List (List α)} (sub : ∀ g inst, inst ∈ I g → inst ∈ J g)
    {g : α} (h : Derives I g) : Derives J g := by
  induction h with
  | mk hi _ ih => exact .mk (sub _ _ hi) ih

omit [DecidableEq α] in
/-- Derivability is sound for any meaning that every instance respects. -/
theorem Derives.sound {M : α → Prop}
    (local_sound : ∀ g inst, inst ∈ I g → (∀ h ∈ inst, M h) → M g)
    {g : α} (h : Derives I g) : M g := by
  induction h with
  | mk hi _ ih => exact local_sound _ _ hi ih

end

/-! ## Closures of finite lists, and a bound on the fuel -/

section
variable {α : Type} [DecidableEq α]

/-- Add to a list the elements it does not have yet, in order. -/
def addNew : List α → List α → List α
  | acc, [] => acc
  | acc, x :: xs => if x ∈ acc then addNew acc xs else addNew (acc ++ [x]) xs

/-- The closure of a list under a function that gives the neighbours of an element,
with at most `fuel` rounds: `some` when a round adds nothing, `none` when the fuel runs
out first. -/
def closeBy (nb : α → List α) : Nat → List α → Option (List α)
  | 0, _ => none
  | n + 1, l =>
    let l' := addNew l (l.flatMap nb)
    if l'.length = l.length then some l else closeBy nb n l'

theorem mem_addNew_left : ∀ {acc xs : List α} {x : α}, x ∈ acc → x ∈ addNew acc xs
  | _, [], _, h => h
  | acc, y :: ys, x, h => by
    simp only [addNew]
    split
    · exact mem_addNew_left h
    · exact mem_addNew_left (by simp [h])

theorem length_addNew : ∀ (acc xs : List α), acc.length ≤ (addNew acc xs).length
  | _, [] => Nat.le_refl _
  | acc, y :: ys => by
    simp only [addNew]
    split
    · exact length_addNew acc ys
    · have := length_addNew (acc ++ [y]) ys
      simp at this; omega

theorem addNew_same : ∀ {acc xs : List α}, (addNew acc xs).length = acc.length →
    ∀ x ∈ xs, x ∈ acc
  | _, [], _ => by simp
  | acc, y :: ys, h => by
    simp only [addNew] at h
    split at h
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · assumption
      · exact addNew_same h x hx
    · have := length_addNew (acc ++ [y]) ys
      simp at this; omega

/-- A closure that closes holds the list it started from, and the neighbours of every
element. -/
theorem closeBy_spec {nb : α → List α} : ∀ {n : Nat} {l L : List α}, closeBy nb n l = some L →
    (∀ x ∈ l, x ∈ L) ∧ (∀ x ∈ L, ∀ y ∈ nb x, y ∈ L)
  | 0, _, _, h => by simp [closeBy] at h
  | n + 1, l, L, h => by
    simp only [closeBy] at h
    split at h
    · cases h
      refine ⟨fun x hx => hx, fun x hx y hy => ?_⟩
      exact addNew_same (by assumption) y (List.mem_flatMap.2 ⟨x, hx, hy⟩)
    · have ⟨h1, h2⟩ := closeBy_spec h
      exact ⟨fun x hx => h1 x (mem_addNew_left hx), h2⟩

/-- Once a closure closes, more fuel gives the same list. -/
theorem closeBy_mono {nb : α → List α} : ∀ {n m : Nat} {l L : List α},
    closeBy nb n l = some L → n ≤ m → closeBy nb m l = some L
  | 0, _, _, _, h, _ => by simp [closeBy] at h
  | n + 1, m, l, L, h, hle => by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [closeBy] at h ⊢
    split at h
    · rw [ite_eq_left (by assumption)]; exact h
    · rw [ite_eq_right (by assumption)]; exact closeBy_mono h (by omega)

/-- A closure has at most one result. -/
theorem closeBy_unique {nb : α → List α} {n m : Nat} {l L L' : List α}
    (h : closeBy nb n l = some L) (h' : closeBy nb m l = some L') : L = L' := by
  have a := closeBy_mono h (Nat.le_max_left n m)
  have b := closeBy_mono h' (Nat.le_max_right n m)
  rw [a] at b; exact Option.some.inj b

/-- A list without repetitions, inside another, is no longer. -/
theorem length_le_of_nodup : ∀ {l G : List α}, l.Nodup → (∀ x ∈ l, x ∈ G) → l.length ≤ G.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, G, hn, hs => by
    rw [List.nodup_cons] at hn
    have hx : x ∈ G := hs x (by simp)
    have := length_le_of_nodup (G := G.erase x) hn.2 fun y hy =>
      (List.mem_erase_of_ne (fun e => hn.1 (by rw [← e]; exact hy))).2 (hs y (by simp [hy]))
    rw [List.length_erase_of_mem hx] at this
    have : 0 < G.length := List.length_pos_of_mem hx
    simp; omega

theorem allTri_ne_cut {β : Type} {f : β → Tri} {l : List β} (h : ∀ x ∈ l, f x ≠ .cut) :
    allTri f l ≠ .cut := by
  by_cases hn : ∃ x ∈ l, f x = .no
  · rw [allTri_no.2 hn]; simp
  · have : ∀ x ∈ l, f x = .yes := by
      intro x hx
      have := h x hx
      cases e : f x
      · rfl
      · exact absurd ⟨x, hx, e⟩ hn
      · exact absurd e this
    rw [allTri_yes.2 this]; simp

theorem anyTri_ne_cut {β : Type} {f : β → Tri} {l : List β} (h : ∀ x ∈ l, f x ≠ .cut) :
    anyTri f l ≠ .cut := by
  by_cases hy : ∃ x ∈ l, f x = .yes
  · rw [anyTri_yes.2 hy]; simp
  · have : ∀ x ∈ l, f x = .no := by
      intro x hx
      have := h x hx
      cases e : f x
      · exact absurd ⟨x, hx, e⟩ hy
      · rfl
      · exact absurd e this
    rw [anyTri_no.2 this]; simp

/-- The goals reachable from a goal by the instances. -/
def premises (I : α → List (List α)) (g : α) : List α := (I g).flatten

/-- Fuel enough: if the goals reachable from a goal by the instances lie in a finite list
`G`, closed under the instances, the search with fuel `G.length + 1` does not run out. -/
theorem search_not_cut {I : α → List (List α)} {G : List α}
    (closed : ∀ x ∈ G, ∀ y ∈ premises I x, y ∈ G) :
    ∀ (n : Nat) {path : List α} {g : α}, g ∈ G → path.Nodup → (∀ x ∈ path, x ∈ G) →
      G.length < n + path.length → search I n path g ≠ .cut
  | 0, path, g, _, hn, hs, hlt => by
    have := length_le_of_nodup hn hs; omega
  | n + 1, path, g, hg, hn, hs, hlt => by
    simp only [search]
    split
    · simp
    · rename_i hgp
      have hn' : (g :: path).Nodup := List.nodup_cons.2 ⟨hgp, hn⟩
      have hs' : ∀ x ∈ g :: path, x ∈ G := by
        intro x hx; simp only [List.mem_cons] at hx; rcases hx with rfl | hx
        · exact hg
        · exact hs x hx
      have sub : ∀ inst ∈ I g, ∀ h ∈ inst, search I n (g :: path) h ≠ .cut := by
        intro inst hi h hh
        exact search_not_cut closed n (closed g hg h (List.mem_flatten.2 ⟨inst, hi, hh⟩))
          hn' hs' (by simp; omega)
      exact anyTri_ne_cut fun inst hi => allTri_ne_cut fun h hh => sub inst hi h hh

end

end Codicil.Types.Decide.Universe
