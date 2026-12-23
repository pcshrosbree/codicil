import Codicil.Method.Follow

/-!
# Following a method: examples

Small machines on which the scheme of `Codicil.Method.Follow` runs. In all of them a frame
is a number and a refusal is a string. **None of them says anything of the standard:** they
are made up, to show how the scheme behaves and why its theorems ask for what they ask for.

* `loop`: a method with a loop, whose arrivals combine by the larger number. What the
  solver keeps, what the checker says of wrong maps, and each definition on one case it
  admits. It meets both conditions, `Settles` and `Monotone`.
* `once`: one instruction. Every way in which following it can end.
* `firstWins` and `oneAfterZero`: the order of the visits can decide which frames are kept,
  and whether following the method ends with frames kept or stopped. Both settle.
* `noGrowth` and `oneRefused`: a stable map exists and the solver is stopped all the same.
  Each fails one of the two parts of `Monotone` that speak of the machine.
* `fromZero`: what `Monotone` asks of the arrivals at a smaller frame, and what it allows.
* `counting` and `lastWins`: the solver keeps a map that is not stable. Each fails one of
  the two parts of `Settles`.
* `climbing`: both conditions hold, and the visits never end.
-/

namespace Codicil.Method.Follow.Examples

open Codicil.Method

/-! ## A loop -/

/-- A method of three instructions, that begins at 0 with the frame `first`. From 0 control
goes to 1 with the same frame. From 1 it goes back to 0, with 3 if the frame is smaller, and
on to 2 with the same frame. At 2 the method ends, which a frame above 5 does not allow.
Where control arrives, the larger of the two frames is kept, and a frame above 9 cannot
arrive. -/
def loop (first : Nat) : Steps Nat String where
  entry := .ok [(0, first)]
  after pc f :=
    match pc with
    | 0 => .ok [(1, f)]
    | 1 => .ok [(0, max f 3), (2, f)]
    | 2 => if 5 < f then .error "too large to end with" else .ok []
    | _ => .error "no instruction here"
  arrive _ f o :=
    if 9 < f then .error "too large to arrive" else
      match o with
      | none => .ok f
      | some r => .ok (max f r)

/-- A map that `loop 1` leaves as it is: 3 everywhere. -/
def threes : Kept Nat := [(0, 3), (1, 3), (2, 3)]

/-- What the solver keeps for `loop 1`. The later pairs are the frames kept at first, which
the earlier pairs replace. -/
def loopKept : Kept Nat := [(2, 3), (1, 3), (2, 1), (0, 3), (1, 1), (0, 1)]

/-! ### The solver -/

/-- The beginning keeps the frame of the entry's arrival, and 0 is to be visited. -/
example : start (loop 1) = .ok ⟨[(0, 1)], [0]⟩ := rfl

/-- The visit of 1 replaces the frame at 0, so that 0 is to be visited again, before 2. -/
example : visit (loop 1) ⟨[(1, 1), (0, 1)], [1]⟩ 1 =
    .ok ⟨[(2, 1), (0, 3), (1, 1), (0, 1)], [0, 2]⟩ := rfl

/-- Six visits are enough. -/
theorem loop_solve : solve (loop 1) 6 = .kept loopKept := by decide

/-- Five are not: 2 is still to be visited. -/
theorem loop_outOfFuel : solve (loop 1) 5 = .outOfFuel ⟨loopKept, [2]⟩ := by decide

/-- With no fuel, the solver answers with the beginning. -/
example : solve (loop 1) 0 = .outOfFuel ⟨[(0, 1)], [0]⟩ := by decide

/-- More fuel changes nothing, by the theorem. That the fuel is not less is needed there:
see `loop_outOfFuel`. -/
example (n : Nat) (h : 6 ≤ n) : solve (loop 1) n = .kept loopKept :=
  solve_fuel (o := .kept loopKept) loop_solve h

/-- With the checker at the end, the answer is the same. -/
example : solveChecked (loop 1) 6 = .kept loopKept := by decide

/-- The solver with the checker says when it is out of fuel. -/
example : solveChecked (loop 1) 5 = .outOfFuel ⟨loopKept, [2]⟩ := by decide

/-- From 7, following the method is stopped at 2, the third address visited. -/
theorem loop7_solve :
    solve (loop 7) 3 = .stopped (.refused (.instruction 2) "too large to end with") := by
  decide

/-- The solver with the checker is stopped where the solver is. -/
example : solveChecked (loop 7) 3 =
    .stopped (.refused (.instruction 2) "too large to end with") := by decide

/-- With one visit less the solver from 7 is out of fuel, and does not say it is stopped. -/
example : solve (loop 7) 2 = .outOfFuel ⟨[(2, 7), (1, 7), (0, 7)], [2]⟩ := by decide

/-- From 10, the arrival of the entry is refused, and no fuel is needed to say so. -/
theorem loop10_start : start (loop 10) =
    .error (.arrivalRefused .entry 0 10 none "too large to arrive") := rfl

/-- The solver from 10. -/
example : solve (loop 10) 0 =
    .stopped (.arrivalRefused .entry 0 10 none "too large to arrive") := by decide

/-- A method whose entry is refused: it gives no list of arrivals, not even an empty one. -/
def noEntry : Steps Nat String where
  entry := .error "no beginning"
  after _ _ := .ok []
  arrive _ f _ := .ok f

/-- It is stopped at the entry. -/
example : solve noEntry 0 = .stopped (.refused .entry "no beginning") := by decide

/-- The checker reports the entry's refusal, even of a map that keeps nothing. -/
example : check noEntry [] = [.refused .entry "no beginning"] := by decide

/-- An entry that is not refused, and gives an empty list of arrivals. Only an arrival puts
an address among those to visit, so nothing is kept and nothing is visited; and following
the method ends with that, not stopped. -/
example : start { loop 1 with entry := .ok [] } = .ok ⟨[], []⟩ ∧
    solve { loop 1 with entry := .ok [] } 0 = .kept [] := ⟨rfl, rfl⟩

/-! ### The checker -/

/-- What the solver keeps has no fault, and neither has the map without the replaced
pairs. -/
example : check (loop 1) loopKept = [] ∧ check (loop 1) threes = [] := by decide

/-- A map that keeps nothing: the arrival of the entry finds no frame. -/
example : check (loop 1) [] = [.noFrame .entry 0 1] := by decide

/-- A frame too small at 2: the arrival from 1 would change it. -/
example : check (loop 1) [(0, 3), (1, 3), (2, 2)] =
    [.wouldChange (.instruction 1) 2 3 2 3] := by decide

/-- Frames too large for the end of the method. -/
example : check (loop 1) [(0, 6), (1, 6), (2, 6)] =
    [.refused (.instruction 2) "too large to end with"] := by decide

/-- A frame at 0 that cannot arrive at 1. -/
example : check (loop 1) [(0, 10), (1, 3), (2, 3)] =
    [.arrivalRefused (.instruction 0) 1 10 3 "too large to arrive"] := by decide

/-- A frame kept at an address of no instruction. -/
example : check (loop 1) (threes ++ [(8, 3)]) =
    [.refused (.instruction 8) "no instruction here"] := by decide

/-- Every fault is reported, of the entry first and then of each address in the order of the
map. -/
example : check (loop 4) [(1, 2), (0, 3)] =
    [.wouldChange .entry 0 4 3 4, .noFrame (.instruction 1) 2 2,
      .wouldChange (.instruction 0) 1 3 2 3] := by decide

/-! ### A map in which an address is repeated -/

/-- The first pair with an address is the one that counts. A later one is not looked at,
even if it could not be kept. -/
example : check (loop 1) (threes ++ [(2, 9)]) = [] ∧
    check (loop 1) ((2, 9) :: threes) ≠ [] := by decide

/-- An address that occurs twice is checked twice, both times at the frame kept for it, so
the same fault is reported twice. -/
example : check (loop 1) [(0, 3), (1, 3), (2, 2), (1, 1)] =
    [.wouldChange (.instruction 1) 2 3 2 3, .wouldChange (.instruction 1) 2 3 2 3] := by
  decide

/-- The frame at an address, where it is repeated and where there is none; and after another
is kept there. -/
example : Kept.frame [(2, 3), (2, 1)] 2 = some 3 ∧ Kept.frame [(2, 3), (2, 1)] 1 = none ∧
    (Kept.set [(2, 3), (1, 5)] 2 4).frame 2 = some 4 ∧
    (Kept.set [(2, 3), (1, 5)] 2 4).frame 1 = some 5 := by decide

/-! ### One arrival, and one visit -/

/-- An arrival that leaves the frame as it is changes nothing: the address is not visited
again. -/
example : land (loop 1) .entry ⟨[(0, 3)], []⟩ (0, 2) = .ok ⟨[(0, 3)], []⟩ := rfl

/-- One that changes it puts the address after those still to visit. -/
example : land (loop 1) .entry ⟨[(0, 3)], [1, 2]⟩ (0, 4) =
    .ok ⟨[(0, 4), (0, 3)], [1, 2, 0]⟩ := rfl

/-- If the address is there already, it stays where it is and is not put there twice. -/
example : land (loop 1) .entry ⟨[(0, 3)], [0, 2]⟩ (0, 4) =
    .ok ⟨[(0, 4), (0, 3)], [0, 2]⟩ := rfl

/-- Arrivals land in order. In the first list the first two go to different addresses, and
the third finds the frame that the second left, and leaves it as it is. In the second list
the second arrival is refused, at the frame that the first left, and the third is not
reached. -/
example : landAll (loop 1) .entry ⟨[], []⟩ [(1, 2), (0, 4), (0, 3)] =
      .ok ⟨[(0, 4), (1, 2)], [1, 0]⟩ ∧
    landAll (loop 1) .entry ⟨[], []⟩ [(0, 4), (0, 11), (0, 12)] =
      .error (.arrivalRefused .entry 0 11 (some 4) "too large to arrive") := ⟨rfl, rfl⟩

/-- A visit takes the address off wherever it stands, however often. An address with no
frame kept is only taken off. The solver meets neither case; the definition is total. -/
example : visit (loop 1) ⟨[], [5, 6, 5]⟩ 5 = .ok ⟨[], [6]⟩ ∧
    visit (loop 1) ⟨[(2, 3)], [2, 6, 2]⟩ 2 = .ok ⟨[(2, 3)], [6]⟩ := ⟨rfl, rfl⟩

/-- In order, only the first address can be taken; in any order, each of them, and no
other. -/
example : inOrder [4, 7] 4 ∧ ¬ inOrder [4, 7] 7 ∧ anyOrder [4, 7] 4 ∧ anyOrder [4, 7] 7 ∧
    ¬ anyOrder [4, 7] 5 := by
  simp [inOrder, anyOrder]

/-! ### The relations, from their definitions -/

/-- An arrival of 2 lands on a frame 3; one of 4 does not, and neither does one at an
address with no frame. -/
theorem loop_lands : Lands (loop 1) threes (0, 2) ∧ ¬ Lands (loop 1) threes (0, 4) ∧
    ¬ Lands (loop 1) threes (7, 2) := by
  refine ⟨⟨3, rfl, rfl⟩, ?_, ?_⟩
  · rintro ⟨f, hf, ha⟩
    cases hf
    exact absurd ha (by simp [loop])
  · rintro ⟨f, hf, _⟩
    cases hf

/-- What an instruction gives is what it gives at the frame kept for it, and an instruction
with no frame kept gives nothing at all, not even a refusal. -/
theorem loop_gives : Gives (loop 1) threes .entry (.ok [(0, 1)]) ∧
    Gives (loop 1) threes (.instruction 0) (.ok [(1, 3)]) ∧
    ∀ r, ¬ Gives (loop 1) threes (.instruction 7) r := by
  refine ⟨rfl, ⟨3, rfl, rfl⟩, ?_⟩
  rintro r ⟨f, hf, _⟩
  cases hf

/-- The same frame everywhere, if it is from 3 to 5, is a stable map of `loop 1`. -/
theorem loop_stable_of {u : Nat} (h3 : 3 ≤ u) (h5 : u ≤ 5) :
    Stable (loop 1) [(0, u), (1, u), (2, u)] := by
  have land : ∀ t f, t < 3 → f ≤ u → Lands (loop 1) [(0, u), (1, u), (2, u)] (t, f) := by
    intro t f ht hf
    refine ⟨u, ?_, ?_⟩
    · match t with
      | 0 | 1 | 2 => rfl
      | t + 3 => omega
    · have h9 : ¬ 9 < f := by omega
      simp only [loop, h9, ite_false]
      rw [Nat.max_eq_right hf]
  refine ⟨⟨_, rfl, ?_⟩, ?_⟩
  · intro a ha
    cases List.mem_singleton.1 ha
    exact land 0 1 (by omega) (by omega)
  · intro pc f hf
    match pc with
    | 0 =>
      cases hf
      refine ⟨_, rfl, fun a ha => ?_⟩
      cases List.mem_singleton.1 ha
      exact land 1 u (by omega) (Nat.le_refl u)
    | 1 =>
      cases hf
      refine ⟨_, rfl, fun a ha => ?_⟩
      cases ha with
      | head => exact land 0 _ (by omega) (by omega)
      | tail _ ha =>
        cases List.mem_singleton.1 ha
        exact land 2 u (by omega) (Nat.le_refl u)
    | 2 =>
      cases hf
      have : ¬ 5 < u := by omega
      exact ⟨[], by simp [loop, this], fun _ ha => nomatch ha⟩
    | n + 3 => simp [Kept.frame, List.lookup] at hf

/-- 3 everywhere is a stable map. -/
theorem loop_stable : Stable (loop 1) threes := loop_stable_of (by decide) (by decide)

/-- So is 4 everywhere: a method can have more than one stable map, and the solver finds the
smaller of these. -/
theorem loop_stable_fours : Stable (loop 1) [(0, 4), (1, 4), (2, 4)] :=
  loop_stable_of (by decide) (by decide)

/-- A map that keeps nothing is not stable: the entry's arrival does not land. -/
theorem loop_not_stable_empty : ¬ Stable (loop 1) [] := by
  rintro ⟨⟨as, he, hl⟩, _⟩
  cases he
  obtain ⟨f, hf, _⟩ := hl _ (List.mem_cons_self ..)
  cases hf

/-- Nor is one in which the entry's arrival lands and an instruction's does not. -/
theorem loop_not_stable : ¬ Stable (loop 1) [(0, 3), (1, 3), (2, 2)] := by
  rintro ⟨_, hi⟩
  obtain ⟨as, he, hl⟩ := hi 1 3 rfl
  cases he
  obtain ⟨f, hf, ha⟩ := hl (2, 3) (by decide)
  cases hf
  exact absurd ha (by simp [loop])

/-- Nor is one with a frame at which an instruction is refused. -/
theorem loop_not_stable_refused : ¬ Stable (loop 1) [(0, 6), (1, 6), (2, 6)] := by
  rintro ⟨_, hi⟩
  obtain ⟨as, he, _⟩ := hi 2 6 rfl
  exact absurd he (by simp [loop])

/-- An origin that is refused. -/
example : Faulty (loop 1) [(0, 6), (1, 6), (2, 6)]
    (.refused (.instruction 2) "too large to end with") :=
  .refused ⟨6, rfl, rfl⟩

/-- An arrival that finds no frame. -/
example : Faulty (loop 1) [] (.noFrame .entry 0 1) :=
  .noFrame (a := (0, 1)) (as := [(0, 1)]) rfl (by decide) rfl

/-- An arrival that cannot be combined with the frame kept. -/
example : Faulty (loop 1) [(0, 10), (1, 3), (2, 3)]
    (.arrivalRefused (.instruction 0) 1 10 3 "too large to arrive") :=
  .arrivalRefused (a := (1, 10)) (as := [(1, 10)]) ⟨10, rfl, rfl⟩ (by decide) rfl rfl

/-- An arrival that would change the frame kept. -/
example : Faulty (loop 1) [(0, 3), (1, 3), (2, 2)]
    (.wouldChange (.instruction 1) 2 3 2 3) :=
  .wouldChange (a := (2, 3)) (as := [(0, 3), (2, 3)]) ⟨3, rfl, rfl⟩ (by decide) rfl rfl
    (by decide)

/-- An arrival that leaves the frame as it is is not a fault, even stated as a change of the
frame to itself. -/
theorem loop_not_faulty_same : ¬ Faulty (loop 1) threes (.wouldChange .entry 0 1 3 3) := by
  intro h
  generalize e : Fault.wouldChange (E := String) Origin.entry 0 1 3 3 = x at h
  cases h with
  | wouldChange _ _ _ _ hne =>
    injection e with _ _ _ e₁ e₂
    exact hne (e₂.symm.trans e₁)
  | _ => cases e

/-- Following `loop 1` can end with the frames of `loopKept`: the six visits, one by one,
in order. -/
theorem loop_runs : RunsBy (loop 1) inOrder (.kept loopKept) :=
  .done (w₀ := ⟨[(0, 1)], [0]⟩) (w := ⟨loopKept, []⟩) rfl
    (.visit (pc := 0) (w' := ⟨[(1, 1), (0, 1)], [1]⟩) rfl rfl
    (.visit (pc := 1) (w' := ⟨[(2, 1), (0, 3), (1, 1), (0, 1)], [0, 2]⟩) rfl rfl
    (.visit (pc := 0) (w' := ⟨[(1, 3), (2, 1), (0, 3), (1, 1), (0, 1)], [2, 1]⟩) rfl
      rfl
    (.visit (pc := 2) (w' := ⟨[(1, 3), (2, 1), (0, 3), (1, 1), (0, 1)], [1]⟩) rfl
      rfl
    (.visit (pc := 1) (w' := ⟨[(2, 3), (1, 3), (2, 1), (0, 3), (1, 1), (0, 1)], [2]⟩) rfl
      rfl
    (.visit (pc := 2) (w' := ⟨[(2, 3), (1, 3), (2, 1), (0, 3), (1, 1), (0, 1)], []⟩) rfl
      rfl
    (.here _))))))) rfl

/-- Following `loop 7` can end stopped, at a visit. -/
theorem loop7_runs : RunsBy (loop 7) inOrder
    (.stopped (.refused (.instruction 2) "too large to end with")) :=
  .stopped (w₀ := ⟨[(0, 7)], [0]⟩) (w := ⟨[(2, 7), (1, 7), (0, 7)], [2]⟩) (pc := 2)
    rfl
    (.visit (pc := 0) (w' := ⟨[(1, 7), (0, 7)], [1]⟩) rfl rfl
    (.visit (pc := 1) (w' := ⟨[(2, 7), (1, 7), (0, 7)], [2]⟩) rfl rfl
    (.here _))) rfl rfl

/-- Following `loop 10` ends stopped, at the beginning. -/
example : RunsBy (loop 10) inOrder
    (.stopped (.arrivalRefused .entry 0 10 none "too large to arrive")) :=
  .refusedAtEntry loop10_start

/-! ### The conditions hold of it -/

/-- The arrivals of `loop` settle, wherever it begins. -/
theorem loop_settles (n : Nat) : Settles (loop n) where
  again t f o r h := by
    simp only [loop] at h ⊢
    split at h
    · cases h
    · rename_i h9
      simp only [h9, ite_false]
      cases o <;> cases h <;> exact congrArg _ (by omega)
  later t f g r r' h h' := by
    simp only [loop] at h h' ⊢
    split at h
    · cases h
    · rename_i h9
      split at h'
      · cases h'
      · simp only [h9, ite_false]
        injection h with h
        injection h' with h'
        exact congrArg _ (by omega)

/-- The arrivals of `loop` are monotone for the order of the numbers. -/
theorem loop_monotone (n : Nat) : Monotone (loop n) (· ≤ ·) where
  refl := Nat.le_refl
  after pc f f' as' hle h := by
    match pc with
    | 0 =>
      cases h
      refine ⟨_, rfl, fun a ha => ?_⟩
      cases List.mem_singleton.1 ha
      exact ⟨(1, f'), List.mem_singleton.2 rfl, rfl, hle⟩
    | 1 =>
      cases h
      refine ⟨_, rfl, fun a ha => ?_⟩
      cases ha with
      | head => exact ⟨(0, max f' 3), by simp, rfl, by dsimp only; omega⟩
      | tail _ ha =>
        cases List.mem_singleton.1 ha
        exact ⟨(2, f'), by simp, rfl, hle⟩
    | 2 =>
      simp only [loop] at h ⊢
      split at h
      · cases h
      · cases h
        have : ¬ 5 < f := by omega
        exact ⟨[], by simp [this], fun _ ha => nomatch ha⟩
    | _ + 3 => cases h
  arrive t g g' o u hle ho h := by
    simp only [loop] at h ⊢
    split at h
    · cases h
    · injection h with h
      have h9 : ¬ 9 < g := by omega
      simp only [h9, ite_false]
      cases o with
      | none => exact ⟨g, rfl, by omega⟩
      | some f =>
        have := ho f rfl
        exact ⟨_, rfl, by omega⟩

/-- So what is kept is below each stable map, in whatever order the addresses are taken. -/
example {k c : Kept Nat} (h : Runs (loop 1) (.kept k)) (hc : Stable (loop 1) c) :
    k.Below (· ≤ ·) c :=
  runs_below (loop_monotone 1) hc h

/-- From the definition: the kept map is below 4 everywhere, and that is not below it. A map
with a frame where the other has none is not below the other. -/
theorem loop_below : Kept.Below (· ≤ ·) threes [(0, 4), (1, 4), (2, 4)] ∧
    ¬ Kept.Below (· ≤ ·) [(0, 4), (1, 4), (2, 4)] threes ∧
    ¬ Kept.Below (· ≤ ·) threes [] := by
  refine ⟨?_, ?_, ?_⟩
  · intro pc f hf
    match pc with
    | 0 | 1 | 2 =>
      cases hf
      exact ⟨4, rfl, by decide⟩
    | n + 3 => simp [threes, Kept.frame, List.lookup] at hf
  · intro h
    obtain ⟨f, hf, hle⟩ := h 0 4 rfl
    cases hf
    exact absurd hle (by decide)
  · intro h
    obtain ⟨f, hf, _⟩ := h 0 3 rfl
    cases hf

/-- **A stable map is needed** for the solver not to be stopped. The arrivals of `loop 7` are
monotone too, and it is stopped; so it has no stable map. -/
theorem loop7_no_stable (c : Kept Nat) : ¬ Stable (loop 7) c := fun h =>
  runs_not_stopped (loop_monotone 7) h _ (runs_of_inOrder loop7_runs)

/-! ## One instruction: every way it can end -/

/-- A method of one instruction, which begins and ends there. -/
def once : Steps Nat String where
  entry := .ok [(0, 1)]
  after _ _ := .ok []
  arrive _ f o := .ok (o.getD f)

/-- Following it ends with the frame of the entry kept, and in no other way: not before the
address is visited, and not stopped. Proved from the definition of the relation. -/
theorem once_runs (o : Outcome Nat String) : Runs once o ↔ o = .kept [(0, 1)] := by
  have first : ∀ {pc w'}, anyOrder [0] pc → visit once ⟨[(0, 1)], [0]⟩ pc = .ok w' →
      w' = ⟨[(0, 1)], []⟩ := by
    intro pc w' p v
    cases List.mem_singleton.1 p
    cases v
    rfl
  constructor
  · intro h
    cases h with
    | refusedAtEntry h => cases h
    | done h r e =>
      cases h
      cases r with
      | here => cases e
      | visit p v r =>
        cases first p v
        cases r with
        | here => rfl
        | visit p => cases p
    | stopped h r p v =>
      cases h
      cases r with
      | here =>
        cases List.mem_singleton.1 p
        cases v
      | visit p' v' r =>
        cases first p' v'
        cases r with
        | here => cases p
        | visit p => cases p
  · rintro rfl
    exact .done (w₀ := ⟨[(0, 1)], [0]⟩) (w := ⟨[(0, 1)], []⟩) rfl
      (.visit (pc := 0) (List.mem_singleton.2 rfl) rfl (.here _)) rfl

/-! ## The order can decide what is kept -/

/-- The entry goes to 0 with 0 and to 1 with 1; from each, control goes to 2 with its
frame. The first frame to arrive at an address is kept, whatever arrives later. -/
def firstWins : Steps Nat String where
  entry := .ok [(0, 0), (1, 1)]
  after pc f := if pc = 2 then .ok [] else .ok [(2, f)]
  arrive _ f o := .ok (o.getD f)

/-- Its arrivals settle. -/
theorem firstWins_settles : Settles firstWins where
  again _ _ _ _ _ := rfl
  later _ _ _ _ _ _ _ := rfl

/-- If 0 is visited first, 0 is kept at 2; if 1 is, 1. So `inOrder_unique` does not hold of
following the method in any order, and neither does the converse of `runs_of_inOrder`. -/
theorem order_decides_kept :
    Runs firstWins (.kept [(2, 0), (1, 1), (0, 0)]) ∧
    Runs firstWins (.kept [(2, 1), (1, 1), (0, 0)]) ∧
    Kept.frame [(2, 0), (1, 1), (0, 0)] 2 ≠ Kept.frame [(2, 1), (1, 1), (0, 0)] 2 ∧
    ¬ RunsBy firstWins inOrder (.kept [(2, 1), (1, 1), (0, 0)]) := by
  have zero : RunsBy firstWins inOrder (.kept [(2, 0), (1, 1), (0, 0)]) :=
    (solve_iff_runs _ _).1 ⟨3, by decide⟩
  refine ⟨runs_of_inOrder zero, ?_, by decide, ?_⟩
  · exact .done (w₀ := ⟨[(1, 1), (0, 0)], [0, 1]⟩) (w := ⟨[(2, 1), (1, 1), (0, 0)], []⟩)
      rfl
      (.visit (pc := 1) (w' := ⟨[(2, 1), (1, 1), (0, 0)], [0, 2]⟩) (by simp [anyOrder])
        rfl
      (.visit (pc := 0) (w' := ⟨[(2, 1), (1, 1), (0, 0)], [2]⟩) (by simp [anyOrder])
        rfl
      (.visit (pc := 2) (w' := ⟨[(2, 1), (1, 1), (0, 0)], []⟩) (by simp [anyOrder])
        rfl
      (.here _)))) rfl
  · intro one
    exact absurd (inOrder_unique zero one) (by decide)

/-- Both maps are stable, as `runs_stable` says: to be stable is not to be the only one. -/
example : Stable firstWins [(2, 0), (1, 1), (0, 0)] ∧
    Stable firstWins [(2, 1), (1, 1), (0, 0)] :=
  ⟨runs_stable firstWins_settles order_decides_kept.1,
    runs_stable firstWins_settles order_decides_kept.2.1⟩

/-! ## The order can decide whether following the method is stopped -/

/-- As `firstWins`, but for one thing: 1 cannot arrive where 0 is kept. -/
def oneAfterZero : Steps Nat String where
  entry := .ok [(0, 0), (1, 1)]
  after pc f := if pc = 2 then .ok [] else .ok [(2, f)]
  arrive _ f o :=
    if f = 1 ∧ o = some 0 then .error "1 after 0" else .ok (o.getD f)

/-- Its arrivals settle too. -/
theorem oneAfterZero_settles : Settles oneAfterZero where
  again t f o r h := by
    simp only [oneAfterZero] at h ⊢
    split at h
    · cases h
    · cases h
      cases o with
      | none =>
        have : ¬ (f = 1 ∧ f = 0) := by omega
        simp [this]
      | some r => simp_all
  later t f g r r' h h' := by
    simp only [oneAfterZero] at h' ⊢
    split at h'
    · cases h'
    · cases h'
      exact h

/-- If 0 is visited first, the arrival from 1 is refused at 2; if 1 is, the arrival from 0
leaves the frame as it is, and following the method ends with frames kept. -/
theorem order_decides_stopped :
    Runs oneAfterZero (.kept [(2, 1), (1, 1), (0, 0)]) ∧
    Runs oneAfterZero
      (.stopped (.arrivalRefused (.instruction 1) 2 1 (some 0) "1 after 0")) := by
  constructor
  · exact .done (w₀ := ⟨[(1, 1), (0, 0)], [0, 1]⟩) (w := ⟨[(2, 1), (1, 1), (0, 0)], []⟩)
      rfl
      (.visit (pc := 1) (w' := ⟨[(2, 1), (1, 1), (0, 0)], [0, 2]⟩) (by simp [anyOrder])
        rfl
      (.visit (pc := 0) (w' := ⟨[(2, 1), (1, 1), (0, 0)], [2]⟩) (by simp [anyOrder])
        rfl
      (.visit (pc := 2) (w' := ⟨[(2, 1), (1, 1), (0, 0)], []⟩) (by simp [anyOrder])
        rfl
      (.here _)))) rfl
  · exact .stopped (w₀ := ⟨[(1, 1), (0, 0)], [0, 1]⟩)
      (w := ⟨[(2, 0), (1, 1), (0, 0)], [1, 2]⟩) (pc := 1) rfl
      (.visit (pc := 0) (by simp [anyOrder]) rfl (.here _))
      (by simp [anyOrder]) rfl

/-! ## A stable map can exist where the solver is stopped -/

/-- The part of `Monotone` that speaks of `Steps.after`, for the order of the numbers. -/
def AfterMonotone (S : Steps Nat String) : Prop :=
  ∀ (pc : Nat) (f f' : Nat) (as' : List (Nat × Nat)), f ≤ f' → S.after pc f' = .ok as' →
    ∃ as, S.after pc f = .ok as ∧ ∀ a ∈ as, ∃ a' ∈ as', a.1 = a'.1 ∧ a.2 ≤ a'.2

/-- The part of `Monotone` that speaks of `Steps.arrive`, for the order of the numbers. -/
def ArriveMonotone (S : Steps Nat String) : Prop :=
  ∀ (t : Nat) (g g' : Nat) (o : Option Nat) (u : Nat), g ≤ g' → (∀ f, o = some f → f ≤ u) →
    S.arrive t g' (some u) = .ok u → ∃ r, S.arrive t g o = .ok r ∧ r ≤ u

/-- For the order of the numbers, `Monotone` is these two parts. -/
theorem monotone_iff (S : Steps Nat String) :
    Monotone S (· ≤ ·) ↔ AfterMonotone S ∧ ArriveMonotone S :=
  ⟨fun h => ⟨h.after, h.arrive⟩,
    fun h => ⟨Nat.le_refl, h.1, h.2⟩⟩

/-- 1 and then 2 arrive at the one instruction. An arrival larger than the frame kept is
refused. -/
def noGrowth : Steps Nat String where
  entry := .ok [(0, 1), (0, 2)]
  after _ _ := .ok []
  arrive _ f o :=
    match o with
    | none => .ok f
    | some r => if r < f then .error "larger than what is kept" else .ok r

/-- 2 is a stable map; the solver keeps 1 first, and is stopped at 2, for every fuel. Only
the part of `Monotone` on `Steps.arrive` fails. -/
theorem noGrowth_stopped :
    Stable noGrowth [(0, 2)] ∧
    (∀ n, solve noGrowth n =
      .stopped (.arrivalRefused .entry 0 2 (some 1) "larger than what is kept")) ∧
    AfterMonotone noGrowth ∧ ¬ ArriveMonotone noGrowth := by
  refine ⟨(stable_iff_check _ _).2 (by decide), fun _ => rfl, ?_, ?_⟩
  · intro _ _ _ _ _ h
    cases h
    exact ⟨[], rfl, fun _ ha => nomatch ha⟩
  · intro h
    obtain ⟨r, hr, _⟩ := h 0 2 2 (some 1) 2 (by decide)
      (fun f hf => by cases hf; decide) rfl
    exact absurd hr (by simp [noGrowth])

/-- **That the order is reflexive is needed.** For the relation that never holds, the other
parts of `Monotone` hold of every machine, because each supposes that two frames are
related. And `noGrowth` is stopped, though 2 is a stable map of it (`noGrowth_stopped`). -/
theorem refl_needed :
    (∀ (pc f f' : Nat) (as' : List (Nat × Nat)), False → noGrowth.after pc f' = .ok as' →
      ∃ as, noGrowth.after pc f = .ok as ∧ ∀ a ∈ as, ∃ a' ∈ as', a.1 = a'.1 ∧ False) ∧
    (∀ (t g g' : Nat) (o : Option Nat) (u : Nat), False → (∀ f, o = some f → False) →
      noGrowth.arrive t g' (some u) = .ok u → ∃ r, noGrowth.arrive t g o = .ok r ∧ False) ∧
    Runs noGrowth
      (.stopped (.arrivalRefused .entry 0 2 (some 1) "larger than what is kept")) :=
  ⟨fun _ _ _ _ h => h.elim, fun _ _ _ _ _ h => h.elim,
    .refusedAtEntry rfl⟩

/-- 1 arrives at the one instruction, which is refused at 1 and gives an empty list of
arrivals at any other frame. The larger frame is kept. -/
def oneRefused : Steps Nat String where
  entry := .ok [(0, 1)]
  after _ f := if f = 1 then .error "not at 1" else .ok []
  arrive _ f o := .ok (max f (o.getD 0))

/-- 2 is a stable map; the solver keeps 1, and is stopped at the first visit, so for every
fuel but none. Only the part of `Monotone` on `Steps.after` fails. -/
theorem oneRefused_stopped :
    Stable oneRefused [(0, 2)] ∧
    solve oneRefused 0 = .outOfFuel ⟨[(0, 1)], [0]⟩ ∧
    (∀ n, solve oneRefused (n + 1) = .stopped (.refused (.instruction 0) "not at 1")) ∧
    ¬ AfterMonotone oneRefused ∧ ArriveMonotone oneRefused := by
  refine ⟨(stable_iff_check _ _).2 (by decide), by decide, fun _ => rfl, ?_, ?_⟩
  · intro h
    obtain ⟨as, he, _⟩ := h 0 1 2 [] (by decide) rfl
    exact absurd he (by simp [oneRefused])
  · intro t g g' o u hle ho h
    simp only [oneRefused, Option.getD_some] at h ⊢
    injection h with h
    refine ⟨_, rfl, ?_⟩
    cases o with
    | none => simp only [Option.getD_none]; omega
    | some f =>
      have := ho f rfl
      simp only [Option.getD_some]
      omega

/-- For neither machine is there any other relation on frames for which it is monotone: by
`runs_not_stopped` there cannot be. -/
theorem no_order (le : Nat → Nat → Prop) :
    ¬ Monotone noGrowth le ∧ ¬ Monotone oneRefused le :=
  ⟨fun h => (solve_below h noGrowth_stopped.1 0).1 _ (noGrowth_stopped.2.1 0),
    fun h => (solve_below h oneRefused_stopped.1 1).1 _ (oneRefused_stopped.2.2.1 0)⟩

/-! ### What `Steps.after` is asked at a smaller frame -/

/-- 1 arrives at instruction 0, which gives what `after` says at its frame. No other
instruction gives an arrival. The larger frame is kept. -/
def fromZero (after : Nat → List (Nat × Nat)) : Steps Nat String where
  entry := .ok [(0, 1)]
  after pc f := .ok (if pc = 0 then after f else [])
  arrive _ f o := .ok (max f (o.getD 0))

/-- Whatever `after` says, `fromZero` satisfies the part of `Monotone` on `Steps.arrive`. -/
theorem fromZero_arrive (after : Nat → List (Nat × Nat)) : ArriveMonotone (fromZero after) := by
  intro t g g' o u hle ho h
  simp only [fromZero, Option.getD_some] at h ⊢
  injection h with h
  refine ⟨_, rfl, ?_⟩
  cases o with
  | none => simp only [Option.getD_none]; omega
  | some f =>
    have := ho f rfl
    simp only [Option.getD_some]
    omega

/-- `AfterMonotone` without its condition on addresses: each arrival at the smaller frame has
a frame below that of some arrival at the larger, wherever the two go. -/
def AfterFrames (S : Steps Nat String) : Prop :=
  ∀ (pc : Nat) (f f' : Nat) (as' : List (Nat × Nat)), f ≤ f' → S.after pc f' = .ok as' →
    ∃ as, S.after pc f = .ok as ∧ ∀ a ∈ as, ∃ a' ∈ as', a.2 ≤ a'.2

/-- `AfterMonotone` without its condition on frames: each arrival at the smaller frame is at
the address of some arrival at the larger, whatever their frames. -/
def AfterAddresses (S : Steps Nat String) : Prop :=
  ∀ (pc : Nat) (f f' : Nat) (as' : List (Nat × Nat)), f ≤ f' → S.after pc f' = .ok as' →
    ∃ as, S.after pc f = .ok as ∧ ∀ a ∈ as, ∃ a' ∈ as', a.1 = a'.1

/-- **Fewer arrivals at a smaller frame are allowed.** 0 leads to 1 only at a frame of 2 or
more. The machine is monotone, and the solver keeps no frame at 1, where the stable map has
one. -/
theorem fewer_allowed (S : Steps Nat String)
    (hS : S = fromZero fun f => if 2 ≤ f then [(1, f)] else []) :
    Monotone S (· ≤ ·) ∧ Stable S [(0, 2), (1, 2)] ∧ solve S 1 = .kept [(0, 1)] := by
  subst hS
  refine ⟨(monotone_iff _).2 ⟨?_, fromZero_arrive _⟩, (stable_iff_check _ _).2 (by decide),
    by decide⟩
  · intro pc f f' as' hle h
    cases h
    refine ⟨_, rfl, fun a ha => ?_⟩
    by_cases hp : pc = 0
    · by_cases hf : 2 ≤ f
      · have hf' : 2 ≤ f' := Nat.le_trans hf hle
        simp only [hp, hf, ite_true] at ha
        cases List.mem_singleton.1 ha
        exact ⟨(1, f'), by simp [hp, hf'], rfl, hle⟩
      · simp [hp, hf] at ha
    · simp [hp] at ha

/-- **An arrival at another address is not.** From 0 and 1, instruction 0 leads to 1, with 1;
from a larger frame, back to 0, with 2. Of `Monotone` only the condition on addresses fails:
the frames of the arrivals grow with the frame, and the part on `Steps.arrive` holds. The
map that keeps 2 at 0 is stable, and what the solver keeps is not below it: it has a frame
at 1. -/
theorem address_needed (S : Steps Nat String)
    (hS : S = fromZero fun f => if f ≤ 1 then [(1, 1)] else [(0, 2)]) :
    ¬ AfterMonotone S ∧ AfterFrames S ∧ ArriveMonotone S ∧
    Stable S [(0, 2)] ∧ solve S 2 = .kept [(1, 1), (0, 1)] ∧
    ¬ Kept.Below (· ≤ ·) [(1, 1), (0, 1)] [(0, 2)] := by
  subst hS
  refine ⟨?_, ?_, fromZero_arrive _, (stable_iff_check _ _).2 (by decide), by decide, ?_⟩
  · intro h
    obtain ⟨as, he, hu⟩ := h 0 1 2 [(0, 2)] (by decide) rfl
    cases he
    obtain ⟨a', ha', e, _⟩ := hu (1, 1) (List.mem_cons_self ..)
    cases List.mem_singleton.1 ha'
    exact absurd e (by decide)
  · intro pc f f' as' hle h
    cases h
    refine ⟨_, rfl, fun a ha => ?_⟩
    by_cases hp : pc = 0
    · by_cases hf : f ≤ 1
      · simp only [hp, hf, ite_true, List.mem_singleton] at ha
        by_cases hf' : f' ≤ 1
        · exact ⟨(1, 1), by simp [hp, hf'], by simp [ha]⟩
        · exact ⟨(0, 2), by simp [hp, hf'], by simp [ha]⟩
      · have hf' : ¬ f' ≤ 1 := by omega
        simp only [hp, hf, ite_true, ite_false, List.mem_singleton] at ha
        exact ⟨(0, 2), by simp [hp, hf'], by simp [ha]⟩
    · simp [hp] at ha
  · intro h
    obtain ⟨_, hf, _⟩ := h 1 1 rfl
    cases hf

/-- **Nor is one with a larger frame.** Instruction 0 leads back to itself, from 1 with 3 and
from any other frame with 2. Of `Monotone` only the condition on frames fails: every arrival
is at 0, and the part on `Steps.arrive` holds. The map that keeps 2 at 0 is stable, and what
the solver keeps is not below it: it keeps 3 there. -/
theorem frame_needed (S : Steps Nat String)
    (hS : S = fromZero fun f => if f = 1 then [(0, 3)] else [(0, 2)]) :
    ¬ AfterMonotone S ∧ AfterAddresses S ∧ ArriveMonotone S ∧
    Stable S [(0, 2)] ∧ solve S 2 = .kept [(0, 3), (0, 1)] ∧
    ¬ Kept.Below (· ≤ ·) [(0, 3), (0, 1)] [(0, 2)] := by
  subst hS
  refine ⟨?_, ?_, fromZero_arrive _, (stable_iff_check _ _).2 (by decide), by decide, ?_⟩
  · intro h
    obtain ⟨as, he, hu⟩ := h 0 1 2 [(0, 2)] (by decide) rfl
    cases he
    obtain ⟨a', ha', _, hle⟩ := hu (0, 3) (List.mem_cons_self ..)
    cases List.mem_singleton.1 ha'
    exact absurd hle (by decide)
  · intro pc f f' as' _ h
    cases h
    refine ⟨_, rfl, fun a ha => ?_⟩
    by_cases hp : pc = 0
    · have h0 : a.1 = 0 := by
        by_cases hf : f = 1 <;> simp [hp, hf] at ha <;> simp [ha]
      by_cases hf' : f' = 1
      · exact ⟨(0, 3), by simp [hp, hf'], h0⟩
      · exact ⟨(0, 2), by simp [hp, hf'], h0⟩
    · simp [hp] at ha
  · intro h
    obtain ⟨_, hf, hle⟩ := h 0 3 rfl
    cases hf
    exact absurd hle (by decide)

/-! ## Where arrivals do not settle -/

/-- 1 arrives at the one instruction. Each arrival at a frame that is kept makes it larger
by one. -/
def counting : Steps Nat String where
  entry := .ok [(0, 1)]
  after _ _ := .ok []
  arrive _ f o :=
    match o with
    | none => .ok f
    | some r => .ok (r + 1)

/-- The solver keeps 1, and the same arrival would now make it 2: what is kept is not
stable, and the checker at the end says so. Of the two parts of `Settles`, `later` holds and
`again` does not. -/
theorem counting_unsettled :
    solve counting 1 = .kept [(0, 1)] ∧ ¬ Stable counting [(0, 1)] ∧
    solveChecked counting 1 = .unsettled [(0, 1)] [.wouldChange .entry 0 1 1 2] ∧
    (∀ t f g r r', counting.arrive t f (some r) = .ok r →
      counting.arrive t g (some r) = .ok r' → counting.arrive t f (some r') = .ok r') ∧
    ¬ ∀ t f o r, counting.arrive t f o = .ok r → counting.arrive t f (some r) = .ok r := by
  refine ⟨by decide, ?_, by decide, ?_, ?_⟩
  · rw [stable_iff_check]
    decide
  · intro t f g r r' h _
    simp [counting] at h
  · intro h
    exact absurd (h 0 1 none 1 rfl) (by simp [counting])

/-- 1 and then 2 arrive at the one instruction. The last frame to arrive is kept. -/
def lastWins : Steps Nat String where
  entry := .ok [(0, 1), (0, 2)]
  after _ _ := .ok []
  arrive _ f _ := .ok f

/-- The solver keeps 2, and the first arrival would now make it 1 again: what is kept is not
stable, and the checker at the end says so. Of the two parts of `Settles`, `again` holds and
`later` does not. -/
theorem lastWins_unsettled :
    solve lastWins 1 = .kept [(0, 2), (0, 1)] ∧ ¬ Stable lastWins [(0, 2), (0, 1)] ∧
    solveChecked lastWins 1 =
      .unsettled [(0, 2), (0, 1)] [.wouldChange .entry 0 1 2 1] ∧
    (∀ t f o r, lastWins.arrive t f o = .ok r → lastWins.arrive t f (some r) = .ok r) ∧
    ¬ ∀ t f g r r', lastWins.arrive t f (some r) = .ok r →
      lastWins.arrive t g (some r) = .ok r' → lastWins.arrive t f (some r') = .ok r' := by
  refine ⟨by decide, ?_, by decide, fun _ _ _ _ h => h, ?_⟩
  · rw [stable_iff_check]
    decide
  · intro h
    exact absurd (h 0 1 2 1 2 rfl rfl) (by simp [lastWins])

/-- The solver with the checker gives every fault, not the first alone. -/
example : solveChecked { lastWins with entry := .ok [(0, 1), (0, 2), (0, 3)] } 1 =
    .unsettled [(0, 3), (0, 2), (0, 1)]
      [.wouldChange .entry 0 1 3 1, .wouldChange .entry 0 2 3 2] := by decide

/-- So neither machine settles; of either part of `Settles` alone, what the solver keeps
need not be stable. -/
theorem neither_settles : ¬ Settles counting ∧ ¬ Settles lastWins :=
  ⟨fun h => counting_unsettled.2.1 (solve_stable h counting_unsettled.1),
    fun h => lastWins_unsettled.2.1 (solve_stable h lastWins_unsettled.1)⟩

/-! ## The visits need not end -/

/-- One instruction, which goes back to itself with a frame larger by one. The larger frame
is kept. -/
def climbing : Steps Nat String where
  entry := .ok [(0, 0)]
  after _ f := .ok [(0, f + 1)]
  arrive _ f o := .ok (max f (o.getD 0))

/-- Its arrivals settle. -/
theorem climbing_settles : Settles climbing where
  again t f o r h := by
    simp only [climbing, Option.getD_some] at h ⊢
    injection h with h
    exact congrArg _ (by omega)
  later t f g r r' h h' := by
    simp only [climbing, Option.getD_some] at h h' ⊢
    injection h with h
    injection h' with h'
    exact congrArg _ (by omega)

/-- They are monotone for the order of the numbers. -/
theorem climbing_monotone : Monotone climbing (· ≤ ·) := by
  refine (monotone_iff _).2 ⟨?_, ?_⟩
  · intro _ f f' _ hle h
    cases h
    refine ⟨_, rfl, fun a ha => ?_⟩
    cases List.mem_singleton.1 ha
    exact ⟨(0, f' + 1), List.mem_singleton.2 rfl, rfl, Nat.succ_le_succ hle⟩
  · intro t g g' o u hle ho h
    simp only [climbing, Option.getD_some] at h ⊢
    injection h with h
    refine ⟨_, rfl, ?_⟩
    cases o with
    | none => simp only [Option.getD_none]; omega
    | some f =>
      have := ho f rfl
      simp only [Option.getD_some]
      omega

/-- A visit of the one instruction leaves it to be visited again, however many there are. -/
theorem climbing_iterate : ∀ (n : Nat) (k : Kept Nat) (f : Nat), k.frame 0 = some f →
    ∃ w, iterate climbing n ⟨k, [0]⟩ = .outOfFuel w
  | 0, _, _, _ => ⟨_, rfl⟩
  | n + 1, k, f, hf => by
    have hm : max (f + 1) f = f + 1 := by omega
    have hv : visit climbing ⟨k, [0]⟩ 0 = .ok ⟨k.set 0 (f + 1), [0]⟩ := by
      simp [visit, hf, climbing, landAll, land, hm]
    obtain ⟨w, hw⟩ := climbing_iterate n (k.set 0 (f + 1)) (f + 1) rfl
    exact ⟨w, by simpa [iterate, hv] using hw⟩

/-- **The solver is out of fuel whatever the fuel,** though its arrivals settle and are
monotone. Neither condition says that following a method ends. -/
theorem climbing_never_ends (n : Nat) : ∃ w, solve climbing n = .outOfFuel w :=
  climbing_iterate n [(0, 0)] 0 rfl

end Codicil.Method.Follow.Examples
