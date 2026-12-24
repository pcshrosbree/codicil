import Codicil.Method.Frame

/-!
# Following a method: the scheme

A judgment on a method gives, for the method and for each instruction, the *arrivals* that
come of it: an address, and the frame with which control arrives there. It also says what
frame to keep where control arrives. This file is about what is done with those answers,
whatever they are: which maps of kept frames are left as they are, how such a map is
checked, and how one is looked for.

**It carries no reading of the standard.** It is written over three functions that it takes
as given (`Steps`), and over any type of frames. It does not say what the arrivals of an
instruction are or what frame is kept.

**What the scheme fixes.** These are choices of the scheme. Whether the standard's algorithm
makes them is a question of reading, answered where the scheme is used and not here.

* Following begins with nothing kept, and the arrivals of the entry land like any others.
  Letting them land is not a visit.
* The first arrival at an address is given to `Steps.arrive` with no frame kept; a later one
  with the frame kept there.
* When the frame kept at an address changes, that address is put among those to visit. An
  arrival that leaves the frame as it is puts nothing there.
* The arrivals of one origin land in the order in which the origin gives them.
* In following a method, the first answer that is refused stops everything, and nothing is
  said of what lies beyond it. The checker of a map does not stop: it reports every fault.
* A map is stable only if every address with a frame in it is as it should be, whether or
  not control can reach that address from the entry.
* An address that is waiting to be visited is not put among those to visit a second time.
  A visit takes its address off wholly, and does so before its arrivals land, so that an
  instruction whose arrival changes its own frame waits again. The solver takes the address
  that has waited longest; `Runs` takes any.

**What a use of the scheme has to keep apart.** `E` is whatever is said when there is no
answer. A use may have an answer that is neither yes nor no: the rule of an instruction
takes decisions of judgments on types, and the search for them can end without one. A stop
or a fault that carries such an answer is not a rejection, and the use must not report it as
one. The checker of a map does not ask `Steps.arrive` about an arrival at an address with no
frame kept: it reports that no frame is kept, and not what that answer would have been.

* `Steps`: the three functions.
* `Kept`: at most one frame for each address.
* `Stable`: a map of kept frames that every arrival leaves as it is; `Faulty` says what is
  wrong with a map that is not, and `check` computes it.
* `RunsBy`, `Runs`: following the method, one visit at a time, as a relation.
* `solve`: the same as a function, with a bound on the number of visits.

The theorems: `check` and `Faulty` agree; the solver is the relation taken in order; more
visits change no answer other than "out of fuel"; what the solver keeps is stable when
arrivals settle (`Settles`), and the solver that ends with `check` needs no such condition;
and where arrivals are monotone (`Monotone`) the solver is not stopped on a method for which
some stable map exists, and keeps frames below that map. Neither condition is claimed of the
standard here. Neither makes following end: `Codicil/Method/Follow/Ends.lean` has the condition
under which it does.
-/

namespace Codicil.Method

variable {Fr E : Type}

/-! ## What is given -/

/-- Where a list of arrivals comes from: the method's entry, or the instruction at an
address. -/
inductive Origin where
  | entry
  | instruction (pc : Nat)
  deriving DecidableEq, Repr

/-- The three answers that following a method is made of. `Fr` is the type of frames, and
`E` the type of what is said when there is no answer. -/
structure Steps (Fr E : Type) where
  /-- The arrivals with which the method begins. -/
  entry : Except E (List (Nat × Fr))
  /-- The arrivals that come of the instruction at an address, at the frame kept for it. -/
  after : Nat → Fr → Except E (List (Nat × Fr))
  /-- The frame to keep at an address at which control arrives with a frame, given the
  frame already kept there, if there is one. -/
  arrive : Nat → Fr → Option Fr → Except E Fr

/-- The frames kept: for an address, the frame of the first pair with that address. -/
abbrev Kept (Fr : Type) := List (Nat × Fr)

/-- The frame kept at an address, if there is one. -/
def Kept.frame (k : Kept Fr) (pc : Nat) : Option Fr := List.lookup pc k

/-- Keep a frame at an address, in place of the one kept there. -/
def Kept.set (k : Kept Fr) (pc : Nat) (f : Fr) : Kept Fr := (pc, f) :: k

/-- The addresses of the pairs, in order. An address can occur more than once. -/
def Kept.addresses (k : Kept Fr) : List Nat := k.map (·.1)

/-! ## Maps that are left as they are -/

/-- The arrival finds a frame kept at its address, and leaves that frame as it is. -/
def Lands (S : Steps Fr E) (k : Kept Fr) (a : Nat × Fr) : Prop :=
  ∃ f, k.frame a.1 = some f ∧ S.arrive a.1 a.2 (some f) = .ok f

/-- What an origin gives, for the frames kept: the entry gives what `Steps.entry` says, and
an instruction what `Steps.after` says at the frame kept for it. An instruction with no
frame kept gives nothing. -/
def Gives (S : Steps Fr E) (k : Kept Fr) : Origin → Except E (List (Nat × Fr)) → Prop
  | .entry, r => S.entry = r
  | .instruction pc, r => ∃ f, k.frame pc = some f ∧ S.after pc f = r

/-- **A stable map.** The entry gives arrivals, each instruction with a frame kept gives
arrivals at that frame, and every one of those arrivals lands. -/
def Stable (S : Steps Fr E) (k : Kept Fr) : Prop :=
  (∃ as, S.entry = .ok as ∧ ∀ a ∈ as, Lands S k a) ∧
  ∀ pc f, k.frame pc = some f → ∃ as, S.after pc f = .ok as ∧ ∀ a ∈ as, Lands S k a

/-- One thing wrong with a map of kept frames. -/
inductive Fault (Fr E : Type) where
  /-- The origin is refused: it gives no list of arrivals, not even an empty one. -/
  | refused (origin : Origin) (why : E)
  /-- An arrival finds no frame kept at its address. -/
  | noFrame (origin : Origin) (target : Nat) (arriving : Fr)
  /-- An arrival cannot be combined with the frame kept at its address. -/
  | arrivalRefused (origin : Origin) (target : Nat) (arriving kept : Fr) (why : E)
  /-- An arrival would replace the frame kept at its address with another. -/
  | wouldChange (origin : Origin) (target : Nat) (arriving kept to : Fr)
  deriving DecidableEq, Repr

/-- `Faulty S k x`: `x` is wrong with the map `k`. -/
inductive Faulty (S : Steps Fr E) (k : Kept Fr) : Fault Fr E → Prop where
  | refused {o : Origin} {e : E} :
      Gives S k o (.error e) → Faulty S k (.refused o e)
  | noFrame {o : Origin} {as : List (Nat × Fr)} {a : Nat × Fr} :
      Gives S k o (.ok as) → a ∈ as → k.frame a.1 = none → Faulty S k (.noFrame o a.1 a.2)
  | arrivalRefused {o : Origin} {as : List (Nat × Fr)} {a : Nat × Fr} {f : Fr} {e : E} :
      Gives S k o (.ok as) → a ∈ as → k.frame a.1 = some f →
      S.arrive a.1 a.2 (some f) = .error e → Faulty S k (.arrivalRefused o a.1 a.2 f e)
  | wouldChange {o : Origin} {as : List (Nat × Fr)} {a : Nat × Fr} {f r : Fr} :
      Gives S k o (.ok as) → a ∈ as → k.frame a.1 = some f →
      S.arrive a.1 a.2 (some f) = .ok r → r ≠ f → Faulty S k (.wouldChange o a.1 a.2 f r)

section Check
variable [DecidableEq Fr]

/-- What is wrong with one arrival. -/
def checkArrival (S : Steps Fr E) (k : Kept Fr) (o : Origin) (a : Nat × Fr) :
    List (Fault Fr E) :=
  match k.frame a.1 with
  | none => [.noFrame o a.1 a.2]
  | some f =>
    match S.arrive a.1 a.2 (some f) with
    | .error e => [.arrivalRefused o a.1 a.2 f e]
    | .ok r => if r = f then [] else [.wouldChange o a.1 a.2 f r]

/-- What is wrong with what one origin gives. -/
def checkFrom (S : Steps Fr E) (k : Kept Fr) (o : Origin) :
    Except E (List (Nat × Fr)) → List (Fault Fr E)
  | .error e => [.refused o e]
  | .ok as => as.flatMap (checkArrival S k o)

/-- **The checker of a map.** Everything wrong with it: at the entry, then at each address
with a frame kept. An address that occurs twice in the map is checked twice. -/
def check (S : Steps Fr E) (k : Kept Fr) : List (Fault Fr E) :=
  checkFrom S k .entry S.entry ++
    k.addresses.flatMap fun pc =>
      match k.frame pc with
      | none => []
      | some f => checkFrom S k (.instruction pc) (S.after pc f)

omit [DecidableEq Fr] in
/-- The frame kept at an address after one is kept at `pc`: the new one at `pc`, and what
was there everywhere else. -/
theorem Kept.frame_set (k : Kept Fr) (pc q : Nat) (f : Fr) :
    (k.set pc f).frame q = if q = pc then some f else k.frame q := by
  unfold Kept.frame Kept.set
  rw [List.lookup_cons]
  by_cases h : q = pc
  · simp [h]
  · have hb : (q == pc) = false := by simpa using h
    simp [h, hb]

omit [DecidableEq Fr] in
/-- An address with a frame kept is among the addresses. -/
theorem Kept.mem_addresses {k : Kept Fr} {pc : Nat} {f : Fr} (h : k.frame pc = some f) :
    pc ∈ k.addresses := by
  induction k with
  | nil => simp [Kept.frame] at h
  | cons a k ih =>
    unfold Kept.frame at h
    rw [List.lookup_cons] at h
    by_cases e : pc = a.1
    · simp [Kept.addresses, e]
    · have hb : (pc == a.1) = false := by simpa using e
      rw [hb] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- What the checker says of an arrival from an origin is wrong with the map. -/
theorem faulty_of_checkArrival {S : Steps Fr E} {k : Kept Fr} {o : Origin}
    {as : List (Nat × Fr)} {a : Nat × Fr} {x : Fault Fr E} (g : Gives S k o (.ok as))
    (ha : a ∈ as) (h : x ∈ checkArrival S k o a) : Faulty S k x := by
  unfold checkArrival at h
  split at h
  · rename_i hf
    cases List.mem_singleton.1 h
    exact .noFrame g ha hf
  · rename_i f hf
    split at h
    · rename_i e he
      cases List.mem_singleton.1 h
      exact .arrivalRefused g ha hf he
    · rename_i r hr
      split at h
      · cases h
      · rename_i hne
        cases List.mem_singleton.1 h
        exact .wouldChange g ha hf hr hne

/-- What the checker says of what an origin gives is wrong with the map. -/
theorem faulty_of_checkFrom {S : Steps Fr E} {k : Kept Fr} {o : Origin}
    {r : Except E (List (Nat × Fr))} {x : Fault Fr E} (g : Gives S k o r)
    (h : x ∈ checkFrom S k o r) : Faulty S k x := by
  cases r with
  | error e =>
    cases List.mem_singleton.1 h
    exact .refused g
  | ok as =>
    obtain ⟨a, ha, hx⟩ := List.mem_flatMap.1 h
    exact faulty_of_checkArrival g ha hx

/-- Whatever is wrong with the map, the checker says of what some origin gives. -/
theorem checkFrom_of_faulty {S : Steps Fr E} {k : Kept Fr} {x : Fault Fr E}
    (h : Faulty S k x) : ∃ o r, Gives S k o r ∧ x ∈ checkFrom S k o r := by
  cases h with
  | refused g => exact ⟨_, _, g, List.mem_singleton.2 rfl⟩
  | noFrame g ha hf =>
    exact ⟨_, _, g, List.mem_flatMap.2 ⟨_, ha, by simp [checkArrival, hf]⟩⟩
  | arrivalRefused g ha hf he =>
    exact ⟨_, _, g, List.mem_flatMap.2 ⟨_, ha, by simp [checkArrival, hf, he]⟩⟩
  | wouldChange g ha hf hr hne =>
    exact ⟨_, _, g, List.mem_flatMap.2 ⟨_, ha, by simp [checkArrival, hf, hr, hne]⟩⟩

/-- The checker says of the map what it says of what each origin gives. -/
theorem check_mem_from {S : Steps Fr E} {k : Kept Fr} {x : Fault Fr E} :
    x ∈ check S k ↔ ∃ o r, Gives S k o r ∧ x ∈ checkFrom S k o r := by
  unfold check
  rw [List.mem_append, List.mem_flatMap]
  constructor
  · rintro (h | ⟨pc, -, h⟩)
    · exact ⟨.entry, _, rfl, h⟩
    · split at h
      · cases h
      · rename_i f hf
        exact ⟨.instruction pc, _, ⟨f, hf, rfl⟩, h⟩
  · rintro ⟨o, r, g, h⟩
    cases o with
    | entry =>
      cases g
      exact .inl h
    | instruction pc =>
      obtain ⟨f, hf, e⟩ := g
      cases e
      exact .inr ⟨pc, Kept.mem_addresses hf, by simpa [hf] using h⟩

/-- **Agreement on what is wrong.** The checker reports a fault exactly when the map has
it. -/
theorem check_mem (S : Steps Fr E) (k : Kept Fr) (x : Fault Fr E) :
    x ∈ check S k ↔ Faulty S k x := by
  rw [check_mem_from]
  exact ⟨fun ⟨_, _, g, h⟩ => faulty_of_checkFrom g h, checkFrom_of_faulty⟩

end Check

/-- A map is stable exactly when every origin that gives an answer gives arrivals, and all
of them land. -/
theorem stable_iff_gives {S : Steps Fr E} {k : Kept Fr} :
    Stable S k ↔ ∀ o r, Gives S k o r → ∃ as, r = .ok as ∧ ∀ a ∈ as, Lands S k a := by
  constructor
  · rintro ⟨he, hi⟩ o r g
    cases o with
    | entry =>
      cases g
      exact he
    | instruction pc =>
      obtain ⟨f, hf, e⟩ := g
      cases e
      exact hi pc f hf
  · intro h
    exact ⟨h .entry _ rfl, fun pc f hf => h (.instruction pc) _ ⟨f, hf, rfl⟩⟩

/-- A map is stable exactly when nothing is wrong with it. -/
theorem stable_iff_no_fault (S : Steps Fr E) (k : Kept Fr) :
    Stable S k ↔ ∀ x, ¬ Faulty S k x := by
  rw [stable_iff_gives]
  constructor
  · intro h x hx
    cases hx with
    | refused g =>
      obtain ⟨as, e, _⟩ := h _ _ g
      cases e
    | noFrame g ha hf =>
      obtain ⟨as, e, hl⟩ := h _ _ g
      cases e
      obtain ⟨f, hf', _⟩ := hl _ ha
      rw [hf] at hf'
      cases hf'
    | arrivalRefused g ha hf he =>
      obtain ⟨as, e, hl⟩ := h _ _ g
      cases e
      obtain ⟨f, hf', hr⟩ := hl _ ha
      rw [hf] at hf'
      cases hf'
      rw [he] at hr
      cases hr
    | wouldChange g ha hf he hne =>
      obtain ⟨as, e, hl⟩ := h _ _ g
      cases e
      obtain ⟨f, hf', hr⟩ := hl _ ha
      rw [hf] at hf'
      cases hf'
      rw [he] at hr
      cases hr
      exact hne rfl
  · intro h o r g
    cases r with
    | error e => exact absurd (.refused g) (h _)
    | ok as =>
      refine ⟨as, rfl, fun a ha => ?_⟩
      cases hf : k.frame a.1 with
      | none => exact absurd (.noFrame g ha hf) (h _)
      | some f =>
        cases hr : S.arrive a.1 a.2 (some f) with
        | error e => exact absurd (.arrivalRefused g ha hf hr) (h _)
        | ok r =>
          by_cases e : r = f
          · cases e
            exact ⟨_, hf, hr⟩
          · exact absurd (.wouldChange g ha hf hr e) (h _)

/-- **Agreement on stable maps.** A map is stable exactly when the checker reports
nothing. -/
theorem stable_iff_check [DecidableEq Fr] (S : Steps Fr E) (k : Kept Fr) :
    Stable S k ↔ check S k = [] := by
  rw [stable_iff_no_fault, List.eq_nil_iff_forall_not_mem]
  exact forall_congr' fun x => not_congr (check_mem S k x).symm

/-! ## Following the method -/

/-- The frames kept so far, and the addresses still to visit. -/
structure Work (Fr : Type) where
  kept : Kept Fr
  todo : List Nat
  deriving DecidableEq, Repr

/-- Why following the method stops before it is done. -/
inductive Stop (Fr E : Type) where
  /-- The origin is refused: it gives no list of arrivals, not even an empty one. -/
  | refused (origin : Origin) (why : E)
  /-- An arrival cannot be combined with what is kept at its address. -/
  | arrivalRefused (origin : Origin) (target : Nat) (arriving : Fr) (kept : Option Fr) (why : E)
  deriving DecidableEq, Repr

section Run
variable [DecidableEq Fr]

/-- Let one arrival land. The frame to keep is asked of `Steps.arrive`. If it is the frame
already kept, nothing changes. If not, it is kept, and the address is put among those still
to visit, at the end, unless it is there already. -/
def land (S : Steps Fr E) (o : Origin) (w : Work Fr) (a : Nat × Fr) :
    Except (Stop Fr E) (Work Fr) :=
  match S.arrive a.1 a.2 (w.kept.frame a.1) with
  | .error e => .error (.arrivalRefused o a.1 a.2 (w.kept.frame a.1) e)
  | .ok r =>
    if w.kept.frame a.1 = some r then .ok w
    else .ok ⟨w.kept.set a.1 r, if a.1 ∈ w.todo then w.todo else w.todo ++ [a.1]⟩

/-- Let the arrivals of one origin land, in order, stopping at the first that cannot. -/
def landAll (S : Steps Fr E) (o : Origin) : Work Fr → List (Nat × Fr) → Except (Stop Fr E) (Work Fr)
  | w, [] => .ok w
  | w, a :: as =>
    match land S o w a with
    | .error s => .error s
    | .ok w' => landAll S o w' as

/-- The beginning: nothing kept, and the arrivals of the entry landed. -/
def start (S : Steps Fr E) : Except (Stop Fr E) (Work Fr) :=
  match S.entry with
  | .error e => .error (.refused .entry e)
  | .ok as => landAll S .entry ⟨[], []⟩ as

/-- One visit: take the address from those still to visit, ask what comes of its
instruction at the frame kept for it, and let the arrivals land. An address with no frame
kept is only taken off. -/
def visit (S : Steps Fr E) (w : Work Fr) (pc : Nat) : Except (Stop Fr E) (Work Fr) :=
  match w.kept.frame pc with
  | none => .ok ⟨w.kept, w.todo.filter (· != pc)⟩
  | some f =>
    match S.after pc f with
    | .error e => .error (.refused (.instruction pc) e)
    | .ok as => landAll S (.instruction pc) ⟨w.kept, w.todo.filter (· != pc)⟩ as

/-- A way of taking the next address from those still to visit. -/
abbrev Choice := List Nat → Nat → Prop

/-- Any of them. -/
def anyOrder : Choice := fun todo pc => pc ∈ todo

/-- The first of them. -/
def inOrder : Choice := fun todo pc => todo.head? = some pc

/-- `Reaches S pick w w'`: from `w`, some number of visits, each at an address that `pick`
allows, none of them stopped, lead to `w'`. -/
inductive Reaches (S : Steps Fr E) (pick : Choice) : Work Fr → Work Fr → Prop where
  | here (w : Work Fr) : Reaches S pick w w
  | visit {w w' w'' : Work Fr} {pc : Nat} :
      pick w.todo pc → visit S w pc = .ok w' → Reaches S pick w' w'' → Reaches S pick w w''

/-- How following a method ends, when it ends: with the frames kept, or stopped. -/
inductive Outcome (Fr E : Type) where
  | kept (k : Kept Fr)
  | stopped (s : Stop Fr E)
  deriving DecidableEq, Repr

/-- **Following the method, as a relation.** `RunsBy S pick o`: taking addresses as `pick`
allows, following the method can end with `o`. It ends with the frames kept when no address
is left to visit, and it ends stopped at the first answer that is refused. -/
inductive RunsBy (S : Steps Fr E) (pick : Choice) : Outcome Fr E → Prop where
  | refusedAtEntry {s : Stop Fr E} :
      start S = .error s → RunsBy S pick (.stopped s)
  | done {w₀ w : Work Fr} :
      start S = .ok w₀ → Reaches S pick w₀ w → w.todo = [] → RunsBy S pick (.kept w.kept)
  | stopped {w₀ w : Work Fr} {pc : Nat} {s : Stop Fr E} :
      start S = .ok w₀ → Reaches S pick w₀ w → pick w.todo pc → visit S w pc = .error s →
      RunsBy S pick (.stopped s)

/-- Following the method with the addresses taken in any order. -/
abbrev Runs (S : Steps Fr E) : Outcome Fr E → Prop := RunsBy S anyOrder

/-- An answer of the solver. -/
inductive Answer (Fr E : Type) where
  | kept (k : Kept Fr)
  | stopped (s : Stop Fr E)
  /-- The bound on the number of visits was reached, with this much done. -/
  | outOfFuel (w : Work Fr)
  deriving DecidableEq, Repr

/-- An outcome, as an answer. -/
def Outcome.answer : Outcome Fr E → Answer Fr E
  | .kept k => .kept k
  | .stopped s => .stopped s

/-- Visits, the first address each time, at most `fuel` of them. -/
def iterate (S : Steps Fr E) : Nat → Work Fr → Answer Fr E
  | 0, w =>
    match w.todo with
    | [] => .kept w.kept
    | _ :: _ => .outOfFuel w
  | fuel + 1, w =>
    match w.todo with
    | [] => .kept w.kept
    | pc :: _ =>
      match visit S w pc with
      | .error s => .stopped s
      | .ok w' => iterate S fuel w'

/-- **The solver.** Follow the method, taking the first address each time, for at most
`fuel` visits. -/
def solve (S : Steps Fr E) (fuel : Nat) : Answer Fr E :=
  match start S with
  | .error s => .stopped s
  | .ok w => iterate S fuel w

/-- With more fuel, visits that end end the same. -/
theorem iterate_fuel {S : Steps Fr E} {o : Outcome Fr E} :
    ∀ {n m : Nat} {w : Work Fr}, iterate S n w = o.answer → n ≤ m → iterate S m w = o.answer
  | 0, m, w, h, _ => by
    unfold iterate at h
    split at h
    · rename_i e
      cases m <;> (unfold iterate; simpa [e] using h)
    · cases o <;> cases h
  | n + 1, 0, _, _, hnm => absurd hnm (Nat.not_succ_le_zero n)
  | n + 1, m + 1, w, h, hnm => by
    unfold iterate at h ⊢
    split at h
    · exact h
    · split at h
      · exact h
      · exact iterate_fuel h (Nat.le_of_succ_le_succ hnm)

/-- **More fuel changes no answer** other than "out of fuel". -/
theorem solve_fuel {S : Steps Fr E} {n m : Nat} {o : Outcome Fr E}
    (h : solve S n = o.answer) (hnm : n ≤ m) : solve S m = o.answer := by
  unfold solve at h ⊢
  split at h
  · exact h
  · exact iterate_fuel h hnm

/-- `EndsBy S pick w o`: from `w`, visits at addresses that `pick` allows can end with `o`.
It is `RunsBy` without the beginning. -/
def EndsBy (S : Steps Fr E) (pick : Choice) (w : Work Fr) (o : Outcome Fr E) : Prop :=
  ∃ w', Reaches S pick w w' ∧
    ((w'.todo = [] ∧ o = .kept w'.kept) ∨
      ∃ pc s, pick w'.todo pc ∧ visit S w' pc = .error s ∧ o = .stopped s)

/-- Following the method is the beginning, and then visits that end. -/
theorem runsBy_iff {S : Steps Fr E} {pick : Choice} {o : Outcome Fr E} :
    RunsBy S pick o ↔
      (∃ s, start S = .error s ∧ o = .stopped s) ∨ ∃ w, start S = .ok w ∧ EndsBy S pick w o := by
  constructor
  · intro h
    cases h with
    | refusedAtEntry h => exact .inl ⟨_, h, rfl⟩
    | done h r e => exact .inr ⟨_, h, _, r, .inl ⟨e, rfl⟩⟩
    | stopped h r p v => exact .inr ⟨_, h, _, r, .inr ⟨_, _, p, v, rfl⟩⟩
  · rintro (⟨s, h, rfl⟩ | ⟨w, h, w', r, ⟨e, rfl⟩ | ⟨pc, s, p, v, rfl⟩⟩)
    · exact .refusedAtEntry h
    · exact .done h r e
    · exact .stopped h r p v

/-- Visits that end within some fuel are visits taken in order. -/
theorem endsBy_of_iterate {S : Steps Fr E} {o : Outcome Fr E} :
    ∀ {n : Nat} {w : Work Fr}, iterate S n w = o.answer → EndsBy S inOrder w o
  | 0, w, h => by
    unfold iterate at h
    split at h
    · rename_i e
      cases o <;> cases h
      exact ⟨w, .here w, .inl ⟨e, rfl⟩⟩
    · cases o <;> cases h
  | n + 1, w, h => by
    unfold iterate at h
    split at h
    · rename_i e
      cases o <;> cases h
      exact ⟨w, .here w, .inl ⟨e, rfl⟩⟩
    · rename_i pc rest e
      have p : inOrder w.todo pc := by simp [inOrder, e]
      split at h
      · rename_i s v
        cases o <;> cases h
        exact ⟨w, .here w, .inr ⟨pc, s, p, v, rfl⟩⟩
      · rename_i w' v
        obtain ⟨w'', r, t⟩ := endsBy_of_iterate h
        exact ⟨w'', .visit p v r, t⟩

/-- Visits taken in order that end, end within some fuel. -/
theorem iterate_of_reaches {S : Steps Fr E} {o : Outcome Fr E} {w w' : Work Fr}
    (r : Reaches S inOrder w w') (h : ∃ n, iterate S n w' = o.answer) :
    ∃ n, iterate S n w = o.answer := by
  induction r with
  | here => exact h
  | @visit w w₁ w₂ pc p v _ ih =>
    obtain ⟨n, hn⟩ := ih h
    refine ⟨n + 1, ?_⟩
    cases e : w.todo with
    | nil => simp [inOrder, e] at p
    | cons q rest =>
      have : q = pc := by simpa [inOrder, e] using p
      subst this
      simpa [iterate, e, v] using hn

/-- Visits end within some fuel exactly when they end, taken in order. -/
theorem iterate_iff_endsBy {S : Steps Fr E} {o : Outcome Fr E} {w : Work Fr} :
    (∃ n, iterate S n w = o.answer) ↔ EndsBy S inOrder w o := by
  constructor
  · rintro ⟨n, h⟩
    exact endsBy_of_iterate h
  · rintro ⟨w', r, ⟨e, rfl⟩ | ⟨pc, s, p, v, rfl⟩⟩
    · exact iterate_of_reaches r ⟨0, by simp [iterate, e, Outcome.answer]⟩
    · refine iterate_of_reaches r ⟨1, ?_⟩
      cases e : w'.todo with
      | nil => simp [inOrder, e] at p
      | cons q rest =>
        have : q = pc := by simpa [inOrder, e] using p
        subst this
        simp [iterate, e, v, Outcome.answer]

/-- **The solver is the relation, with the addresses taken in order.** -/
theorem solve_iff_runs (S : Steps Fr E) (o : Outcome Fr E) :
    (∃ n, solve S n = o.answer) ↔ RunsBy S inOrder o := by
  rw [runsBy_iff]
  unfold solve
  cases h : start S with
  | error s =>
    constructor
    · rintro ⟨_, e⟩
      cases o <;> cases e
      exact .inl ⟨s, rfl, rfl⟩
    · rintro (⟨s', e, rfl⟩ | ⟨w, e, _⟩)
      · cases e
        exact ⟨0, rfl⟩
      · cases e
  | ok w =>
    constructor
    · intro e
      exact .inr ⟨w, rfl, iterate_iff_endsBy.1 e⟩
    · rintro (⟨s', e, _⟩ | ⟨w', e, t⟩)
      · cases e
      · cases e
        exact iterate_iff_endsBy.2 t

/-- The first of the addresses is one of them. -/
theorem anyOrder_of_inOrder {todo : List Nat} {pc : Nat} (h : inOrder todo pc) :
    anyOrder todo pc :=
  List.mem_of_head? h

/-- Visits taken in order are visits. -/
theorem reaches_of_inOrder {S : Steps Fr E} {w w' : Work Fr} (h : Reaches S inOrder w w') :
    Reaches S anyOrder w w' := by
  induction h with
  | here w => exact .here w
  | visit p v _ ih => exact .visit (anyOrder_of_inOrder p) v ih

/-- Taking the addresses in order is one of the ways of taking them. -/
theorem runs_of_inOrder {S : Steps Fr E} {o : Outcome Fr E} (h : RunsBy S inOrder o) :
    Runs S o := by
  cases h with
  | refusedAtEntry h => exact .refusedAtEntry h
  | done h r e => exact .done h (reaches_of_inOrder r) e
  | stopped h r p v => exact .stopped h (reaches_of_inOrder r) (anyOrder_of_inOrder p) v

omit [DecidableEq Fr] in
/-- An answer is the answer of one outcome at most. -/
theorem Outcome.answer_inj {o o' : Outcome Fr E} (h : o.answer = o'.answer) : o = o' := by
  cases o <;> cases o' <;> cases h <;> rfl

/-- Taken in order, following the method ends in one way at most. -/
theorem inOrder_unique {S : Steps Fr E} {o o' : Outcome Fr E}
    (h : RunsBy S inOrder o) (h' : RunsBy S inOrder o') : o = o' := by
  obtain ⟨n, hn⟩ := (solve_iff_runs S o).2 h
  obtain ⟨m, hm⟩ := (solve_iff_runs S o').2 h'
  have a := solve_fuel hn (Nat.le_max_left n m)
  have b := solve_fuel hm (Nat.le_max_right n m)
  exact Outcome.answer_inj (a.symm.trans b)

/-! ## When what the solver keeps is stable -/

/-- Arrivals settle: what an arrival leaves kept, the same arrival then leaves as it is;
and an arrival that leaves a frame as it is also leaves as it is whatever another arrival
makes of that frame. -/
structure Settles (S : Steps Fr E) : Prop where
  again : ∀ (t : Nat) (f : Fr) (o : Option Fr) (r : Fr),
    S.arrive t f o = .ok r → S.arrive t f (some r) = .ok r
  later : ∀ (t : Nat) (f g r r' : Fr),
    S.arrive t f (some r) = .ok r → S.arrive t g (some r) = .ok r' →
    S.arrive t f (some r') = .ok r'

/-- What it is for one arrival to land: `Steps.arrive` gives a frame, which either is the
one kept already, and nothing changes, or is kept, and the address is to be visited. -/
theorem land_ok {S : Steps Fr E} {o : Origin} {w w' : Work Fr} {a : Nat × Fr}
    (h : land S o w a = .ok w') :
    ∃ r, S.arrive a.1 a.2 (w.kept.frame a.1) = .ok r ∧
      ((w.kept.frame a.1 = some r ∧ w' = w) ∨
        (w'.kept = w.kept.set a.1 r ∧ a.1 ∈ w'.todo ∧ ∀ pc ∈ w.todo, pc ∈ w'.todo)) := by
  unfold land at h
  split at h
  · cases h
  · rename_i r hr
    refine ⟨r, hr, ?_⟩
    split at h
    · rename_i hf
      cases h
      exact .inl ⟨hf, rfl⟩
    · cases h
      refine .inr ⟨rfl, ?_, ?_⟩
      · dsimp only
        split
        · assumption
        · simp
      · intro pc hpc
        dsimp only
        split
        · exact hpc
        · exact List.mem_append_left _ hpc

/-- `Grows S w w'`: from `w` to `w'`, what landed still lands; and an address that is not to
be visited in `w'` was not to be visited in `w`, and keeps the frame it had. -/
structure Grows (S : Steps Fr E) (w w' : Work Fr) : Prop where
  lands : ∀ a, Lands S w.kept a → Lands S w'.kept a
  same : ∀ pc, pc ∉ w'.todo → pc ∉ w.todo ∧ w'.kept.frame pc = w.kept.frame pc

/-- Where arrivals settle, an arrival that is let land then lands, and the rest is as
`Grows` says. -/
theorem land_grows {S : Steps Fr E} (h : Settles S) {o : Origin} {w w' : Work Fr}
    {a : Nat × Fr} (hl : land S o w a = .ok w') : Grows S w w' ∧ Lands S w'.kept a := by
  obtain ⟨r, hr, ⟨hf, rfl⟩ | ⟨hk, ht, hs⟩⟩ := land_ok hl
  · exact ⟨⟨fun _ x => x, fun _ x => ⟨x, rfl⟩⟩, r, hf, hf ▸ hr⟩
  · refine ⟨⟨?_, ?_⟩, r, by simp [hk, Kept.frame_set], h.again _ _ _ _ hr⟩
    · rintro b ⟨f, hf, hb⟩
      by_cases e : b.1 = a.1
      · refine ⟨r, by simp [hk, Kept.frame_set, e], ?_⟩
        rw [← e, hf] at hr
        exact h.later _ _ _ _ _ hb hr
      · exact ⟨f, by simp [hk, Kept.frame_set, e, hf], hb⟩
    · intro pc hpc
      have e : pc ≠ a.1 := fun e => hpc (e ▸ ht)
      exact ⟨fun x => hpc (hs pc x), by simp [hk, Kept.frame_set, e]⟩

/-- Where arrivals settle, the arrivals that are let land then all land, and the rest is as
`Grows` says. -/
theorem landAll_grows {S : Steps Fr E} (h : Settles S) {o : Origin} {as : List (Nat × Fr)} :
    ∀ {w w' : Work Fr}, landAll S o w as = .ok w' →
      Grows S w w' ∧ ∀ a ∈ as, Lands S w'.kept a := by
  induction as with
  | nil =>
    intro w w' hl
    cases hl
    exact ⟨⟨fun _ x => x, fun _ x => ⟨x, rfl⟩⟩, fun _ x => nomatch x⟩
  | cons a as ih =>
    intro w w' hl
    unfold landAll at hl
    split at hl
    · cases hl
    · rename_i w₁ h₁
      obtain ⟨g₁, l₁⟩ := land_grows h h₁
      obtain ⟨g₂, l₂⟩ := ih hl
      refine ⟨⟨fun b hb => g₂.lands b (g₁.lands b hb), fun pc hpc => ?_⟩, ?_⟩
      · obtain ⟨n₁, e₁⟩ := g₂.same pc hpc
        obtain ⟨n₂, e₂⟩ := g₁.same pc n₁
        exact ⟨n₂, e₁.trans e₂⟩
      · intro b hb
        cases hb with
        | head => exact g₂.lands a l₁
        | tail _ hb => exact l₂ b hb

/-- `StableBut S w`: the frames kept are a stable map, but for what may come of the
addresses still to visit. -/
def StableBut (S : Steps Fr E) (w : Work Fr) : Prop :=
  (∃ as, S.entry = .ok as ∧ ∀ a ∈ as, Lands S w.kept a) ∧
  ∀ pc f, w.kept.frame pc = some f → pc ∉ w.todo →
    ∃ as, S.after pc f = .ok as ∧ ∀ a ∈ as, Lands S w.kept a

/-- The beginning is stable but for the addresses still to visit. -/
theorem start_stableBut {S : Steps Fr E} (h : Settles S) {w : Work Fr}
    (hs : start S = .ok w) : StableBut S w := by
  unfold start at hs
  split at hs
  · cases hs
  · rename_i as he
    obtain ⟨g, l⟩ := landAll_grows h hs
    refine ⟨⟨as, he, l⟩, fun pc f hf hpc => ?_⟩
    rw [(g.same pc hpc).2] at hf
    cases hf

/-- A visit leaves what is kept stable but for the addresses still to visit. -/
theorem visit_stableBut {S : Steps Fr E} (h : Settles S) {w w' : Work Fr} {pc : Nat}
    (hw : StableBut S w) (hv : visit S w pc = .ok w') : StableBut S w' := by
  obtain ⟨⟨as, he, hl⟩, hi⟩ := hw
  unfold visit at hv
  split at hv
  · rename_i hn
    cases hv
    refine ⟨⟨as, he, hl⟩, fun q f hf hq => hi q f hf fun hm => hq ?_⟩
    have hne : q ≠ pc := by
      rintro rfl
      rw [hn] at hf
      cases hf
    simp [hm, hne]
  · rename_i f hf
    split at hv
    · cases hv
    · rename_i bs hb
      obtain ⟨g, l⟩ := landAll_grows h hv
      refine ⟨⟨as, he, fun a ha => g.lands a (hl a ha)⟩, fun q f' hf' hq => ?_⟩
      obtain ⟨hn, e⟩ := g.same q hq
      rw [e] at hf'
      by_cases hqp : q = pc
      · subst hqp
        rw [hf] at hf'
        cases hf'
        exact ⟨bs, hb, l⟩
      · obtain ⟨cs, hc, lc⟩ := hi q f' hf' fun hm => hn (by simp [hm, hqp])
        exact ⟨cs, hc, fun a ha => g.lands a (lc a ha)⟩

/-- What holds of a `Work`, and still holds after any visit, holds of every `Work` that
visits lead to. -/
theorem reaches_keeps {S : Steps Fr E} {pick : Choice} {P : Work Fr → Prop}
    (step : ∀ w w' pc, P w → visit S w pc = .ok w' → P w') {w w' : Work Fr}
    (r : Reaches S pick w w') (h : P w) : P w' := by
  induction r with
  | here => exact h
  | visit _ v _ ih => exact ih (step _ _ _ h v)

/-- **Where arrivals settle, what following the method keeps is stable,** in whatever order
the addresses are taken. -/
theorem runs_stable {S : Steps Fr E} (h : Settles S) {k : Kept Fr}
    (hr : Runs S (.kept k)) : Stable S k := by
  cases hr with
  | done hs r e =>
    obtain ⟨he, hi⟩ := reaches_keeps (fun _ _ _ => visit_stableBut h) r (start_stableBut h hs)
    exact ⟨he, fun pc f hf => hi pc f hf (by simp [e])⟩

/-- Where arrivals settle, what the solver keeps is stable. -/
theorem solve_stable {S : Steps Fr E} (h : Settles S) {n : Nat} {k : Kept Fr}
    (hs : solve S n = .kept k) : Stable S k := by
  exact runs_stable h (runs_of_inOrder ((solve_iff_runs S (.kept k)).1 ⟨n, hs⟩))

/-- An answer of the solver that ends with the checker. -/
inductive Checked (Fr E : Type) where
  | kept (k : Kept Fr)
  /-- No address was left to visit, and the checker finds these faults in what is kept. -/
  | unsettled (k : Kept Fr) (faults : List (Fault Fr E))
  | stopped (s : Stop Fr E)
  | outOfFuel (w : Work Fr)
  deriving DecidableEq, Repr

/-- The solver, ending with the checker on what it keeps. -/
def solveChecked (S : Steps Fr E) (fuel : Nat) : Checked Fr E :=
  match solve S fuel with
  | .kept k =>
    match check S k with
    | [] => .kept k
    | x :: xs => .unsettled k (x :: xs)
  | .stopped s => .stopped s
  | .outOfFuel w => .outOfFuel w

/-- **What the solver that ends with the checker keeps is stable,** with no condition on
the arrivals. -/
theorem solveChecked_stable {S : Steps Fr E} {n : Nat} {k : Kept Fr}
    (hs : solveChecked S n = .kept k) : Stable S k := by
  unfold solveChecked at hs
  split at hs
  · split at hs
    · rename_i hc
      cases hs
      exact (stable_iff_check S _).2 hc
    · cases hs
  · cases hs
  · cases hs

/-- Where arrivals settle, the checker at the end finds nothing. -/
theorem solveChecked_settled {S : Steps Fr E} (h : Settles S) (n : Nat) (k : Kept Fr)
    (faults : List (Fault Fr E)) : solveChecked S n ≠ .unsettled k faults := by
  intro hs
  unfold solveChecked at hs
  split at hs
  · rename_i hk
    split at hs
    · cases hs
    · rename_i hc
      rw [(stable_iff_check S _).1 (solve_stable h hk)] at hc
      cases hc
  · cases hs
  · cases hs

/-! ## When a stable map is enough -/

/-- Arrivals are monotone for a relation `le` on frames. The relation is reflexive; nothing
more is asked of it. From a smaller frame an instruction gives arrivals, each at the address
of some arrival it gives from the larger frame, with a frame below that one. And if an
arrival lands on a frame `u` and leaves it as it is, a smaller arrival, at a kept frame that
is below `u` or at none, gives a frame below `u`. -/
structure Monotone (S : Steps Fr E) (le : Fr → Fr → Prop) : Prop where
  refl : ∀ f, le f f
  after : ∀ (pc : Nat) (f f' : Fr) (as' : List (Nat × Fr)),
    le f f' → S.after pc f' = .ok as' →
    ∃ as, S.after pc f = .ok as ∧ ∀ a ∈ as, ∃ a' ∈ as', a.1 = a'.1 ∧ le a.2 a'.2
  arrive : ∀ (t : Nat) (g g' : Fr) (o : Option Fr) (u : Fr),
    le g g' → (∀ f, o = some f → le f u) → S.arrive t g' (some u) = .ok u →
    ∃ r, S.arrive t g o = .ok r ∧ le r u

/-- Every frame kept in `k` is below the frame kept in `c` at the same address. -/
def Kept.Below (le : Fr → Fr → Prop) (k c : Kept Fr) : Prop :=
  ∀ pc f, k.frame pc = some f → ∃ f', c.frame pc = some f' ∧ le f f'

/-- `NotStopped P r`: `r` is not a stop, and `P` holds of the `Work` it is. -/
def NotStopped (P : Work Fr → Prop) (r : Except (Stop Fr E) (Work Fr)) : Prop :=
  ∃ w, r = .ok w ∧ P w

/-- With frames kept below `c`, an arrival below one that lands in `c` is not refused, and
leaves the frames kept below `c`. -/
theorem land_below {S : Steps Fr E} {le : Fr → Fr → Prop} (h : Monotone S le) {c : Kept Fr}
    {o : Origin} {w : Work Fr} {a a' : Nat × Fr} (hw : w.kept.Below le c) (e : a.1 = a'.1)
    (ha : le a.2 a'.2) (hl : Lands S c a') :
    NotStopped (fun w' => w'.kept.Below le c) (land S o w a) := by
  obtain ⟨u, hu, hr⟩ := hl
  rw [← e] at hu hr
  have hb : ∀ f, w.kept.frame a.1 = some f → le f u := by
    intro f hf
    obtain ⟨f', hf', hle⟩ := hw a.1 f hf
    rw [hu] at hf'
    cases hf'
    exact hle
  obtain ⟨r, hr', hle⟩ := h.arrive a.1 a.2 a'.2 _ u ha hb hr
  unfold land
  rw [hr']
  dsimp only
  split
  · exact ⟨w, rfl, hw⟩
  · refine ⟨_, rfl, fun pc f hf => ?_⟩
    rw [Kept.frame_set] at hf
    split at hf
    · rename_i hpc
      cases hf
      exact ⟨u, hpc ▸ hu, hle⟩
    · exact hw pc f hf

/-- The same of a list of arrivals, each below one that lands in `c`. -/
theorem landAll_below {S : Steps Fr E} {le : Fr → Fr → Prop} (h : Monotone S le)
    {c : Kept Fr} {o : Origin} {as : List (Nat × Fr)} :
    ∀ {w : Work Fr}, w.kept.Below le c →
      (∀ a ∈ as, ∃ a', a.1 = a'.1 ∧ le a.2 a'.2 ∧ Lands S c a') →
      NotStopped (fun w' => w'.kept.Below le c) (landAll S o w as) := by
  induction as with
  | nil => exact fun hw _ => ⟨_, rfl, hw⟩
  | cons a as ih =>
    intro w hw hu
    obtain ⟨a', e, ha, hl⟩ := hu a (List.mem_cons_self ..)
    obtain ⟨w₁, h₁, hw₁⟩ := land_below (o := o) h hw e ha hl
    unfold landAll
    rw [h₁]
    exact ih hw₁ fun b hb => hu b (List.mem_cons_of_mem _ hb)

/-- The beginning is not a stop, and keeps frames below a stable map. -/
theorem start_below {S : Steps Fr E} {le : Fr → Fr → Prop} (h : Monotone S le)
    {c : Kept Fr} (hc : Stable S c) :
    NotStopped (fun w => w.kept.Below le c) (start S) := by
  obtain ⟨as, he, hl⟩ := hc.1
  unfold start
  rw [he]
  exact landAll_below h (fun _ _ hf => nomatch hf)
    fun a ha => ⟨a, rfl, h.refl a.2, hl a ha⟩

/-- With frames kept below a stable map, a visit is not a stop, and leaves them below it. -/
theorem visit_below {S : Steps Fr E} {le : Fr → Fr → Prop} (h : Monotone S le)
    {c : Kept Fr} (hc : Stable S c) {w : Work Fr} (hw : w.kept.Below le c) (pc : Nat) :
    NotStopped (fun w' => w'.kept.Below le c) (visit S w pc) := by
  unfold visit
  split
  · exact ⟨_, rfl, hw⟩
  · rename_i f hf
    obtain ⟨f', hf', hle⟩ := hw pc f hf
    obtain ⟨as', he', hl⟩ := hc.2 pc f' hf'
    obtain ⟨as, he, hu⟩ := h.after pc f f' as' hle he'
    rw [he]
    refine landAll_below h hw fun a ha => ?_
    obtain ⟨a', ha', e, hb⟩ := hu a ha
    exact ⟨a', e, hb, hl a' ha'⟩

/-- Every `Work` that visits lead to from the beginning keeps frames below a stable map. -/
theorem reaches_below {S : Steps Fr E} {le : Fr → Fr → Prop} (h : Monotone S le)
    {c : Kept Fr} (hc : Stable S c) {pick : Choice} {w₀ w : Work Fr}
    (hs : start S = .ok w₀) (r : Reaches S pick w₀ w) : w.kept.Below le c := by
  refine reaches_keeps (P := fun w => w.kept.Below le c) (fun w w' pc hw hv => ?_) r ?_
  · obtain ⟨w₁, e, hb⟩ := visit_below h hc hw pc
    rw [hv] at e
    cases e
    exact hb
  · obtain ⟨w₁, e, hb⟩ := start_below h hc
    rw [hs] at e
    cases e
    exact hb

/-- **Where arrivals are monotone and a stable map exists, following the method is never
stopped,** in whatever order the addresses are taken. -/
theorem runs_not_stopped {S : Steps Fr E} {le : Fr → Fr → Prop} (h : Monotone S le)
    {c : Kept Fr} (hc : Stable S c) (s : Stop Fr E) : ¬ Runs S (.stopped s) := by
  intro hr
  cases hr with
  | refusedAtEntry hs =>
    obtain ⟨_, e, _⟩ := start_below h hc
    rw [hs] at e
    cases e
  | stopped hs r _ hv =>
    obtain ⟨_, e, _⟩ := visit_below h hc (reaches_below h hc hs r) _
    rw [hv] at e
    cases e

/-- **And what it keeps is below that map.** -/
theorem runs_below {S : Steps Fr E} {le : Fr → Fr → Prop} (h : Monotone S le)
    {c : Kept Fr} (hc : Stable S c) {k : Kept Fr} (hr : Runs S (.kept k)) :
    k.Below le c := by
  cases hr with
  | done hs r _ => exact reaches_below h hc hs r

/-- The same of the solver: it is never stopped, and what it keeps is below the map. That it
ends within some bound is not claimed. -/
theorem solve_below {S : Steps Fr E} {le : Fr → Fr → Prop} (h : Monotone S le)
    {c : Kept Fr} (hc : Stable S c) (n : Nat) :
    (∀ s, solve S n ≠ .stopped s) ∧ ∀ k, solve S n = .kept k → k.Below le c := by
  constructor
  · intro s hs
    exact runs_not_stopped h hc s (runs_of_inOrder ((solve_iff_runs S (.stopped s)).1 ⟨n, hs⟩))
  · intro k hs
    exact runs_below h hc (runs_of_inOrder ((solve_iff_runs S (.kept k)).1 ⟨n, hs⟩))

end Run

end Codicil.Method
