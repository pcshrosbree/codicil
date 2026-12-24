import Codicil.Method.Flow
import Codicil.Method.Follow
import Codicil.Method.Stored

/-!
# Following a CIL method with the judgment on control flow

`Codicil/Method/Flow.lean` states what the standard asks at each place of a method, in four
trees. `Codicil/Method/Follow.lean` is a scheme for following a method, which reads nothing of
the standard. This module joins them: it gives the scheme the four trees, and states over them

* a **certificate** and its checker: a map that keeps a frame for instructions of the method,
  which every arrival leaves as it is (`Certified`, `certify`);
* what it is for the method to be **followed** to an end, and to be **stopped**
  (`Followed`, `Stopped`);
* the judgment **accepted in every order**, the working choice of finding F-328 (`Accepted`),
  and a judgment that no accepted method meets (`Rejected`).

**What is given.** Beside the method, the operations on the open component of a frame, the
program and the test for verifier-assignable-to, which the trees take, this module takes one
thing more: what the rule of the instruction at an address gives at a frame, a flow or a
refusal (`Setting.rule`). It does not call the rule for an instruction of
`Codicil/Instr.lean`. That rule reads facts about one instruction. Those about `this` are functions
of what the judgment `method-marks` keeps along the paths of a method (`Codicil/Method/Marks.lean`),
and no judgment gives the others. The flow has to carry the open component of the frame, which this
module does not read. `Codicil/Method/Joined.lean` joins the rules, that component and this module.
Nothing in this module by itself is a verdict on a method of real instructions.

**What this module chooses.** A use of the scheme has to say how it is used, and each of
these is a choice that the text does not make:

* The conditions that read no frame are asked of every instruction, before and apart from
  following (`Lexical`; finding F-310).
* A frame kept at an address where no instruction starts, or where none is decoded, is a
  refusal, and not nothing.
* The scheme lands the arrivals of one instruction in the order in which the trees list them.
  "Every order" here means every order of the visits and every order of each such list
  (`Reordered`). A reordering fixes one order for the arrivals of the entry, and one for those of
  each instruction at each frame: an instruction that is visited twice with the same frame has
  its arrivals in the same order both times.
* `Accepted` asks that following ends in some order, as well as that it is stopped in none.
  Following does not always end (`Codicil/Method/Whole/Ends/Examples.lean`), and without that "stopped in no order"
  would hold of a method that is never finished. So `Accepted` is not "following succeeds in
  every order" where some order goes on without end: such an order is neither a success nor a
  stop, and `Accepted` does not speak of it.
* `Rejected` is not the opposite of `Accepted`. No method is both
  (`not_accepted_and_rejected`), and nothing here excludes a method that is neither: one whose
  following is stopped in no order and ends in none. With a rule and a component that are made
  up, a loop whose component grows at each visit would be one;
  `Codicil/Method/Whole/Ends/Examples.lean` has such a loop, and proves that the solver never
  finishes it.

**What is proved.** Each relation agrees with its function. Whether a map is a certificate
does not depend on the order of the arrivals (`stable_reordered`). Where arrivals settle, in
the scheme's sense, what following keeps is a certificate (`followed_certified`); what the
solver keeps when it ends with the checker is one without that condition (`solve_certified`).
The arrivals of a method settle where every type that a class or delegate is declared to extend
has the kind of an object reference, the test for verifier-assignable-to is right, and the open
component settles (`steps_settle`). Each of the three parts asked of the component is needed
(`settles_carry`), and the weaker condition on the program that the laws of the merge use is
not enough (`noManagedBase_not_enough`). That following a method ends is not proved here:
`Codicil/Method/Whole/Ends.lean` proves it under conditions. The
examples have a method with a certificate that no order of the visits follows to an end with
frames kept: every order that ends is stopped. So the two judgments are not one.

**Which judgment the standard asks for** is question W of `docs/differences/method-flow.md`.
This module states the certificate and the algorithm side by side, proves how they stand to
each other, and does not choose between them.
-/

namespace Codicil.Method.Whole

open Codicil Codicil.Types

variable {X R : Type}

/-! ## What is given, and the steps of a method -/

/-- What following a method takes as given. `rule` is what the rule of the instruction at an
address gives at a frame: the flow, or a refusal of some type `R`. -/
structure Setting (X R : Type) where
  given : Given Ty
  carry : Carry X
  program : Program
  height : Height program
  test : Ty → Ty → Bool
  rule : Nat → Decoded → Frame Ty X → Except R (Flow Ty X)

/-- Why an origin gives no arrivals, or an arrival is refused. -/
inductive Refusal (R : Type) where
  /-- A tree of the judgment on control flow fails, with these clauses. -/
  | clauses (failed : List Flow.Clause)
  /-- The rule of the instruction refuses. -/
  | rule (why : R)
  /-- A frame is kept at an address that is not among the instruction starts, or where no
  instruction is decoded. -/
  | noInstruction (pc : Nat)
  deriving DecidableEq, Repr

/-- The result of a tree, as the scheme takes it. -/
def ofResult {σ : Type} : Result Flow.Clause σ → Except (Refusal R) σ
  | .ok s => .ok s
  | .fail cs => .error (.clauses cs)

/-- The three functions that the scheme takes, from the trees `method`, `instruction` and
`arrival` and the rule of each instruction. The tree `instruction` and the rule are asked only at
an address that is among the instruction starts, with the instruction decoded there, which is the
condition under which `Codicil/Method/Flow.lean` states the tree. -/
def steps (s : Setting X R) : Steps (Frame Ty X) (Refusal R) where
  entry := ofResult (Flow.method s.given s.carry).run
  after pc f :=
    if pc ∈ s.given.code.starts then
      match s.given.decoded pc with
      | none => .error (.noInstruction pc)
      | some i =>
        match s.rule pc i f with
        | .error r => .error (.rule r)
        | .ok fl => ofResult (Flow.instruction s.given s.carry s.program pc i f fl).run
    else .error (.noInstruction pc)
  arrive t f o := ofResult (Flow.arrival s.given s.carry s.height s.test t f o).run

/-! ## The conditions that read no frame -/

/-- What is wrong at an address where an instruction starts, by the tree `lexical`. -/
inductive LexicalFault where
  /-- No instruction is decoded there. -/
  | notDecoded (pc : Nat)
  /-- The instruction there fails these clauses. -/
  | failed (pc : Nat) (clauses : List Flow.Clause)
  deriving DecidableEq, Repr

/-- `LexicallyFaulty g x`: `x` is wrong with the method `g`. -/
inductive LexicallyFaulty (g : Given Ty) : LexicalFault → Prop where
  | notDecoded {pc : Nat} :
      pc ∈ g.code.starts → g.decoded pc = none → LexicallyFaulty g (.notDecoded pc)
  | failed {pc : Nat} {i : Decoded} {cs : List Flow.Clause} :
      pc ∈ g.code.starts → g.decoded pc = some i → (Flow.lexical g pc i).run = .fail cs →
      LexicallyFaulty g (.failed pc cs)

/-- Every instruction of the method, reached or not, obeys the conditions that read no frame. -/
def Lexical (g : Given Ty) : Prop :=
  ∀ pc ∈ g.code.starts, ∃ i, g.decoded pc = some i ∧ (Flow.lexical g pc i).run = .ok ()

/-- The faults of `LexicallyFaulty`, in the order of the instruction starts. -/
def lexicalFaults (g : Given Ty) : List LexicalFault :=
  g.code.starts.flatMap fun pc =>
    match g.decoded pc with
    | none => [.notDecoded pc]
    | some i =>
      match (Flow.lexical g pc i).run with
      | .ok _ => []
      | .fail cs => [.failed pc cs]

/-- The list has exactly the faults. -/
theorem mem_lexicalFaults (g : Given Ty) (x : LexicalFault) :
    x ∈ lexicalFaults g ↔ LexicallyFaulty g x := by
  unfold lexicalFaults
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨pc, hp, h⟩
    split at h
    · rename_i hd
      cases List.mem_singleton.1 h
      exact .notDecoded hp hd
    · rename_i i hd
      split at h
      · cases h
      · rename_i cs hr
        cases List.mem_singleton.1 h
        exact .failed hp hd hr
  · intro h
    cases h with
    | notDecoded hp hd => exact ⟨_, hp, by simp [hd]⟩
    | failed hp hd hr => exact ⟨_, hp, by simp [hd, hr]⟩

/-- The conditions hold exactly when nothing is wrong. -/
theorem lexical_iff (g : Given Ty) : Lexical g ↔ ∀ x, ¬ LexicallyFaulty g x := by
  constructor
  · intro h x hx
    cases hx with
    | notDecoded hp hd =>
      obtain ⟨i, hi, _⟩ := h _ hp
      rw [hd] at hi
      cases hi
    | failed hp hd hr =>
      obtain ⟨i, hi, ho⟩ := h _ hp
      rw [hd] at hi
      cases hi
      rw [hr] at ho
      cases ho
  · intro h pc hp
    cases hd : g.decoded pc with
    | none => exact absurd (.notDecoded hp hd) (h _)
    | some i =>
      refine ⟨i, rfl, ?_⟩
      cases hr : (Flow.lexical g pc i).run with
      | ok u => rfl
      | fail cs => exact absurd (.failed hp hd hr) (h _)

/-- The conditions hold exactly when the list of faults is empty. -/
theorem lexical_iff_faults (g : Given Ty) : Lexical g ↔ lexicalFaults g = [] := by
  rw [lexical_iff, List.eq_nil_iff_forall_not_mem]
  exact forall_congr' fun x => not_congr (mem_lexicalFaults g x).symm

/-! ## The certificate -/

/-- A certificate for the method: a map of kept frames such that every instruction obeys the
conditions that read no frame, and every arrival, from the entry and from each instruction for
which a frame is kept, finds a frame kept at its address and leaves it as it is. -/
def Certified (s : Setting X R) (m : Kept (Frame Ty X)) : Prop :=
  Lexical s.given ∧ Stable (steps s) m

/-- What is wrong with a map offered as a certificate. -/
inductive CertificateFault (X R : Type) where
  | lexical (x : LexicalFault)
  | flow (x : Fault (Frame Ty X) (Refusal R))
  deriving DecidableEq

/-- `Uncertified s m x`: `x` is wrong with `m` as a certificate. -/
inductive Uncertified (s : Setting X R) (m : Kept (Frame Ty X)) : CertificateFault X R → Prop where
  | lexical {x : LexicalFault} : LexicallyFaulty s.given x → Uncertified s m (.lexical x)
  | flow {x : Fault (Frame Ty X) (Refusal R)} : Faulty (steps s) m x → Uncertified s m (.flow x)

/-- The certificate checker: the faults of a map, those of the instructions first. -/
def certify [DecidableEq X] [DecidableEq R] (s : Setting X R) (m : Kept (Frame Ty X)) :
    List (CertificateFault X R) :=
  (lexicalFaults s.given).map .lexical ++ (check (steps s) m).map .flow

/-- The checker lists exactly what is wrong. -/
theorem mem_certify [DecidableEq X] [DecidableEq R] (s : Setting X R) (m : Kept (Frame Ty X))
    (x : CertificateFault X R) : x ∈ certify s m ↔ Uncertified s m x := by
  unfold certify
  rw [List.mem_append, List.mem_map, List.mem_map]
  constructor
  · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact .lexical ((mem_lexicalFaults _ _).1 hy)
    · exact .flow ((check_mem _ _ _).1 hy)
  · intro h
    cases h with
    | lexical hy => exact .inl ⟨_, (mem_lexicalFaults _ _).2 hy, rfl⟩
    | flow hy => exact .inr ⟨_, (check_mem _ _ _).2 hy, rfl⟩

/-- A map is a certificate exactly when nothing is wrong with it. -/
theorem certified_iff (s : Setting X R) (m : Kept (Frame Ty X)) :
    Certified s m ↔ ∀ x, ¬ Uncertified s m x := by
  unfold Certified
  rw [lexical_iff, stable_iff_no_fault]
  constructor
  · rintro ⟨hl, hf⟩ x hx
    cases hx with
    | lexical hy => exact hl _ hy
    | flow hy => exact hf _ hy
  · intro h
    exact ⟨fun x hx => h _ (.lexical hx), fun x hx => h _ (.flow hx)⟩

/-- A map is a certificate exactly when the checker finds no fault. -/
theorem certified_iff_certify [DecidableEq X] [DecidableEq R] (s : Setting X R)
    (m : Kept (Frame Ty X)) : Certified s m ↔ certify s m = [] := by
  rw [certified_iff, List.eq_nil_iff_forall_not_mem]
  exact forall_congr' fun x => not_congr (mem_certify s m x).symm

/-! ## Following the method -/

/-- The method is followed to an end, its visits taken in some order, with these frames kept. -/
def Followed [DecidableEq X] (s : Setting X R) (k : Kept (Frame Ty X)) : Prop :=
  Lexical s.given ∧ Runs (steps s) (.kept k)

/-- `Reordered S S'`: `S'` gives the arrivals of `S`, each list in some order, refuses where `S`
refuses, and combines as `S` does. -/
structure Reordered {Fr E : Type} (S S' : Steps Fr E) : Prop where
  entry : ∀ as, S.entry = .ok as → ∃ as', S'.entry = .ok as' ∧ as'.Perm as
  entryRefused : ∀ e, S.entry = .error e → S'.entry = .error e
  after : ∀ pc f as, S.after pc f = .ok as → ∃ as', S'.after pc f = .ok as' ∧ as'.Perm as
  afterRefused : ∀ pc f e, S.after pc f = .error e → S'.after pc f = .error e
  arrive : S'.arrive = S.arrive

/-- Following is stopped, in some order of the visits and of the arrivals of each origin. -/
def Stopped [DecidableEq X] (s : Setting X R) (st : Stop (Frame Ty X) (Refusal R)) : Prop :=
  ∃ S', Reordered (steps s) S' ∧ Runs S' (.stopped st)

/-- Accepted in every order, the working choice of finding F-328: every instruction obeys the
conditions that read no frame; following ends in some order; and it is stopped in none. -/
def Accepted [DecidableEq X] (s : Setting X R) : Prop :=
  Lexical s.given ∧ (∃ k, Runs (steps s) (.kept k)) ∧ ∀ st, ¬ Stopped s st

/-- Rejected: an instruction breaks a condition that reads no frame, or following is stopped in
some order. -/
def Rejected [DecidableEq X] (s : Setting X R) : Prop :=
  ¬ Lexical s.given ∨ ∃ st, Stopped s st

/-- No method is both. -/
theorem not_accepted_and_rejected [DecidableEq X] (s : Setting X R) : ¬ (Accepted s ∧ Rejected s) := by
  rintro ⟨⟨hl, _, hn⟩, hr | ⟨st, hs⟩⟩
  · exact hr hl
  · exact hn st hs

/-! ## How the certificate and the algorithm stand to each other -/

/-- The arrivals as they are given are one reordering of themselves. -/
theorem Reordered.refl {Fr E : Type} (S : Steps Fr E) : Reordered S S :=
  ⟨fun as h => ⟨as, h, .refl as⟩, fun _ h => h, fun _ _ as h => ⟨as, h, .refl as⟩,
    fun _ _ _ h => h, rfl⟩

/-- A reordering is one both ways. -/
theorem Reordered.symm {Fr E : Type} {S S' : Steps Fr E} (h : Reordered S S') : Reordered S' S := by
  refine ⟨fun as' e' => ?_, fun e e' => ?_, fun pc f as' e' => ?_, fun pc f e e' => ?_,
    h.arrive.symm⟩
  · cases e : S.entry with
    | error x => rw [h.entryRefused _ e] at e'; cases e'
    | ok as =>
      obtain ⟨bs, hb, hp⟩ := h.entry _ e
      rw [hb] at e'
      cases e'
      exact ⟨as, rfl, hp.symm⟩
  · cases hs : S.entry with
    | error x => rw [h.entryRefused _ hs] at e'; exact e'
    | ok as =>
      obtain ⟨bs, hb, _⟩ := h.entry _ hs
      rw [hb] at e'
      cases e'
  · cases e : S.after pc f with
    | error x => rw [h.afterRefused _ _ _ e] at e'; cases e'
    | ok as =>
      obtain ⟨bs, hb, hp⟩ := h.after _ _ _ e
      rw [hb] at e'
      cases e'
      exact ⟨as, rfl, hp.symm⟩
  · cases hs : S.after pc f with
    | error x => rw [h.afterRefused _ _ _ hs] at e'; exact e'
    | ok as =>
      obtain ⟨bs, hb, _⟩ := h.after _ _ _ hs
      rw [hb] at e'
      cases e'

/-- A map that is left as it is, is left so after a reordering: one direction of
`stable_reordered`. -/
theorem stable_of_reordered {Fr E : Type} {S S' : Steps Fr E} (h : Reordered S S') {k : Kept Fr}
    (s : Stable S k) : Stable S' k := by
  have lands : ∀ {as as' : List (Nat × Fr)}, as'.Perm as → (∀ a ∈ as, Lands S k a) →
      ∀ a ∈ as', Lands S' k a := by
    intro as as' p hl a ha
    obtain ⟨f, hf, hr⟩ := hl a (p.mem_iff.1 ha)
    exact ⟨f, hf, h.arrive ▸ hr⟩
  obtain ⟨⟨as, he, hl⟩, hi⟩ := s
  obtain ⟨as', he', p⟩ := h.entry as he
  refine ⟨⟨as', he', lands p hl⟩, fun pc f hf => ?_⟩
  obtain ⟨bs, hb, hm⟩ := hi pc f hf
  obtain ⟨bs', hb', q⟩ := h.after pc f bs hb
  exact ⟨bs', hb', lands q hm⟩

/-- Whether a map is left as it is does not depend on the order of the arrivals. -/
theorem stable_reordered {Fr E : Type} {S S' : Steps Fr E} (h : Reordered S S') (k : Kept Fr) :
    Stable S k ↔ Stable S' k := by
  exact ⟨stable_of_reordered h, stable_of_reordered h.symm⟩

/-- Settling does not depend on the order of the arrivals. -/
theorem settles_reordered {Fr E : Type} {S S' : Steps Fr E} (h : Reordered S S') :
    Settles S ↔ Settles S' := by
  constructor
  · intro s
    exact ⟨by rw [h.arrive]; exact s.again, by rw [h.arrive]; exact s.later⟩
  · intro s
    exact ⟨by rw [← h.arrive]; exact s.again, by rw [← h.arrive]; exact s.later⟩

/-- Where arrivals settle, what following keeps is a certificate. -/
theorem followed_certified [DecidableEq X] {s : Setting X R} (h : Settles (steps s))
    {k : Kept (Frame Ty X)}
    (f : Followed s k) : Certified s k := by
  exact ⟨f.1, runs_stable h f.2⟩

/-- Where arrivals settle, a method accepted in every order has a certificate. -/
theorem accepted_certified [DecidableEq X] {s : Setting X R} (h : Settles (steps s))
    (a : Accepted s) :
    ∃ k, Certified s k := by
  obtain ⟨hl, ⟨k, hk⟩, _⟩ := a
  exact ⟨k, followed_certified h ⟨hl, hk⟩⟩

/-- An answer of `solve`. -/
inductive Solved (X R : Type) where
  /-- An instruction breaks a condition that reads no frame: the method is not followed. -/
  | lexical (faults : List LexicalFault)
  /-- The method was followed, with this answer of the scheme's solver. -/
  | checked (answer : Checked (Frame Ty X) (Refusal R))
  deriving DecidableEq

/-- The solver of the scheme, at the steps of the method, with the conditions that read no
frame checked first. With the first order of visits it is one order among those of `Accepted`:
its answer says what happens in that order, and not in every order. -/
def solve [DecidableEq X] [DecidableEq R] (s : Setting X R) (fuel : Nat) :
    Solved X R :=
  match lexicalFaults s.given with
  | [] => .checked (solveChecked (steps s) fuel)
  | faults => .lexical faults

/-- What the solver keeps, when it ends with the checker, is a certificate. No condition. -/
theorem solve_certified [DecidableEq X] [DecidableEq R] {s : Setting X R} {fuel : Nat}
    {k : Kept (Frame Ty X)} (h : solve s fuel = .checked (.kept k)) : Certified s k := by
  unfold solve at h
  split at h
  · rename_i hl
    exact ⟨(lexical_iff_faults _).2 hl, solveChecked_stable (Solved.checked.inj h)⟩
  · cases h

/-- Where the solver that ends with the checker is stopped, the solver is stopped. -/
theorem solve_of_solveChecked {Fr E : Type} [DecidableEq Fr] {S : Steps Fr E} {n : Nat}
    {st : Stop Fr E} (h : solveChecked S n = .stopped st) : Method.solve S n = .stopped st := by
  unfold solveChecked at h
  split at h
  · split at h <;> cases h
  · rename_i hs
    cases h
    exact hs
  · cases h

/-- A method that the solver finds stopped is rejected. -/
theorem solve_rejected [DecidableEq X] [DecidableEq R] {s : Setting X R} {fuel : Nat}
    {st : Stop (Frame Ty X) (Refusal R)} (h : solve s fuel = .checked (.stopped st)) :
    Rejected s := by
  unfold solve at h
  split at h
  · have hs := solve_of_solveChecked (Solved.checked.inj h)
    exact .inr ⟨st, _, .refl _, runs_of_inOrder ((solve_iff_runs _ (.stopped st)).1 ⟨fuel, hs⟩)⟩
  · cases h

/-- A method with a lexical fault is rejected. -/
theorem solve_lexical [DecidableEq X] [DecidableEq R] {s : Setting X R} {fuel : Nat}
    {faults : List LexicalFault} (h : solve s fuel = .lexical faults) : Rejected s := by
  refine .inl fun hl => ?_
  unfold solve at h
  rw [(lexical_iff_faults _).1 hl] at h
  cases h

/-! ## When the arrivals of a method settle -/

/-- What settling asks of the open component, in three parts. A component combined with itself is
itself: a first arrival is kept without being combined, so that when it comes again it meets
itself. A component that has been combined in changes nothing if it comes again. And it still
changes nothing after another has been combined in. Each part is needed (`settles_carry`). -/
structure CarrySettles (k : Carry X) : Prop where
  first : ∀ a, k.combine a a = some a
  again : ∀ a b c, k.combine a b = some c → k.combine c b = some c
  later : ∀ r f g r', k.combine r f = some r → k.combine r g = some r' → k.combine r' f = some r'

/-- The test given for verifier-assignable-to is right, for the program and its height. -/
def TestRight (s : Setting X R) : Prop :=
  ∀ a b, s.test a b = true ↔ Verifier s.program a b

/-! ### What an arrival leaves kept -/

/-- What the arrival at an address leaves kept, clause by clause, where the test for
verifier-assignable-to is right. -/
theorem arrive_ok_iff {s : Setting X R} (ht : TestRight s) (t : Nat) (f : Frame Ty X)
    (o : Option (Frame Ty X)) (r : Frame Ty X) :
    (steps s).arrive t f o = .ok r ↔
      f.state.stack.length ≤ s.given.maxStack ∧
      Flow.emptyAfterTransfer s.given t f.state.stack = true ∧
      (∀ k ∈ o, k.state.stack.length = f.state.stack.length) ∧
      (∀ k ∈ o, Flow.sameKinds k.state.stack f.state.stack = true) ∧
      Store s.program (o.map (·.state.stack)) f.state.stack r.state.stack ∧
      Flow.combineMore s.carry o f = some r.more := by
  have e : (steps s).arrive t f o = .ok r ↔
      (Flow.arrival s.given s.carry s.height s.test t f o).run = .ok r := by
    show ofResult _ = _ ↔ _
    cases (Flow.arrival s.given s.carry s.height s.test t f o).run <;> simp [ofResult]
  rw [e, ← Rule.run_ok_iff]
  simp only [Flow.arrival, Rule.Accepts, store_iff s.height s.test fun a b => (ht a b).symm]
  constructor
  · rintro ⟨h1, h2, h3, h4, us, h5, x, h6, rfl⟩
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, h2, h3, h4, _, h5, _, h6, rfl⟩

/-- For stacks of one depth, `sameKinds` compares the lists of the kinds. -/
theorem sameKinds_iff_map {ss ts : StackState} (h : ss.length = ts.length) :
    Flow.sameKinds ss ts = true ↔ ss.map Flow.slotKind = ts.map Flow.slotKind := by
  induction ss generalizing ts with
  | nil => cases ts <;> simp [Flow.sameKinds] at h ⊢
  | cons a ss ih =>
    cases ts with
    | nil => cases h
    | cons b ts =>
      have h' : ss.length = ts.length := Nat.succ.inj h
      have := ih h'
      simp only [Flow.sameKinds, h', bne_self_eq_false, Bool.false_or] at this
      simp [Flow.sameKinds, h', this]

/-- The merge of two stacks has the depth of each. -/
theorem stackMerge_length {p : Program} {ss ts us : StackState} (m : StackMerge p ss ts us) :
    ss.length = us.length ∧ ts.length = us.length := by
  induction m with
  | empty => exact ⟨rfl, rfl⟩
  | slot _ _ ih => simp [ih.1, ih.2]

/-! ### The kinds of a merged stack -/

/-- Every type that a class or delegate is declared to extend has the kind of an object
reference. It is a condition on the program that is given, as `NoManagedBase` is: `Program` holds
functions and not checked declarations, so it does not say this. -/
def ObjectBases (p : Program) : Prop :=
  ∀ n a u, p.extendsAt n a = some u → Flow.slotKind u = .tracked .object

/-- It is the stronger of the two conditions on the program: a managed pointer has a kind of its
own. -/
theorem ObjectBases.noManagedBase {p : Program} (h : ObjectBases p) : NoManagedBase p := by
  intro n a u e
  have k := h n a u e
  cases u with
  | byref v =>
    exfalso
    unfold Flow.slotKind Flow.kindOnStack at k
    rw [Numeric.kindOf_intermediate] at k
    cases k
  | _ => rfl

/-- An object type has the kind of an object reference. -/
theorem objectType_kind {t : Ty} (h : ObjectType t) : Flow.slotKind t = .tracked .object := by
  unfold Flow.slotKind Flow.kindOnStack
  rw [Numeric.kindOf_intermediate]
  cases t with
  | named k n a => rcases h with rfl | rfl <;> rfl
  | array => rfl
  | boxed v =>
    have hv : boxableValue v = true := (boxableValue_iff v).1 h
    simp [Numeric.kindOf, hasBoxedForm, hv]
  | _ => cases h

/-- A direct base class has the kind of an object reference, where every declared one has. -/
theorem directBase_kind {p : Program} (hb : ObjectBases p) {t u : Ty}
    (e : directBase p t = some u) : Flow.slotKind u = .tracked .object := by
  cases t with
  | array => cases e; rfl
  | named k n a =>
    cases k with
    | value => cases e
    | iface => cases e; rfl
    | _ => exact hb n a u e
  | boxed v =>
    cases v <;> simp [directBase] at e <;> first | (subst e; rfl) | (obtain ⟨_, rfl⟩ := e; rfl)
  | _ => cases e

/-- So the closest common supertype of two object types has that kind. -/
theorem closest_kind {p : Program} (hb : ObjectBases p) {s t u : Ty} (o : ObjectType s)
    (c : Closest p s t u) : Flow.slotKind u = .tracked .object := by
  obtain ⟨xs, ys, lx, _, f⟩ := c
  have hu := (firstCommon_mem f).1
  have ho := objectType_kind o
  clear f o
  induction lx with
  | root => rw [List.mem_singleton.1 hu]; exact ho
  | step e _ ih =>
    rcases List.mem_cons.1 hu with rfl | hu
    · exact ho
    · exact ih hu (directBase_kind hb e)

/-- The merge of two types of one kind has that kind. -/
theorem merge_kind {p : Program} (hb : ObjectBases p) {s t u : Ty} (m : Merge p s t u)
    (k : Flow.slotKind s = Flow.slotKind t) : Flow.slotKind t = Flow.slotKind u := by
  rcases m with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, o, c⟩
  · exact k.symm
  · rfl
  · rw [objectType_kind o, closest_kind hb (by assumption) c]

/-- The merge of two stacks of the same kinds has the same kinds. -/
theorem stackMerge_kinds {p : Program} (hb : ObjectBases p) {ss ts us : StackState}
    (m : StackMerge p ss ts us) (k : ss.map Flow.slotKind = ts.map Flow.slotKind) :
    ts.map Flow.slotKind = us.map Flow.slotKind := by
  induction m with
  | empty => rfl
  | slot e _ ih =>
    simp only [List.map_cons, List.cons.injEq] at k ⊢
    exact ⟨merge_kind hb e k.1, ih k.2⟩

/-! ### The theorem, and what it needs -/

/-- The arrivals of a method settle, where three things hold. `ObjectBases` asks of the program that
every type that a class or delegate is declared to extend has the kind of an object reference. It is
the stronger of the two conditions on the program: `NoManagedBase` asks only that no such type is a
managed pointer, and is not enough (`noManagedBase_not_enough`). The test for
verifier-assignable-to is right. And the open component settles. -/
theorem steps_settle (s : Setting X R) (hb : ObjectBases s.program) (ht : TestRight s)
    (hc : CarrySettles s.carry) : Settles (steps s) := by
  constructor
  · intro t f o r h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (arrive_ok_iff ht ..).1 h
    refine (arrive_ok_iff ht ..).2 ⟨h1, h2, ?_⟩
    simp only [Option.mem_def, Option.some.injEq, forall_eq', Option.map_some]
    cases o with
    | none =>
      have e : r.state.stack = f.state.stack := h5
      have m : f.more = r.more := Option.some.inj h6
      rw [e]
      refine ⟨rfl, (sameKinds_iff_map rfl).2 rfl, stackMerge_self _ _, ?_⟩
      show s.carry.combine r.more f.more = _
      rw [m]
      exact hc.first _
    | some k =>
      have m : StackMerge s.program k.state.stack f.state.stack r.state.stack := h5
      have l := (stackMerge_length m).2.symm
      have kk := (sameKinds_iff_map (h3 k rfl)).1 (h4 k rfl)
      exact ⟨l, (sameKinds_iff_map l).2 (stackMerge_kinds hb m kk).symm,
        (stackMerge_keeps_iff ..).2 (stackMerge_upper hb.noManagedBase m).2, hc.again _ _ _ h6⟩
  · intro t f g r r' h h'
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (arrive_ok_iff ht ..).1 h
    obtain ⟨_, _, g3, g4, g5, g6⟩ := (arrive_ok_iff ht ..).1 h'
    refine (arrive_ok_iff ht ..).2 ⟨h1, h2, ?_⟩
    simp only [Option.mem_def, Option.some.injEq, forall_eq', Option.map_some] at *
    have m : StackMerge s.program r.state.stack g.state.stack r'.state.stack := g5
    have l : r'.state.stack.length = f.state.stack.length := by
      rw [← (stackMerge_length m).1, h3]
    have kg := (sameKinds_iff_map g3).1 g4
    have kf := (sameKinds_iff_map h3).1 h4
    exact ⟨l, (sameKinds_iff_map l).2 (by rw [← stackMerge_kinds hb m kg, ← kg, kf]),
      (stackMerge_keeps_iff ..).2 (stackLE_trans ((stackMerge_keeps_iff ..).1 h5)
        (stackMerge_upper hb.noManagedBase m).1), hc.later _ _ _ _ h6 g6⟩

/-- An arrival with an empty stack, at an address where a frame with an empty stack is kept: the
components decide, whatever the method, the program and the test. -/
theorem arrive_empty (s : Setting X R) (t : Nat) (a b c : X) :
    (steps s).arrive t ⟨⟨[]⟩, b⟩ (some ⟨⟨[]⟩, a⟩) = .ok ⟨⟨[]⟩, c⟩ ↔
      s.carry.combine a b = some c := by
  show ofResult (Flow.arrival s.given s.carry s.height s.test t _ _).run = _ ↔ _
  cases h : s.carry.combine a b <;>
    simp [Flow.arrival, Rule.run, Flow.emptyAfterTransfer, Flow.sameKinds, store, stackMerge,
      Flow.combineMore, h, ofResult, Frame.withStack, State.withStack]

/-- The three parts of `CarrySettles` are needed, in every program and with every test: where the
arrivals of a method settle, they hold. -/
theorem settles_carry {s : Setting X R} (h : Settles (steps s)) : CarrySettles s.carry := by
  refine ⟨fun a => ?_, fun a b c e => ?_, fun r f g r' e e' => ?_⟩
  · refine (arrive_empty s 0 ..).1 (h.again _ _ none _ ?_)
    show ofResult (Flow.arrival s.given s.carry s.height s.test 0 _ _).run = _
    simp [Flow.arrival, Rule.run, Flow.emptyAfterTransfer, store, Flow.combineMore, ofResult,
      Frame.withStack, State.withStack]
  · exact (arrive_empty s 0 ..).1 (h.again _ _ _ _ ((arrive_empty s 0 ..).2 e))
  · exact (arrive_empty s 0 ..).1
      (h.later _ _ _ _ _ ((arrive_empty s 0 ..).2 e) ((arrive_empty s 0 ..).2 e'))

/-- The other two parts of `CarrySettles` do not give the first. A component that never combines has
both, since each speaks of what has been combined, and the arrivals of no method settle with it:
the first arrival at an address is kept, and the same arrival again is refused. -/
theorem first_needed (s : Setting X R) (hn : ∀ a b, s.carry.combine a b = none) :
    (∀ a b c, s.carry.combine a b = some c → s.carry.combine c b = some c) ∧
    (∀ r f g r', s.carry.combine r f = some r → s.carry.combine r g = some r' →
      s.carry.combine r' f = some r') ∧
    ¬ Settles (steps s) := by
  refine ⟨fun a b c e => ?_, fun r f g r' e => ?_, fun h => ?_⟩
  · rw [hn] at e; cases e
  · rw [hn] at e; cases e
  · have := (settles_carry h).first s.carry.atEntry
    rw [hn] at this
    cases this

namespace ValueBase

/-- Two classes, `Left` (5) and `Right` (6), that are declared to extend a value type (8). -/
def left : Ty := .named .classType 5 .nil
def right : Ty := .named .classType 6 .nil
def value : Ty := .named .value 8 .nil

def program : Program where
  objectName := 0
  arrayName := 1
  valueName := 2
  enumName := 3
  listName := 4
  extendsAt n _ := match n with
    | 5 | 6 => some value
    | _ => none
  implementsAt _ := []
  variance n := if n = 4 then [.invariant] else []
  constraints _ := []

/-- A measure that decreases along the base classes of the program. -/
def height : Height program where
  depth t :=
    match t with
    | .named .classType 5 _ | .named .classType 6 _ => 1
    | .named .classType _ _ | .named .value _ _ => 0
    | _ => 1
  decreases := by
    intro t b h
    cases t with
    | named k n a =>
      cases k with
      | value => cases h
      | iface => cases h; simp [program]
      | _ =>
        simp only [directBase, program] at h
        split at h <;> cases h <;> simp [value]
    | boxed v =>
      cases v <;> simp [directBase, program] at h <;>
        first | (subst h; simp) | (obtain ⟨_, rfl⟩ := h; simp)
    | array => cases h; simp [program]
    | _ => cases h

/-- No class is declared to extend a managed pointer. -/
theorem noManagedBase : NoManagedBase program := by
  intro n a u e
  simp only [program] at e
  split at e <;> cases e <;> rfl

theorem closedLeft {q r : Ty} (h : Verifier program q r) : q ∈ [left, value] → r ∈ [left, value] :=
  region_list program _ (by decide) (by decide) (by decide) (by decide) h
theorem closedRight {q r : Ty} (h : Verifier program q r) :
    q ∈ [right, value] → r ∈ [right, value] :=
  region_list program _ (by decide) (by decide) (by decide) (by decide) h

/-- `Left` and `Right` merge to the value type, by rule 3. -/
theorem merged : Merge program left right value :=
  .inr (.inr ⟨fun h => absurd (closedRight h (by decide)) (by decide),
    fun h => absurd (closedLeft h (by decide)) (by decide), .inl rfl, .inl rfl,
    [left, value], [right, value], .step rfl (.root rfl), .step rfl (.root rfl),
    .skip (by decide) (.hit (by decide))⟩)

/-- The arrivals of a method over this program do not settle, with nothing in the open component and
a right test. `Left` is kept, `Right` arrives, and the value type is kept. A value type is not of
the kind of an object reference, so `Right` is then refused. -/
theorem not_settles {s : Setting Unit R} (hp : s.program = program) (ht : TestRight s)
    (hd : 0 < s.given.maxStack) (he : ∀ t, Flow.afterTransfer s.given t = false)
    (hc : ∀ a b, s.carry.combine a b = some ()) : ¬ Settles (steps s) := by
  intro h
  have first : (steps s).arrive 0 ⟨⟨[right]⟩, ()⟩ (some ⟨⟨[left]⟩, ()⟩) = .ok ⟨⟨[value]⟩, ()⟩ := by
    refine (arrive_ok_iff ht ..).2 ⟨hd, by simp [Flow.emptyAfterTransfer, he], ?_⟩
    simp only [Option.mem_def, Option.some.injEq, forall_eq', Option.map_some]
    exact ⟨rfl, by decide, by rw [hp]; exact .slot merged .empty, hc _ _⟩
  have again := ((arrive_ok_iff ht ..).1 (h.again _ _ _ _ first)).2.2.2.1 _ rfl
  exact absurd again (by decide)

end ValueBase

/-- `NoManagedBase` is not enough in place of `ObjectBases`: it is not true of every setting that
with `NoManagedBase`, a right test and `CarrySettles` the arrivals settle. The program is that of
`ValueBase`. That `ObjectBases` is necessary is not claimed. -/
theorem noManagedBase_not_enough :
    ¬ ∀ s : Setting Unit Unit, NoManagedBase s.program → TestRight s → CarrySettles s.carry →
      Settles (steps s) := by
  classical
  intro h
  let s : Setting Unit Unit :=
    { given := ⟨⟨[], 0⟩, [], 1, true, fun _ => none, fun _ => none⟩
      carry := ⟨(), fun _ _ => some (), fun _ => id⟩
      program := ValueBase.program
      height := ValueBase.height
      test := fun a b => decide (Verifier ValueBase.program a b)
      rule := fun _ _ _ => .error () }
  have ht : TestRight s := fun a b => decide_eq_true_iff
  exact ValueBase.not_settles (s := s) rfl ht Nat.one_pos (fun _ => rfl) (fun _ _ => rfl)
    (h s ValueBase.noManagedBase ht
      ⟨fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩)

end Codicil.Method.Whole
