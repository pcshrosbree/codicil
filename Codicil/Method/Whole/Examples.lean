import Codicil.Method.Whole
import Codicil.Method.Flow.Examples

/-!
# Following a CIL method: examples

Small methods on which `Codicil/Method/Whole.lean` is run. Lean's kernel checks each example.

**The rule of every setting here is made up.** `Setting.rule` is written for each example as a
function of the address and of the frame, to give the flow that the example needs. It is not the
rule of any instruction, and the name of an instruction is there only for the conditions that read
it. The examples show how the judgment runs. They do not show that it reads the standard
correctly. Methods followed with the rules of the instructions are in
`Codicil/Method/Joined/Examples.lean`.

* `diamond`: a method with a branch and a place where two paths meet. It is followed to an end, and
  accepted in every order. What the checker says of wrong maps: each kind of fault once.
* `handling`: the arrivals at a finally handler.
* `unreached`: a method that is rejected for an instruction that no path reaches (F-310).
* `interfaces`: a certificate exists, and following is stopped in whatever order the instructions
  are visited (F-035).
* `siblings`: a certificate exists, and following ends at a frame that a rule refuses (F-034).
* `thrice`: the order of the arrivals of one instruction decides (F-328).
* `single`: the smallest accepted method.
* `never`, `climbing`, `lastWins` and `valueBases`: what `steps_settle` asks of the component and of
  the program. Of the three parts of `CarrySettles` and `ObjectBases`, the first three each fail one
  part of `CarrySettles` and meet the rest, and the last fails `ObjectBases` and meets
  `CarrySettles`. Each is a method that is followed to an end with frames that are not a
  certificate.

**The test of every setting here is a list** of the types above each type that the method uses.
`testSiblings_right` proves the list that most settings share right for those types. No list is
right for every pair of types, so `TestRight` holds of none of these settings. Two theorems of `Codicil/Method/Whole.lean` do not rest on these examples.
`settles_carry` shows that `CarrySettles` is needed, in every setting. `noManagedBase_not_enough`
shows that `NoManagedBase` in place of `ObjectBases` is not enough, with a test that is right for
every pair. That `ObjectBases` or `TestRight` is needed is proved nowhere.

`decide +kernel` is used where two classes merge by rule 3, whose chains of base classes come from a
recursion that plain `decide` does not unfold; the kernel still checks the result, and nothing
further is assumed.
-/

namespace Codicil.Method.Whole.Examples

open Codicil Codicil.Types Codicil.Method.Flow
open Codicil.Method.Flow.Examples (fr falls ends ins meth nothing fn counting i32)
open Siblings (left right shared root)

/-! ## Every order, by exhaustion

Two checks that a list of `Work`s is closed. Each comes with a proof of what it shows. -/

section Orders

variable {α Fr E : Type}

/-- The lists that are `l` with `a` put in somewhere. -/
def inserts (a : α) : List α → List (List α)
  | [] => [[a]]
  | b :: l => (a :: b :: l) :: (inserts a l).map (b :: ·)

/-- Every order of a list. -/
def orders : List α → List (List α)
  | [] => [[]]
  | a :: l => (orders l).flatMap (inserts a)

theorem mem_inserts (a : α) (xs ys : List α) : xs ++ a :: ys ∈ inserts a (xs ++ ys) := by
  induction xs with
  | nil => cases ys <;> simp [inserts]
  | cons x xs ih => simp [inserts, ih]

/-- `orders` misses no order. -/
theorem mem_orders {l l' : List α} (p : l'.Perm l) : l' ∈ orders l := by
  induction l generalizing l' with
  | nil => simp [p.eq_nil, orders]
  | cons a l ih =>
    obtain ⟨xs, ys, rfl⟩ := List.append_of_mem (p.mem_iff.2 List.mem_cons_self)
    exact List.mem_flatMap.2 ⟨_, ih (List.perm_middle.symm.trans p).cons_inv, mem_inserts a xs ys⟩

variable [DecidableEq Fr] [DecidableEq E]

/-- The result is one of these `Work`s, or one of these stops. -/
def oneOf (ws : List (Work Fr)) (sts : List (Stop Fr E)) : Except (Stop Fr E) (Work Fr) → Bool
  | .ok w => decide (w ∈ ws)
  | .error st => decide (st ∈ sts)

/-- The beginning, and every visit from one of these `Work`s, gives one of them or one of these
stops. -/
def visitsWithin (S : Steps Fr E) (ws : List (Work Fr)) (sts : List (Stop Fr E)) : Bool :=
  oneOf ws sts (start S) && ws.all fun w => w.todo.all fun pc => oneOf ws sts (visit S w pc)

/-- Then these are the only ways in which following the method can end. -/
theorem outcomes_within {S : Steps Fr E} {ws : List (Work Fr)} {sts : List (Stop Fr E)}
    (h : visitsWithin S ws sts = true) {o : Outcome Fr E} (r : Runs S o) :
    (∃ w ∈ ws, w.todo = [] ∧ o = .kept w.kept) ∨ ∃ st ∈ sts, o = .stopped st := by
  simp only [visitsWithin, Bool.and_eq_true, List.all_eq_true] at h
  have reach : ∀ {w w'}, Reaches S anyOrder w w' → w ∈ ws → w' ∈ ws := by
    intro w w' r
    induction r with
    | here => exact id
    | visit p v _ ih =>
      intro hw
      have := h.2 _ hw _ p
      rw [v] at this
      exact ih (of_decide_eq_true this)
  have first : ∀ {w}, start S = .ok w → w ∈ ws := by
    intro w e
    have := h.1
    rw [e] at this
    exact of_decide_eq_true this
  cases r with
  | refusedAtEntry e =>
    have := h.1
    rw [e] at this
    exact .inr ⟨_, of_decide_eq_true this, rfl⟩
  | done e r t => exact .inl ⟨_, reach r (first e), t, rfl⟩
  | stopped e r p v =>
    have := h.2 _ (reach r (first e)) _ p
    rw [v] at this
    exact .inr ⟨_, of_decide_eq_true this, rfl⟩

/-- The arrivals of an origin, landed in every order. -/
def landings (S : Steps Fr E) (o : Origin) (w : Work Fr) (as : Except E (List (Nat × Fr))) :
    List (Except (Stop Fr E) (Work Fr)) :=
  match as with
  | .error e => [.error (.refused o e)]
  | .ok as => (orders as).map (landAll S o w)

/-- What one visit gives, with the arrivals landed in every order. -/
def visits (S : Steps Fr E) (w : Work Fr) (pc : Nat) : List (Except (Stop Fr E) (Work Fr)) :=
  match w.kept.frame pc with
  | none => [.ok ⟨w.kept, w.todo.filter (· != pc)⟩]
  | some f => landings S (.instruction pc) ⟨w.kept, w.todo.filter (· != pc)⟩ (S.after pc f)

/-- The beginning, and every visit from one of these `Work`s, in every order of the arrivals, gives
one of them, and is not stopped. -/
def ordersWithin (S : Steps Fr E) (ws : List (Work Fr)) : Bool :=
  (landings S .entry ⟨[], []⟩ S.entry).all (oneOf ws []) &&
    ws.all fun w => w.todo.all fun pc => (visits S w pc).all (oneOf ws [])

omit [DecidableEq E] in
/-- Landing asks nothing of the machine but `Steps.arrive`. -/
theorem landAll_arrive {S S' : Steps Fr E} (h : S'.arrive = S.arrive) (o : Origin) (w : Work Fr)
    (as : List (Nat × Fr)) : landAll S' o w as = landAll S o w as := by
  induction as generalizing w with
  | nil => rfl
  | cons a as ih => simp only [landAll, land, h, ih]

/-- Then following the method is stopped in no order of the visits and of the arrivals. -/
theorem not_stopped_within {S S' : Steps Fr E} (hr : Reordered S S') {ws : List (Work Fr)}
    (h : ordersWithin S ws = true) (st : Stop Fr E) : ¬ Runs S' (.stopped st) := by
  simp only [ordersWithin, Bool.and_eq_true, List.all_eq_true] at h
  have one : ∀ {r : Except (Stop Fr E) (Work Fr)}, oneOf ws [] r = true → ∃ w ∈ ws, r = .ok w := by
    intro r e
    cases r with
    | ok w => exact ⟨w, of_decide_eq_true e, rfl⟩
    | error st => cases of_decide_eq_true e
  have first : oneOf ws [] (start S') = true := by
    unfold start
    cases e : S.entry with
    | error x =>
      rw [hr.entryRefused _ e]
      exact h.1 _ (by simp [landings, e])
    | ok as =>
      obtain ⟨as', e', p⟩ := hr.entry _ e
      rw [e']
      refine h.1 _ ?_
      simp only [landings, e, List.mem_map]
      exact ⟨as', mem_orders p, (landAll_arrive hr.arrive ..).symm⟩
  have next : ∀ w ∈ ws, ∀ pc ∈ w.todo, oneOf ws [] (visit S' w pc) = true := by
    intro w hw pc hp
    refine h.2 w hw pc hp _ ?_
    unfold visit visits
    cases w.kept.frame pc with
    | none => simp
    | some f =>
      cases e : S.after pc f with
      | error x => simp [landings, e, hr.afterRefused _ _ _ e]
      | ok as =>
        obtain ⟨as', e', p⟩ := hr.after _ _ _ e
        simp only [landings, e, e', List.mem_map]
        exact ⟨as', mem_orders p, (landAll_arrive hr.arrive ..).symm⟩
  have within : visitsWithin S' ws [] = true := by
    simp only [visitsWithin, Bool.and_eq_true, List.all_eq_true]
    exact ⟨first, next⟩
  intro r
  rcases outcomes_within within r with ⟨_, _, _, e⟩ | ⟨_, m, _⟩
  · cases e
  · cases m

/-- The `Work`s that following the method leads to from these, in every order, in `n` rounds. -/
def explore (S : Steps Fr E) : Nat → List (Work Fr) → List (Work Fr)
  | 0, ws => ws
  | n + 1, ws =>
    let found := ws.flatMap fun w => w.todo.flatMap fun pc =>
      (visits S w pc).filterMap fun r => match r with
        | .ok w => some w
        | .error _ => none
    explore S n (ws ++ found).eraseDups

/-- The `Work`s that the entry leads to, in every order. -/
def explored (S : Steps Fr E) (n : Nat) : List (Work Fr) :=
  explore S n ((landings S .entry ⟨[], []⟩ S.entry).filterMap fun r => match r with
    | .ok w => some w
    | .error _ => none)

end Orders

/-- A method is accepted where every order has been followed, none of them is stopped, and one of
them ends. -/
theorem accepted_of_orders {X R : Type} [DecidableEq X] [DecidableEq R] {s : Setting X R}
    {ws : List (Work (Frame Ty X))} (hl : lexicalFaults s.given = [])
    (hw : ordersWithin (steps s) ws = true) {n : Nat} {k : Kept (Frame Ty X)}
    (hk : Method.solve (steps s) n = .kept k) : Accepted s :=
  ⟨(lexical_iff_faults _).2 hl,
    ⟨k, runs_of_inOrder ((solve_iff_runs _ (.kept k)).1 ⟨n, hk⟩)⟩,
    fun st ⟨_, hr, h⟩ => not_stopped_within hr hw st h⟩

/-- What the solver keeps is followed. -/
theorem followed_of_solve {X R : Type} [DecidableEq X] [DecidableEq R] {s : Setting X R}
    (hl : lexicalFaults s.given = []) {n : Nat} {k : Kept (Frame Ty X)}
    (hk : Method.solve (steps s) n = .kept k) : Followed s k :=
  ⟨(lexical_iff_faults _).2 hl, runs_of_inOrder ((solve_iff_runs _ (.kept k)).1 ⟨n, hk⟩)⟩

/-! ## The settings -/

/-- A test for verifier-assignable-to, from a list of the types above each type. -/
def testBy (up : List (Ty × List Ty)) (s t : Ty) : Bool :=
  s == t || (up.lookup s).any (·.contains t)

/-- The types above each type of `Siblings.program` that the examples use. -/
def aboveSiblings : List (Ty × List Ty) :=
  [ (left, [root, shared]), (right, [root, shared]), (Orders.other, [root]), (shared, [root])
  , (root, []) ]

/-- The test answers rightly for each of these types, against every type. -/
theorem testSiblings_right : ∀ q ∈ aboveSiblings, ∀ b,
    testBy aboveSiblings q.1 b = true ↔ Verifier Siblings.program q.1 b := by
  have key : ∀ {a : Ty} {us : List Ty}, (aboveSiblings.lookup a) = some us →
      (∀ u ∈ us, Verifier Siblings.program a u) →
      (∀ b, Verifier Siblings.program a b → b ∈ a :: us) →
      ∀ b, testBy aboveSiblings a b = true ↔ Verifier Siblings.program a b := by
    intro a us e up only b
    simp only [testBy, e, Option.any_some, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem]
    constructor
    · rintro (rfl | h)
      · exact .equal
      · exact up b h
    · intro h
      rcases List.mem_cons.1 (only b h) with rfl | h
      · exact .inl rfl
      · exact .inr h
  simp only [aboveSiblings, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  refine ⟨key rfl ?_ fun _ h => Siblings.closedLeft h (by decide),
    key rfl ?_ fun _ h => Siblings.closedRight h (by decide),
    key rfl ?_ fun _ h => Orders.closedOther h (by decide),
    key rfl ?_ fun _ h => Orders.closedShared h (by decide),
    key rfl ?_ fun _ h => Siblings.closedRoot h (by decide)⟩ <;>
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  · exact ⟨Siblings.upper.1, Siblings.common.1⟩
  · exact ⟨Siblings.upper.2, Siblings.common.2⟩
  · exact Orders.below_root.2.1
  · exact Orders.below_root.2.2

/-- A setting over `Siblings.program`. -/
def over {X : Type} (g : Given Ty) (carry : Carry X)
    (rule : Nat → Decoded → Frame Ty X → Except String (Flow Ty X)) : Setting X String :=
  { given := g, carry := carry, program := Siblings.program, height := Flow.Examples.height
    test := testBy aboveSiblings, rule := rule }

/-- A method with a place where two paths meet:

```
0  brtrue 2
1  nop
2  pop
3  ret
```
-/
def meeting : List Decoded := [ins .brtrue 1 [2], ins .nop 2, ins .pop 3, ins .ret 4]

/-- A rule for that method. At 0 it gives `a` to the next instruction and `b` to the target; at 1
the frame that it is given; at 2 what `atMeeting` says, and otherwise the frame `last`; at 3
nothing. -/
def meetingRule {X : Type} (a b last : Frame Ty X)
    (atMeeting : Frame Ty X → Except String Unit := fun _ => .ok ()) (pc : Nat) (_ : Decoded)
    (f : Frame Ty X) : Except String (Flow Ty X) :=
  match pc with
  | 0 => .ok ⟨some a, [(2, b)]⟩
  | 1 => .ok ⟨some f, []⟩
  | 2 =>
    match atMeeting f with
    | .ok _ => .ok ⟨some last, []⟩
    | .error e => .error e
  | 3 => .ok ⟨none, []⟩
  | _ => .error "no rule at this address"

/-! ## A method that is followed to an end -/

/-- `Left` comes to 2 by the instruction at 1, and `Right` by the branch. -/
def diamond : Setting Unit String :=
  over (meth meeting) nothing (meetingRule (fr [left]) (fr [right]) (fr []))

/-- What following it keeps. At 2 the two classes have merged to `System.Object`. -/
def diamondKept : Kept (Frame Ty Unit) :=
  [(3, fr []), (2, fr [root]), (2, fr [right]), (1, fr [left]), (0, fr [])]

/-- Four visits are enough. -/
theorem diamond_solve : solve diamond 4 = .checked (.kept diamondKept) := by decide +kernel

/-- Three are not. -/
example : solve diamond 3 = .checked (.outOfFuel ⟨diamondKept, [3]⟩) := by
  decide +kernel

/-- What is kept has no fault, and so it is a certificate. -/
example : certify diamond diamondKept = [] := by decide
example : Certified diamond diamondKept := solve_certified diamond_solve

/-- The method is followed to an end with these frames. -/
theorem diamond_followed : Followed diamond diamondKept :=
  followed_of_solve (by decide) (n := 4) (by decide +kernel)

/-- It is accepted in every order: of the visits, and of the two arrivals from 0. Following it leads
to these `Work`s, whatever the order, and is stopped at none of them. -/
theorem diamond_accepted : Accepted diamond :=
  accepted_of_orders (ws := explored (steps diamond) 6) (by decide) (by decide +kernel) (n := 4)
    (k := diamondKept) (by decide +kernel)

example : ¬ Rejected diamond := fun h => not_accepted_and_rejected _ ⟨diamond_accepted, h⟩

/-! ### What the checker says of wrong maps -/

/-- The same frames, each address once. -/
def diamondMap (atMeeting : Frame Ty Unit) : Kept (Frame Ty Unit) :=
  [(0, fr []), (1, fr [left]), (2, atMeeting), (3, fr [])]

/-- The interface that both classes implement may stand at 2 too: a certificate need not be what
following keeps. -/
example : certify diamond (diamondMap (fr [root])) = [] ∧
    certify diamond (diamondMap (fr [shared])) = [] := by decide

/-- A map that keeps nothing: the arrival of the entry finds no frame. -/
example : certify diamond [] = [.flow (.noFrame .entry 0 (fr []))] := by decide

/-- With `Left` at 2, the arrival of `Right` would change the frame to `System.Object`. -/
example : certify diamond (diamondMap (fr [left])) =
    [.flow (.wouldChange (.instruction 0) 2 (fr [right]) (fr [left]) (fr [root]))] := by
  decide +kernel

/-- With an int32 at 2, each of the two arrivals is refused, by two clauses of the tree
`arrival`. -/
example : certify diamond (diamondMap (fr [i32])) =
    [ .flow (.arrivalRefused (.instruction 0) 2 (fr [right]) (fr [i32])
        (.clauses [.sameKinds, .merge]))
    , .flow (.arrivalRefused (.instruction 1) 2 (fr [left]) (fr [i32])
        (.clauses [.sameKinds, .merge])) ] := by decide

/-- A frame kept at the end of the block, where no instruction is decoded, is a fault, although no
arrival comes there. -/
example : certify diamond (diamondMap (fr [root]) ++ [(4, fr [])]) =
    [.flow (.refused (.instruction 4) (.noInstruction 4))] := by decide

/-- `diamond` with the address 3 left out of the instruction starts, although an instruction is
decoded there. -/
def strayStart : Setting Unit String :=
  { diamond with given := { meth meeting with code := ⟨[0, 1, 2], 4⟩ } }

/-- The instruction at 3 is not asked for its arrivals: a frame kept there is refused, as it is where
nothing is decoded. In `diamond` the same frame at 3 gives no arrivals and no refusal. -/
example : (steps strayStart).after 3 (fr []) = .error (.noInstruction 3) ∧
    (steps diamond).after 3 (fr []) = .ok [] := ⟨rfl, rfl⟩

/-- `diamond` with a rule that refuses at 2. -/
def refusing : Setting Unit String :=
  over (meth meeting) nothing
    (meetingRule (fr [left]) (fr [right]) (fr []) fun _ => .error "not here")

/-- The refusal is the rule's own. -/
example : certify refusing (diamondMap (fr [root])) =
    [.flow (.refused (.instruction 2) (.rule "not here"))] := by decide

/-- `diamond` with a rule that gives the nop at 1 no successor. -/
def stranded : Setting Unit String :=
  over (meth meeting) nothing fun pc i f => if pc = 1 then .ok ends else diamond.rule pc i f

/-- The tree `instruction` fails there. -/
example : certify stranded (diamondMap (fr [root])) =
    [.flow (.refused (.instruction 1) (.clauses [.pathEnds]))] := by decide

/-- `diamond` without localsinit: the tree `method` fails, and the entry is refused. -/
def noLocalsInit : Setting Unit String :=
  { diamond with given := { diamond.given with localsInit := false } }

example : certify noLocalsInit (diamondMap (fr [root])) =
    [.flow (.refused .entry (.clauses [.localsInit]))] := by decide

/-- The solver is then stopped at the entry, with no fuel, and the method is rejected. -/
theorem noLocalsInit_solve : solve noLocalsInit 0 =
    .checked (.stopped (.refused .entry (.clauses [.localsInit]))) := by decide
example : Rejected noLocalsInit := solve_rejected noLocalsInit_solve

/-- An arrival is given to the tree with the frame that arrives and the frame kept, each in its
place: `Left` arriving where the interface is kept leaves the interface, and the maximum stack is
asked of what arrives. -/
example : (steps diamond).arrive 2 (fr [left]) (some (fr [shared])) = .ok (fr [shared]) ∧
    (steps { diamond with given := meth meeting [] 0 }).arrive 2 (fr [left]) none =
      .error (.clauses [.maxStack]) := ⟨rfl, rfl⟩

/-- A method with a ret in the middle. -/
def twoRets : Setting Unit String :=
  { diamond with given := meth [ins .nop 1, ins .ret 2, ins .ret 3] }

/-- The address of the arrival is given to the tree too: a stack may not arrive after a ret, and may
arrive after a nop. -/
example : (steps twoRets).arrive 2 (fr [left]) none = .error (.clauses [.emptyAfterTransfer]) ∧
    (steps twoRets).arrive 1 (fr [left]) none = .ok (fr [left]) := ⟨rfl, rfl⟩

/-! ### Arrivals at a handler -/

/-- The method `cleaning` of the examples of the trees: a protected block at 0 and 1, whose finally
handler is at 2 and 3. The component is a number, the larger of two is kept, and 100 is added on
entry to a handler. The instruction at 0 makes the number 7, and the others leave it. -/
def handling : Setting Nat String :=
  over Flow.Examples.cleaning { counting with combine := fun a b => some (max a b) } fun pc _ f =>
    match pc with
    | 0 => .ok ⟨some (fn [] 7), []⟩
    | 1 => .ok ⟨none, [(4, f)]⟩
    | 2 => .ok ⟨some f, []⟩
    | _ => .ok ⟨none, []⟩

/-- An instruction in the protected block sends the frame kept before it to the handler: 0 from the
instruction at 0, and 7 from the leave at 1. -/
example : (steps handling).after 0 (fn [] 0) = .ok [(1, fn [] 7), (2, fn [] 100)] ∧
    (steps handling).after 1 (fn [] 7) = .ok [(4, fn [] 7), (2, fn [] 107), (2, fn [] 107)] :=
  ⟨rfl, rfl⟩

/-- The method is followed to an end, and what is kept is a certificate. -/
example : solve handling 6 = .checked (.kept
    [ (3, fn [] 107), (2, fn [] 107), (4, fn [] 7), (2, fn [] 100), (1, fn [] 7), (0, fn [] 0) ]) :=
  by decide

/-! ## A lexical fault rejects a method that following accepts (F-310) -/

/-- `diamond` with one more instruction, a branch at 4 to an address where nothing begins. No path
reaches it. -/
def unreached : Setting Unit String := { diamond with given := meth (meeting ++ [ins .br 5 [9]]) }

/-- The fault, in the list and as a fault of any map. The faults of the instructions come first. -/
example : lexicalFaults unreached.given = [.failed 4 [.targetsBegin]] := by decide
example : certify unreached diamondKept = [.lexical (.failed 4 [.targetsBegin])] := by
  decide
example : certify unreached [] =
    [.lexical (.failed 4 [.targetsBegin]), .flow (.noFrame .entry 0 (fr []))] := by decide

/-- The solver says so before it follows anything. -/
theorem unreached_solve : solve unreached 4 = .lexical [.failed 4 [.targetsBegin]] := by
  decide

/-- `diamond` with two unreached instructions that each have a fault. -/
def twoUnreached : Setting Unit String :=
  { diamond with given := meth (meeting ++ [ins .br 5 [9], ins .nop 6]) }

/-- The solver gives both, in the order of the addresses. -/
example : solve twoUnreached 4 =
    .lexical [.failed 4 [.targetsBegin], .failed 5 [.insideMethod]] := by decide

/-- The method is rejected, although following it ends with frames kept; and it is not followed in
the sense of `Followed`, nor accepted. -/
theorem unreached_rejected : Rejected unreached ∧ Runs (steps unreached) (.kept diamondKept) ∧
    ¬ Followed unreached diamondKept ∧ ¬ Accepted unreached :=
  have r := solve_lexical unreached_solve
  have hl : ¬ Lexical unreached.given := fun h =>
    absurd ((lexical_iff_faults _).1 h) (by decide)
  ⟨r, runs_of_inOrder ((solve_iff_runs _ (.kept diamondKept)).1 ⟨4, by decide +kernel⟩),
    fun h => hl h.1, fun h => not_accepted_and_rejected _ ⟨h, r⟩⟩

/-- Following alone is stopped in no order: `Accepted` differs from that by the conditions that read
no frame. -/
example : ∀ st, ¬ Stopped unreached st := fun st ⟨_, hr, h⟩ =>
  not_stopped_within (ws := explored (steps unreached) 6) hr (by decide +kernel) st h

/-- `diamond` with an address among the starts at which nothing is decoded. -/
def undecoded : Setting Unit String :=
  { diamond with given := { meth meeting with code := ⟨[0, 1, 2, 3, 4], 4⟩ } }

/-- That is the other lexical fault. The tree `method` fails too, by the clause `codeComplete`. -/
example : certify undecoded (diamondMap (fr [root])) =
    [.lexical (.notDecoded 4), .flow (.refused .entry (.clauses [.codeComplete]))] := by decide

/-! ## A certificate, where following is stopped in every order of the visits (F-035) -/

/-- The types above each type of `Interfaces.program` that the example uses. -/
def aboveInterfaces : List (Ty × List Ty) :=
  [ (Interfaces.i1, [Interfaces.i0, Interfaces.root])
  , (Interfaces.i2, [Interfaces.i0, Interfaces.root])
  , (Interfaces.i0, [Interfaces.root]) ]

/-- What the test says of the two interfaces and the one above them is right. -/
example : Verifier Interfaces.program Interfaces.i1 Interfaces.i0 ∧
    Verifier Interfaces.program Interfaces.i2 Interfaces.i0 ∧
    ¬ Verifier Interfaces.program Interfaces.i1 Interfaces.i2 ∧
    ¬ Verifier Interfaces.program Interfaces.i2 Interfaces.i1 :=
  ⟨Interfaces.i0_least.1, Interfaces.i0_least.2.1, Interfaces.incomparable.2,
    Interfaces.incomparable.1⟩

/-- Two interfaces come to 2, one by each path. Both require a third, and they do not merge. -/
def interfaces : Setting Unit String :=
  { given := meth meeting, carry := nothing, program := Interfaces.program
    height := ⟨Flow.Examples.height.depth, Flow.Examples.height.decreases⟩
    test := testBy aboveInterfaces
    rule := meetingRule (fr [Interfaces.i1]) (fr [Interfaces.i2]) (fr []) }

/-- The map with the common interface at 2. -/
def interfacesMap : Kept (Frame Ty Unit) :=
  [(0, fr []), (1, fr [Interfaces.i1]), (2, fr [Interfaces.i0]), (3, fr [])]

/-- It is a certificate. -/
theorem interfaces_certified : Certified interfaces interfacesMap :=
  (certified_iff_certify _ _).2 (by decide)

/-- The one way in which following the method ends: the interface that comes second is refused. -/
def interfacesStop : Stop (Frame Ty Unit) (Refusal String) :=
  .arrivalRefused (.instruction 1) 2 (fr [Interfaces.i1]) (some (fr [Interfaces.i2]))
    (.clauses [.merge])

/-- Following ends in no other way, in whatever order the addresses are visited: with 1 visited
before 2, or after it. -/
theorem interfaces_outcomes (o : Outcome (Frame Ty Unit) (Refusal String))
    (h : Runs (steps interfaces) o) : o = .stopped interfacesStop := by
  have w : visitsWithin (steps interfaces)
      ((explored (steps interfaces) 4)) [interfacesStop] = true := by decide
  rcases outcomes_within w h with ⟨w, hw, ht, _⟩ | ⟨st, hs, rfl⟩
  · exact absurd ht ((by decide :
      ∀ w ∈ explored (steps interfaces) 4, w.todo ≠ []) w hw)
  · rw [List.mem_singleton.1 hs]

/-- So no run ends with frames kept, and the method is rejected, although it has a certificate. -/
theorem interfaces_never_kept : ∀ k, ¬ Runs (steps interfaces) (.kept k) :=
  fun _ h => nomatch interfaces_outcomes _ h

theorem interfaces_rejected : Rejected interfaces :=
  solve_rejected (fuel := 2) (st := interfacesStop) (by decide)

/-- So the steps of this method are monotone for no relation between frames: where they are, a
method with a certificate is never stopped (`runs_not_stopped`), and this one is. -/
theorem interfaces_not_monotone (le : Frame Ty Unit → Frame Ty Unit → Prop) :
    ¬ Monotone (steps interfaces) le := fun h =>
  runs_not_stopped h interfaces_certified.2 interfacesStop
    (runs_of_inOrder ((solve_iff_runs _ (.stopped interfacesStop)).1 ⟨2, by decide⟩))

/-! ## A certificate, where following ends at a frame that a rule refuses (F-034) -/

/-- `Left` and `Right` come to 2, whose rule takes what is verifier-assignable-to the interface that
both implement. -/
def siblings : Setting Unit String :=
  over (meth meeting) nothing (meetingRule (fr [left]) (fr [right]) (fr []) fun f =>
    if f.state.stack.all fun t => testBy aboveSiblings t shared then .ok ()
    else .error "not the interface")

/-- The map with the interface at 2 is a certificate. -/
theorem siblings_certified : Certified siblings (diamondMap (fr [shared])) :=
  (certified_iff_certify _ _).2 (by decide)

/-- The map with `System.Object` at 2 is not: the rule refuses it. -/
example : certify siblings (diamondMap (fr [root])) =
    [.flow (.refused (.instruction 2) (.rule "not the interface"))] := by decide

/-- Following merges the two classes to `System.Object`, which the rule at 2 refuses; and it ends so
whatever the order of the visits. -/
theorem siblings_outcomes (o : Outcome (Frame Ty Unit) (Refusal String))
    (h : Runs (steps siblings) o) :
    o = .stopped (.refused (.instruction 2) (.rule "not the interface")) := by
  have w : visitsWithin (steps siblings) (explored (steps siblings) 5)
      [.refused (.instruction 2) (.rule "not the interface")] = true := by decide +kernel
  rcases outcomes_within w h with ⟨w, hw, ht, _⟩ | ⟨st, hs, rfl⟩
  · exact absurd ht ((by decide +kernel :
      ∀ w ∈ explored (steps siblings) 5, w.todo ≠ []) w hw)
  · rw [List.mem_singleton.1 hs]

theorem siblings_rejected : Rejected siblings :=
  solve_rejected (fuel := 3) (st := .refused (.instruction 2) (.rule "not the interface"))
    (by decide +kernel)

/-! ## The order of the arrivals of one instruction decides (F-328) -/

/-- A method whose first instruction names one target three times:

```
0  switch (1, 1, 1)
1  pop
2  ret
```

The three stacks are those of `Orders.order_decides_success`. No rule of a switch gives this flow:
each target would have one stack, and control would fall through as well. -/
def thrice : Setting Unit String :=
  over (meth [ins .switch 1 [1, 1, 1], ins .pop 2, ins .ret 3]) nothing fun pc _ _ =>
    match pc with
    | 0 => .ok ⟨none, [(1, fr [left]), (1, fr [Orders.other]), (1, fr [shared])]⟩
    | 1 => .ok (falls [])
    | _ => .ok ends

/-- What following it keeps, with the arrivals in the order given. -/
def thriceKept : Kept (Frame Ty Unit) :=
  [(2, fr []), (1, fr [root]), (1, fr [left]), (0, fr [])]

/-- It is followed to an end. -/
theorem thrice_followed : Followed thrice thriceKept :=
  followed_of_solve (by decide) (n := 3) (by decide +kernel)

/-- With the arrivals as given there is one outcome: at most one address is ever waiting, so
there is one order of the visits. -/
theorem thrice_one_outcome (o : Outcome (Frame Ty Unit) (Refusal String))
    (h : Runs (steps thrice) o) : o = .kept thriceKept := by
  have w : visitsWithin (steps thrice)
      [ ⟨[(0, fr [])], [0]⟩, ⟨[(1, fr [root]), (1, fr [left]), (0, fr [])], [1]⟩
      , ⟨thriceKept, [2]⟩, ⟨thriceKept, []⟩ ] [] = true := by decide +kernel
  rcases outcomes_within w h with ⟨w, hw, ht, rfl⟩ | ⟨_, hs, _⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · cases ht
    · cases ht
    · cases ht
    · rfl
  · cases hs

/-- The same method, with the last two of three arrivals exchanged. -/
def thriceExchanged : Steps (Frame Ty Unit) (Refusal String) :=
  { steps thrice with after := fun pc f =>
      match (steps thrice).after pc f with
      | .ok [a, b, c] => .ok [a, c, b]
      | r => r }

/-- That is a reordering. -/
theorem thriceExchanged_reordered : Reordered (steps thrice) thriceExchanged := by
  refine ⟨fun as h => ⟨as, h, .refl as⟩, fun _ h => h, fun pc f as h => ?_, fun pc f e h => ?_, rfl⟩
  · simp only [thriceExchanged, h]
    split
    · rename_i a b c e
      cases e
      exact ⟨_, rfl, .cons a (.swap b c [])⟩
    · exact ⟨as, rfl, .refl as⟩
  · simp only [thriceExchanged, h]

/-- In that order the interface is kept when `Other` arrives, and following is stopped. So the
method is followed to an end, and rejected, and not accepted. -/
theorem thrice_rejected : Rejected thrice :=
  .inr ⟨.arrivalRefused (.instruction 0) 1 (fr [Orders.other]) (some (fr [shared]))
      (.clauses [.merge]), _, thriceExchanged_reordered,
    runs_of_inOrder ((solve_iff_runs _ (.stopped _)).1 ⟨1, by decide⟩)⟩

example : ¬ Accepted thrice := fun h => not_accepted_and_rejected _ ⟨h, thrice_rejected⟩

/-- With the visits alone the method would be accepted: following ends, and is stopped in no order
of the visits. -/
example : (∃ k, Runs (steps thrice) (.kept k)) ∧ ∀ st, ¬ Runs (steps thrice) (.stopped st) :=
  ⟨⟨_, thrice_followed.2⟩, fun _ h => nomatch thrice_one_outcome _ h⟩

/-! ## The smallest accepted method -/

/-- One instruction, `ret`. -/
def single {X : Type} (carry : Carry X) : Setting X String :=
  over (meth [ins .ret 1]) carry fun _ _ _ => .ok ⟨none, []⟩

/-- It is accepted, with every reordering. Its proof lists the two `Work`s that following it leads
to: 0 waiting, and nothing waiting.

The proof for another method is of the same form (`diamond_accepted`), and its cost is that of the
list. There is one member for each pair of what is kept and what is waiting that some order leads
to, and each member is checked with every address waiting in it and every order of the arrivals of
that address, `n!` orders for `n` arrivals. The solver follows one order, `diamond` in four visits;
the list for `diamond` has 21 members. -/
theorem single_accepted : Accepted (single nothing) :=
  accepted_of_orders (ws := [⟨[(0, fr [])], [0]⟩, ⟨[(0, fr [])], []⟩]) (by decide) (by decide)
    (n := 1) (k := [(0, fr [])]) (by decide)

/-- The lengths of the two lists. -/
example : (explored (steps (single nothing)) 6).length = 2 ∧
    (explored (steps diamond) 6).length = 21 := by decide +kernel

/-! ## What settling needs

Four methods that are followed to an end with frames that are not a certificate. In each, one part
of `CarrySettles` fails, or `ObjectBases` does, and the others of those four hold: the second part
in `climbing`, the third in `lastWins`, the first in `never`, and `ObjectBases` in `valueBases`.
`TestRight` is claimed of none of them: the test of each is a list. In `climbing` and
`lastWins` the stacks are empty, and the component is a number: 1 comes to the meeting place by the
instruction at 1, and 2 by the branch. -/

/-- The method of `climbing` and `lastWins`. -/
def numbered (combine : Nat → Nat → Option Nat) : Setting Nat String :=
  over (meth meeting) { counting with atEntry := 0, combine := combine }
    (meetingRule (fn [] 1) (fn [] 2) (fn [] 0))

/-- The larger number is kept, except that a 1 makes a kept 2 or 3 one larger, and a 2 or a 3 makes
a kept 1 into 4. -/
def climbing : Setting Nat String := numbered fun a b =>
  if b = 1 ∧ (a = 2 ∨ a = 3) then some (a + 1)
  else if a = 1 ∧ (b = 2 ∨ b = 3) then some 4
  else some (max a b)

/-- The second part of `CarrySettles` alone fails: 1 makes 2 into 3, and then 3 into 4. -/
example : (∀ a, climbing.carry.combine a a = some a) ∧
    (¬ ∀ a b c, climbing.carry.combine a b = some c → climbing.carry.combine c b = some c) ∧
    ∀ r f g r', climbing.carry.combine r f = some r → climbing.carry.combine r g = some r' →
      climbing.carry.combine r' f = some r' := by
  refine ⟨fun a => ?_, fun h => absurd (h 2 1 3 (by decide)) (by decide),
    fun r f g r' h h' => ?_⟩ <;>
    simp only [climbing, numbered, over] at * <;> grind

example : ¬ CarrySettles climbing.carry := fun h =>
  absurd (h.again 2 1 3 (by decide)) (by decide)

/-- What following it keeps: 3 at 2, from 2 and then 1. -/
def climbingKept : Kept (Frame Ty Nat) :=
  [(3, fn [] 0), (2, fn [] 3), (2, fn [] 2), (1, fn [] 1), (0, fn [] 0)]

/-- It is followed to an end, and what is kept is not a certificate: the arrival of 1 at 2 would
change it once more. The solver that ends with the checker says so. -/
theorem climbing_unsettled : Followed climbing climbingKept ∧ ¬ Certified climbing climbingKept ∧
    solve climbing 4 = .checked (.unsettled climbingKept
      [.wouldChange (.instruction 1) 2 (fn [] 1) (fn [] 3) (fn [] 4)]) :=
  ⟨followed_of_solve (by decide) (n := 4) (by decide),
    fun h => absurd ((certified_iff_certify _ _).1 h) (by decide), by decide⟩

/-- The component that arrives replaces the one kept. -/
def lastWins : Setting Nat String := numbered fun _ b => some b

/-- The third part of `CarrySettles` alone fails: after 2 has come, 1 makes a change again. -/
example : (∀ a, lastWins.carry.combine a a = some a) ∧
    (∀ a b c, lastWins.carry.combine a b = some c → lastWins.carry.combine c b = some c) ∧
    ¬ ∀ r f g r', lastWins.carry.combine r f = some r → lastWins.carry.combine r g = some r' →
      lastWins.carry.combine r' f = some r' :=
  ⟨fun _ => rfl, fun _ _ _ h => h, fun h => absurd (h 1 1 2 2 rfl rfl) (by decide)⟩

example : ¬ CarrySettles lastWins.carry := fun h =>
  absurd (h.later 1 1 2 2 rfl rfl) (by decide)

/-- What following it keeps: 1, which comes last, at 2. -/
def lastWinsKept : Kept (Frame Ty Nat) :=
  [(3, fn [] 0), (2, fn [] 1), (2, fn [] 2), (1, fn [] 1), (0, fn [] 0)]

/-- It is followed to an end, and what is kept is not a certificate: the arrival of 2 would change
it. -/
theorem lastWins_unsettled : Followed lastWins lastWinsKept ∧ ¬ Certified lastWins lastWinsKept ∧
    certify lastWins lastWinsKept =
      [.flow (.wouldChange (.instruction 0) 2 (fn [] 2) (fn [] 1) (fn [] 2))] :=
  ⟨followed_of_solve (by decide) (n := 4) (by decide),
    fun h => absurd ((certified_iff_certify _ _).1 h) (by decide), by decide⟩

/-- No two components combine. -/
def never : Carry Unit := { nothing with combine := fun _ _ => none }

/-- The first part of `CarrySettles` alone fails: a component does not combine even with itself. The
other two hold, since each speaks of what has been combined. -/
example : (¬ ∀ a, never.combine a a = some a) ∧
    (∀ a b c, never.combine a b = some c → never.combine c b = some c) ∧
    ∀ r f g r', never.combine r f = some r → never.combine r g = some r' →
      never.combine r' f = some r' :=
  ⟨fun h => (nomatch h ()), fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩

example : ¬ CarrySettles never := fun h => nomatch h.first ()

/-- The method of one instruction is accepted with it, and what is kept is not a certificate: the
entry's arrival, kept without being combined, is refused where it is kept. So a method accepted in
every order need have no certificate where arrivals do not settle. -/
theorem never_unsettled : Accepted (single never) ∧ Followed (single never) [(0, fr [])] ∧
    certify (single never) [(0, fr [])] =
      [.flow (.arrivalRefused .entry 0 (fr []) (fr []) (.clauses [.combine]))] ∧
    ∀ k, ¬ Certified (single never) k := by
  refine ⟨accepted_of_orders (ws := [⟨[(0, fr [])], [0]⟩, ⟨[(0, fr [])], []⟩]) (by decide)
      (by decide) (n := 1) (k := [(0, fr [])]) (by decide),
    followed_of_solve (by decide) (n := 1) (by decide), by decide, fun k h => ?_⟩
  obtain ⟨as, he, hl⟩ := h.2.1
  have e : (steps (single never)).entry = .ok [(0, fr [])] := rfl
  rw [e] at he
  cases he
  obtain ⟨f, _, hf⟩ := hl _ (List.mem_singleton.2 rfl)
  have : ((steps (single never)).arrive 0 (fr []) (some f)) ≠ .ok f := by
    show ofResult (Flow.arrival _ _ _ _ _ _ _).run ≠ _
    intro hr
    have hr : (Flow.arrival (meth [ins .ret 1]) never Flow.Examples.height (testBy aboveSiblings) 0
        (fr []) (some f)).run = .ok f := by
      revert hr
      show ofResult (Flow.arrival (meth [ins .ret 1]) never Flow.Examples.height
        (testBy aboveSiblings) 0 (fr []) (some f)).run = _ → _
      cases (Flow.arrival (meth [ins .ret 1]) never Flow.Examples.height (testBy aboveSiblings) 0
        (fr []) (some f)).run <;> simp [ofResult]
    obtain ⟨_, _, _, _, _, _, _, hc, _⟩ := (Rule.run_ok_iff _ _).2 hr
    cases hc
  exact this hf

/-- Two classes that extend a value type, in the program of `ValueBase`, come to 2. -/
def valueBases : Setting Unit String :=
  { given := meth meeting, carry := nothing, program := ValueBase.program
    height := ValueBase.height
    test := testBy [(ValueBase.left, [ValueBase.value]), (ValueBase.right, [ValueBase.value])]
    rule := meetingRule (fr [ValueBase.left]) (fr [ValueBase.right]) (fr []) }

/-- `ObjectBases` alone fails. `NoManagedBase` holds of the program, and `CarrySettles` of the
component. -/
example : ¬ ObjectBases valueBases.program ∧ NoManagedBase valueBases.program ∧
    CarrySettles valueBases.carry :=
  ⟨fun h => absurd (h 5 .nil ValueBase.value rfl) (by decide), ValueBase.noManagedBase,
    ⟨fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩⟩

/-- What following it keeps: the value type at 2. -/
def valueBasesKept : Kept (Frame Ty Unit) :=
  [ (3, fr []), (2, fr [ValueBase.value]), (2, fr [ValueBase.right]), (1, fr [ValueBase.left])
  , (0, fr []) ]

/-- It is followed to an end, and what is kept is not a certificate: the value type is not of the
kind of an object reference, so both arrivals at 2 are refused where it is kept. -/
theorem valueBases_unsettled : Followed valueBases valueBasesKept ∧
    ¬ Certified valueBases valueBasesKept ∧
    certify valueBases valueBasesKept =
      [ .flow (.arrivalRefused (.instruction 1) 2 (fr [ValueBase.left]) (fr [ValueBase.value])
          (.clauses [.sameKinds]))
      , .flow (.arrivalRefused (.instruction 0) 2 (fr [ValueBase.right]) (fr [ValueBase.value])
          (.clauses [.sameKinds])) ] :=
  ⟨followed_of_solve (by decide) (n := 4) (by decide +kernel),
    fun h => absurd ((certified_iff_certify _ _).1 h) (by decide), by decide⟩

end Codicil.Method.Whole.Examples
