import Codicil.Method.Marks.Laws
import Codicil.Method.Whole.Examples

/-!
# What is kept of `this`: examples

Lean's kernel checks each example by evaluation. The examples show what the trees and the functions of
`Codicil/Method/Marks.lean` compute, and not that they read the standard correctly.

* Each tree by itself, with `Rule.run`.
* What the component says: each function where it is true and where it is false.
* Whole methods, followed with `Codicil/Method/Whole.lean` and a rule made up for the examples
  (`standIn`). They show where the readings of the two authors come apart. Methods followed with the
  rules of the instructions themselves are in `Codicil/Method/Joined/Examples.lean`.

In the whole methods each instruction is one address long, so that the instructions are at 0, 1, 2 and
so on. No real method is encoded so.
-/

namespace Codicil.Method.Marks.Examples

open Codicil Codicil.Types
open Codicil.Method.Whole (Setting Accepted Rejected steps lexicalFaults solve_rejected)
open Codicil.Method.Whole.Examples (testBy aboveSiblings ordersWithin landings visits accepted_of_orders)
open Codicil.Method.Flow.Examples (meth)
open Siblings (left)

/-! ## Methods and instructions -/

/-- An instance constructor of a class, one of a value type, an ordinary instance method, and a static
method. -/
def ctor : Declared := ⟨true, true, false⟩
def valueCtor : Declared := ⟨true, true, true⟩
def ordinary : Declared := ⟨true, false, false⟩
def static : Declared := ⟨false, false, false⟩

/-- An instruction. The address after it is filled in where it is put in a method (`place`). -/
def ins (name : Slice.Follower) (taken put : Nat) (operand : Operand := .other)
    (targets : List Nat := []) : Seen :=
  ⟨⟨[], name, targets, 0⟩, operand, taken, put⟩

def ldarg (n : Nat) : Seen := ins .ldarg 0 1 (.argument n)
def ldnull : Seen := ins .ldnull 0 1
def dup : Seen := ins .dup 1 2
def pop : Seen := ins .pop 1 0
def stloc : Seen := ins .stloc 1 0 (.localVariable 0)
def starg0 : Seen := ins .starg 1 0 (.argument 0)
def ret : Seen := ins .ret 0 0
def throw : Seen := ins .throw 1 0
def endfinally : Seen := ins .endfinally 0 0
def nop : Seen := ins .nop 0 0
def br (target : Nat) : Seen := ins .br 0 0 .other [target]
def brfalse (target : Nat) : Seen := ins .brfalse 1 0 .other [target]
/-- A `leave` with nothing on the stack. -/
def leave (target : Nat) : Seen := ins .leave 0 0 .other [target]

/-- A method that a call names. -/
def called (standing : Standing) (hasThis : Bool := true) : Operand :=
  .method ⟨hasThis, false, false, standing⟩

/-- A call that takes `taken` items, and puts none. -/
def call (standing : Standing) (taken : Nat := 1) (hasThis : Bool := true) : Seen :=
  ins .call taken 0 (called standing hasThis)

/-- A call of a constructor of the base class, of a different constructor of the own class, and of the
method itself, each without arguments. -/
def callBase : Seen := call .constructorOfBase
def callOther : Seen := call (.constructorOfOwn false)
def callItself : Seen := call (.constructorOfOwn true)

/-- The mark of an uninitialized `this` that `ldarg 0` loaded; of a value that `ldarg 0` loaded where
none is owed; and of a value that is an uninitialized `this` on some path, and is not the result of
`ldarg 0` on every path. -/
def rawThis : Mark := ⟨true, true⟩
def result0 : Mark := ⟨true, false⟩
def mayBeRaw : Mark := ⟨false, true⟩
def neither : Mark := ⟨false, false⟩

/-! ## The tree `entry` -/

-- An instance constructor of a class owes a constructor.
example : (entry ctor).run = .ok ⟨true, []⟩ := by decide
-- One of a value type owes none (F-329), nor does an ordinary instance method, nor a static method.
example : (entry valueCtor).run = .ok ⟨false, []⟩ := by decide
example : (entry ordinary).run = .ok ⟨false, []⟩ := by decide
example : (entry static).run = .ok ⟨false, []⟩ := by decide

/-! ## The tree `instruction` -/

-- ldarg 0 while a constructor is owed: the result of ldarg 0, and an uninitialized this. The marks
-- beneath stay.
example : (instruction (ldarg 0) ⟨true, [neither]⟩).run = .ok ⟨true, [rawThis, neither]⟩ := by decide
-- While none is owed, only the first.
example : (instruction (ldarg 0) ⟨false, []⟩).run = .ok ⟨false, [result0]⟩ := by decide
-- ldarg 1 pushes neither, and so does any other instruction that names 0: here ldloc 0 and ldarga 0.
example : (instruction (ldarg 1) ⟨true, []⟩).run = .ok ⟨true, [neither]⟩ := by decide
example : (instruction (ins .ldloc 0 1 (.localVariable 0)) ⟨true, []⟩).run = .ok ⟨true, [neither]⟩ := by
  decide
example : (instruction (ins .ldarga 0 1 (.argument 0)) ⟨true, []⟩).run = .ok ⟨true, [neither]⟩ := by
  decide
-- dup copies both marks, whether it is given as taking one item and putting two, or as taking none and
-- putting one (F-331).
example : (instruction dup ⟨true, [rawThis, neither]⟩).run = .ok ⟨true, [rawThis, rawThis, neither]⟩ := by
  decide
example : (instruction (ins .dup 0 1) ⟨true, [rawThis, neither]⟩).run =
    .ok ⟨true, [rawThis, rawThis, neither]⟩ := by decide
example : (instruction dup ⟨true, [mayBeRaw, rawThis]⟩).run =
    .ok ⟨true, [mayBeRaw, mayBeRaw, rawThis]⟩ := by decide

-- A call of the base constructor on this ends the state: nothing is owed, and a value left on the stack
-- keeps only that it is the result of ldarg 0.
example : (instruction callBase ⟨true, [rawThis, rawThis, mayBeRaw]⟩).run =
    .ok ⟨false, [result0, neither]⟩ := by decide
-- So does one of a different constructor of the own class (F-332).
example : (instruction callOther ⟨true, [rawThis]⟩).run = .ok ⟨false, []⟩ := by decide
-- Not one of the method itself (F-332), nor one by callvirt (F-279), nor one of another method.
example : (instruction callItself ⟨true, [rawThis, rawThis]⟩).run = .ok ⟨true, [rawThis]⟩ := by decide
example : (instruction (ins .callvirt 1 0 (called .constructorOfBase)) ⟨true, [rawThis, rawThis]⟩).run =
    .ok ⟨true, [rawThis]⟩ := by decide
example : (instruction (call .other) ⟨true, [rawThis, rawThis]⟩).run = .ok ⟨true, [rawThis]⟩ := by decide
-- Nor one on a value that is this on some path only (F-333).
example : (instruction callBase ⟨true, [mayBeRaw, rawThis]⟩).run = .ok ⟨true, [rawThis]⟩ := by decide
-- The this pointer lies below the arguments. With one argument it is the second item: a neutral mark
-- above it does not matter, and the result of ldarg 0 as the argument does not count.
example : (instruction (call .constructorOfBase 2) ⟨true, [neither, rawThis]⟩).run = .ok ⟨false, []⟩ := by
  decide
example : (instruction (call .constructorOfBase 2) ⟨true, [rawThis, neither]⟩).run = .ok ⟨true, []⟩ := by
  decide
-- A call that takes nothing has no this pointer. No rule gives this for a constructor.
example : (instruction (call .constructorOfBase 0) ⟨true, [rawThis]⟩).run = .ok ⟨true, [rawThis]⟩ := by
  decide
-- Nor does a call count whose method is not given, nor one on an item that has no mark: such an item is
-- read as neutral.
example : (instruction (ins .call 1 0) ⟨true, [rawThis]⟩).run = .ok ⟨true, []⟩ := by decide
example : (instruction callBase ⟨true, []⟩).run = .ok ⟨true, []⟩ := by decide
-- A call where no constructor is owed ends nothing, and is not refused (F-290).
example : (instruction callBase ⟨false, [result0, result0]⟩).run = .ok ⟨false, [result0]⟩ := by decide
-- Whether one is owed is not asked: a mark that ought not to be there, since none is owed, is cleared
-- too. No method reaches this (`afterInstruction_tidy`).
example : (instruction callBase ⟨false, [rawThis, rawThis]⟩).run = .ok ⟨false, [result0]⟩ := by decide
-- What a call puts has neither mark. No constructor returns a value, so this input is made up: it is
-- given as putting one item, to show what the function does with it.
example : (instruction (ins .call 1 1 (called .constructorOfBase)) ⟨true, [rawThis]⟩).run =
    .ok ⟨false, [neither]⟩ := by decide

-- Any other instruction: isinst takes one item and puts one with neither mark (F-331).
example : (instruction (ins .isinst 1 1) ⟨true, [rawThis, rawThis]⟩).run =
    .ok ⟨true, [neither, rawThis]⟩ := by decide

/-- For the constructor of System.Object, whose class has no base class, no call is one of a constructor
of the base class. It is not exempt (F-212), so it can return only after a call of a different
constructor of its own: any other call leaves the constructor owed. -/
example (i : Seen) (t : Tracked) (m : Called) (h : i.operand = .method m)
    (hb : m.standing ≠ .constructorOfBase) (ho : m.standing ≠ .constructorOfOwn false)
    (ht : constructorPending t = true) : constructorPending (afterInstruction i t) = true := by
  refine (owed_after ?_ t).trans ht
  rintro ⟨_, m', h', hs⟩
  cases h.symm.trans h'
  exact hs.elim hb ho

/-! ## The tree `meeting` -/

-- A constructor is owed if it is owed on either path.
example : (meeting ⟨true, []⟩ ⟨false, []⟩).run = .ok ⟨true, []⟩ := by decide
example : (meeting ⟨false, []⟩ ⟨true, []⟩).run = .ok ⟨true, []⟩ := by decide
example : (meeting ⟨false, []⟩ ⟨false, []⟩).run = .ok ⟨false, []⟩ := by decide
-- A slot is the result of ldarg 0 if it is on both paths, and an uninitialized this if it is on either
-- (F-335). The slots are paired from the top.
example : (meeting ⟨true, [rawThis, result0, neither]⟩ ⟨true, [rawThis, neither, mayBeRaw]⟩).run =
    .ok ⟨true, [rawThis, neither, mayBeRaw]⟩ := by decide
-- What a slot is on one path is not joined to what is owed on the other (F-336): the slot holds this,
-- constructed, on the first path, and another value on the second, which owes a constructor.
example : (meeting ⟨false, [result0]⟩ ⟨true, [neither]⟩).run = .ok ⟨true, [neither]⟩ := by decide
-- Two lists of different lengths are cut to the shorter. No method reaches this.
example : (meeting ⟨true, [rawThis, rawThis]⟩ ⟨true, [rawThis]⟩).run = .ok ⟨true, [rawThis]⟩ := by decide

/-! ## The tree `handler` -/

-- Each of the five keeps whether a constructor is owed (F-337). The exception object has neither mark.
example : (handler .catchHandler ⟨true, [rawThis, rawThis]⟩).run = .ok ⟨true, [neither]⟩ := by decide
example : (handler .filter ⟨true, []⟩).run = .ok ⟨true, [neither]⟩ := by decide
example : (handler .filteredHandler ⟨true, [neither]⟩).run = .ok ⟨true, [neither]⟩ := by decide
example : (handler .finallyHandler ⟨true, [rawThis]⟩).run = .ok ⟨true, []⟩ := by decide
example : (handler .faultHandler ⟨true, [rawThis]⟩).run = .ok ⟨true, []⟩ := by decide
example : (handler .catchHandler ⟨false, [result0]⟩).run = .ok ⟨false, [neither]⟩ := by decide
example : (handler .finallyHandler ⟨false, [result0]⟩).run = .ok ⟨false, []⟩ := by decide

/-! ## What the component says -/

-- Argument 0, and what ret asks.
example : argument0IsUninitThis ⟨true, []⟩ = true ∧ argument0IsUninitThis ⟨false, [result0]⟩ = false := by
  decide
example : constructorPending ⟨true, []⟩ = true ∧ constructorPending ⟨false, [result0]⟩ = false := by
  decide

-- The item on top, the one below it, and the third. An item with no mark is none.
example : (List.range 4).map (itemIsUninitThis ⟨true, [neither, mayBeRaw, result0]⟩) =
    [false, true, false, false] := by decide
example : (List.range 4).map (itemIsUninitThis ⟨true, [rawThis, neither, rawThis]⟩) =
    [true, false, true, false] := by decide

-- The this pointer of a call: the lowest item that it takes.
example : receiverIsUninitThis (call .other 2) ⟨true, [neither, mayBeRaw]⟩ = true ∧
    receiverIsUninitThis (call .other 2) ⟨true, [rawThis, result0]⟩ = false := by decide
example : receiverIsArgument0 (call .other 2) ⟨true, [neither, result0]⟩ = true ∧
    receiverIsArgument0 (call .other 2) ⟨true, [rawThis, mayBeRaw]⟩ = false := by decide
-- callvirt has one too. A call of a static method has none, nor has newobj, nor any other instruction,
-- nor a call that takes nothing or whose method is not given.
example : receiverIsUninitThis (ins .callvirt 1 0 (called .other)) ⟨true, [rawThis]⟩ = true ∧
    receiverIsArgument0 (ins .callvirt 1 0 (called .other)) ⟨true, [rawThis]⟩ = true := by decide
example : ∀ i ∈ [ call .other 1 false, ins .newobj 1 1 (called .other), pop, call .other 0
    , ins .call 1 0 ],
    receiverIsUninitThis i ⟨true, [rawThis]⟩ = false ∧
      receiverIsArgument0 i ⟨true, [rawThis]⟩ = false := by decide
-- In a static method what ldarg 0 pushes is the result of ldarg 0 (F-330).
example : receiverIsArgument0 (call .other) (afterInstruction (ldarg 0) (atEntry static)) = true := by
  decide

-- The arguments of a call on an instance are the items above the this pointer.
example : argumentIsUninitThis (call .other 3) ⟨true, [neither, mayBeRaw, neither]⟩ = true ∧
    argumentIsUninitThis (call .other 3) ⟨true, [rawThis, neither, neither]⟩ = true ∧
    argumentIsUninitThis (call .other 3) ⟨true, [neither, neither, rawThis]⟩ = false := by decide
example : argumentIsUninitThis (ins .callvirt 2 0 (called .other)) ⟨true, [rawThis, neither]⟩ = true ∧
    argumentIsUninitThis (ins .callvirt 2 0 (called .other)) ⟨true, [neither, rawThis]⟩ = false := by
  decide
-- Of a static call, and of newobj, they are all the items taken, and no item beneath.
example : argumentIsUninitThis (call .other 2 false) ⟨true, [neither, rawThis]⟩ = true ∧
    argumentIsUninitThis (call .other 2 false) ⟨true, [neither, neither, rawThis]⟩ = false := by decide
example : argumentIsUninitThis (ins .newobj 2 1 (called .other)) ⟨true, [neither, rawThis]⟩ = true ∧
    argumentIsUninitThis (ins .newobj 2 1 (called .other)) ⟨true, [neither, neither, rawThis]⟩ = false := by
  decide
-- Another instruction has no arguments, and nor has a call of which no method is given.
example : argumentIsUninitThis stloc ⟨true, [rawThis]⟩ = false ∧
    argumentIsUninitThis (ins .stfld 2 0 (called .other false)) ⟨true, [rawThis, rawThis]⟩ = false ∧
    argumentIsUninitThis (ins .call 1 0) ⟨true, [rawThis]⟩ = false := by decide

/-! ## Following whole methods -/

/-- The instructions at the addresses 0, 1, 2 and so on. -/
def place (code : List Seen) : List Seen :=
  code.zipIdx.map fun (i, a) => { i with decoded := { i.decoded with next := a + 1 } }

/-- A method with this code. -/
def body (d : Declared) (code : List Seen) (table : Exceptions.Table Nat := []) : Body Ty where
  given := meth ((place code).map (·.decoded)) table
  declared := d
  seen a := (place code)[a]?

-- The body stores to argument 0 or takes its address at an address that no path reaches (F-339).
example : writesArgument0 (body ordinary [ret, ldnull, starg0, ret]) = true ∧
    writesArgument0 (body ordinary [ret, ins .ldarga 0 1 (.argument 0), pop, ret]) = true := by decide
-- A store to another argument is not one, nor is a load of argument 0.
example : writesArgument0
    (body ordinary [ldarg 0, ins .starg 1 0 (.argument 1), ins .ldarga 0 1 (.argument 1), pop, ret]) =
      false := by decide
-- An instruction given at an address that is not among the starts does not count.
example : writesArgument0
    { body ordinary [ret] with seen := fun a => if a = 0 then some ret else some starg0 } = false := by
  decide

/-- Why the made-up rule refuses. -/
inductive Why where
  | returnsWhilePending | storesUninitThis | changesArgument0 | noInstruction
  deriving DecidableEq, Repr

/-- The instructions of the examples that do not fall through. -/
def endsFlow : List Slice.Follower := [.ret, .throw, .br, .leave, .endfinally]

/-- The rule of every whole method here, a stand-in made up for these examples. **It is not the rules of
the instructions**, which `Codicil/Method/Joined.lean` joins to this component. Of the stack it reads the
depth only:
it drops what the instruction takes, and puts values of one class. It moves the component with
`afterInstruction`. And it refuses exactly three things, each where a function of the component says so:
a `ret` while a constructor is pending, a `stloc` of an uninitialized `this`, and a `starg 0` while
argument 0 is one. -/
def standIn (seen : Nat → Option Seen) (pc : Nat) (_ : Decoded) (f : Frame Ty Tracked) :
    Except Why (Flow Ty Tracked) :=
  match seen pc with
  | none => .error .noInstruction
  | some i =>
    if i.decoded.name = .ret ∧ constructorPending f.more = true then .error .returnsWhilePending
    else if i.decoded.name = .stloc ∧ itemIsUninitThis f.more 0 = true then .error .storesUninitThis
    else if i.decoded.name = .starg ∧ i.operand = .argument 0 ∧ argument0IsUninitThis f.more = true then
      .error .changesArgument0
    else
      let after : Frame Ty Tracked :=
        { state := f.state.withStack (List.replicate i.put left ++ f.state.stack.drop i.taken)
          more := afterInstruction i f.more }
      .ok ⟨if i.decoded.name ∈ endsFlow then none else some after, i.decoded.targets.map (·, after)⟩

/-- A method followed with the made-up rule and the operations of the component. Every value has one
class, so that any two stacks of one depth merge. -/
def following (d : Declared) (code : List Seen) (table : Exceptions.Table Nat := []) :
    Setting Tracked Why where
  given := (body d code table).given
  carry := carry d
  program := Siblings.program
  height := Flow.Examples.height
  test := testBy aboveSiblings
  rule := standIn (body d code table).seen

/-- What following the method leads to from `new`, in every order, in `rounds` rounds, beside what was
`found` before. A round visits only what the last one found. Nothing rests on this list being complete:
`ordersWithin` checks that it is closed. -/
def search (s : Setting Tracked Why) :
    (rounds : Nat) → (found new : List (Work (Frame Ty Tracked))) → List (Work (Frame Ty Tracked))
  | 0, found, _ => found
  | n + 1, found, new =>
    let next := (new.flatMap fun w => w.todo.flatMap fun pc =>
      (visits (steps s) w pc).filterMap Except.toOption).eraseDups.filter (!found.contains ·)
    search s n (found ++ next) next

/-- The same from the entry of the method. -/
def searched (s : Setting Tracked Why) (rounds : Nat) : List (Work (Frame Ty Tracked)) :=
  let first := (landings (steps s) .entry ⟨[], []⟩ (steps s).entry).filterMap Except.toOption
  search s rounds first first

/-- Every order of the visits and of the arrivals is followed, none is stopped, and one of them ends.
`rounds` and `fuel` bound the search. -/
def acceptedBy (s : Setting Tracked Why) (rounds fuel : Nat) : Bool :=
  (lexicalFaults s.given).isEmpty && ordersWithin (steps s) (searched s rounds) &&
    match Method.solve (steps s) fuel with
    | .kept _ => true
    | _ => false

/-- Then the method is accepted in every order (F-328). -/
theorem accepted_of_check {s : Setting Tracked Why} {rounds fuel : Nat}
    (h : acceptedBy s rounds fuel = true) : Accepted s := by
  simp only [acceptedBy, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  split at h3
  · rename_i k e
    exact accepted_of_orders h1 h2 e
  · cases h3

/-- The component that is kept at an address when the method has been followed to an end. -/
def componentAt (s : Setting Tracked Why) (fuel pc : Nat) : Option Tracked :=
  match Whole.solve s fuel with
  | .checked (.kept k) => (k.frame pc).map (·.more)
  | _ => none

/-- Following is stopped at the instruction at `pc`, whose rule refuses so. -/
def StopsAt (s : Setting Tracked Why) (fuel pc : Nat) (why : Why) : Prop :=
  Whole.solve s fuel = .checked (.stopped (.refused (.instruction pc) (.rule why)))

instance (s : Setting Tracked Why) (fuel pc : Nat) (why : Why) : Decidable (StopsAt s fuel pc why) :=
  inferInstanceAs (Decidable (_ = _))

/-- Such a method is rejected. -/
theorem StopsAt.rejected {s : Setting Tracked Why} {fuel pc : Nat} {why : Why}
    (h : StopsAt s fuel pc why) : Rejected s := solve_rejected h

/-! ### Constructors without a branch -/

/-- ```
0  ldarg.0
1  call B::.ctor
2  ret
```
The standard's own example of an instance constructor (§II.10.5.1). -/
def usual : Setting Tracked Why := following ctor [ldarg 0, callBase, ret]

theorem usual_accepted : Accepted usual :=
  accepted_of_check (rounds := 4) (fuel := 4) (by decide +kernel)

example : (List.range 3).map (componentAt usual 4) =
    [some ⟨true, []⟩, some ⟨true, [rawThis]⟩, some ⟨false, []⟩] := by decide +kernel

/-- A constructor that returns and calls none is refused at its `ret`. -/
example : StopsAt (following ctor [ret]) 4 0 .returnsWhilePending := by decide +kernel
example : Rejected (following ctor [ret]) :=
  StopsAt.rejected (fuel := 4) (pc := 0) (why := .returnsWhilePending) (by decide +kernel)

/-- So is one whose only call is one of itself (F-332). -/
example : StopsAt (following ctor [ldarg 0, callItself, ret]) 4 2 .returnsWhilePending := by
  decide +kernel

/-- One that calls a different constructor of its class is accepted. For a constructor of System.Object
this is the only way to return (F-212). -/
example : Accepted (following ctor [ldarg 0, callOther, ret]) :=
  accepted_of_check (rounds := 4) (fuel := 4) (by decide +kernel)

/-- A constructor of a value type owes none, and may return at once (F-329). -/
example : Accepted (following valueCtor [ret]) :=
  accepted_of_check (rounds := 2) (fuel := 2) (by decide +kernel)

/-! ### A path that has constructed `this` meets one that has not -/

/-- ```
0  ldarg.1
1  brfalse 4
2  ldarg.0
3  call B::.ctor
4  ldarg.0
5  call B::.ctor
6  ret
```
At 4 a constructor is owed on the path from 1 and not on the path from 3. The call at 5 comes after the
meeting, and counts (F-334). Author 2's draft refuses this method at its `ret`. -/
def laterCall : Setting Tracked Why :=
  following ctor [ldarg 1, brfalse 4, ldarg 0, callBase, ldarg 0, callBase, ret]

theorem laterCall_accepted : Accepted laterCall :=
  accepted_of_check (rounds := 9) (fuel := 12) (by decide +kernel)

example : [4, 5, 6].map (componentAt laterCall 12) =
    [some ⟨true, []⟩, some ⟨true, [rawThis]⟩, some ⟨false, []⟩] := by decide +kernel

/-- Without the second call the method is refused at its `ret`. -/
example : StopsAt (following ctor [ldarg 1, brfalse 4, ldarg 0, callBase, ret]) 12 4
    .returnsWhilePending := by decide +kernel

/-- ```
0  ldarg.1
1  brfalse 6
2  ldarg.0
3  call B::.ctor
4  ldarg.0
5  br 7
6  ldnull
7  stloc.0
8  ldnull
9  throw
```
At 7 a constructor is owed on the path from 6, and the item on the stack is `this` on the path from 5,
where it is constructed. The item is an uninitialized `this` on neither, and may be stored (F-336).
Author 1's draft refuses the store. -/
def onePath : Setting Tracked Why :=
  following ctor
    [ldarg 1, brfalse 6, ldarg 0, callBase, ldarg 0, br 7, ldnull, stloc, ldnull, throw]

theorem onePath_accepted : Accepted onePath :=
  accepted_of_check (rounds := 12) (fuel := 16) (by decide +kernel)

example : componentAt onePath 16 7 = some ⟨true, [neither]⟩ := by decide +kernel

/-- A shorter method, in which the path that loads `this` has not constructed it. The paths meet at 5,
from 3 with `this` and from 4 with null: the item is an uninitialized `this` on the path from 3, and the
store at 5 is refused. -/
example : StopsAt (following ctor [ldarg 1, brfalse 4, ldarg 0, br 5, ldnull, stloc, ldnull, throw]) 16 5
    .storesUninitThis := by decide +kernel

/-- ```
0  ldarg.1
1  brfalse 5
2  ldarg.0
3  call B::.ctor
4  br 6
5  nop
6  ldarg.0
7  call B::.ctor
8  ret
```
Which path comes to 6 first depends on the order of the visits. The method is accepted in every order. In
author 1's draft a constructor may be called only while one is owed. That condition fails at 7 in an
order that visits 7 before what the path through 5 brings has come there, and holds in the others. -/
def twoOrders : Setting Tracked Why :=
  following ctor [ldarg 1, brfalse 5, ldarg 0, callBase, br 6, nop, ldarg 0, callBase, ret]

theorem twoOrders_accepted : Accepted twoOrders :=
  accepted_of_check (rounds := 14) (fuel := 16) (by decide +kernel)

/-- The addresses visited in the order given, and what is then kept at each address of a list; `none` where
an address still waits, or following is stopped. -/
def inThisOrder (s : Setting Tracked Why) (visits asked : List Nat) : Option (List (Option Tracked)) :=
  match visits.foldlM (visit (steps s)) =<< start (steps s) with
  | .ok ⟨k, []⟩ => some (asked.map fun pc => (k.frame pc).map (·.more))
  | _ => none

/-- The two orders by hand: 5 before 6; and the other path first, so that 6, 7 and 8 are visited while no
constructor is owed there, and 6 and 7 once more. The same is kept. -/
example : inThisOrder twoOrders [0, 1, 5, 2, 3, 4, 6, 7, 8] [6, 7, 8] =
    some [some ⟨true, []⟩, some ⟨true, [rawThis]⟩, some ⟨false, []⟩] := by decide +kernel
example : inThisOrder twoOrders [0, 1, 2, 3, 4, 6, 7, 8, 5, 6, 7] [6, 7, 8] =
    some [some ⟨true, []⟩, some ⟨true, [rawThis]⟩, some ⟨false, []⟩] := by decide +kernel

/-! ### A call on a slot that is `this` on one path only -/

/-- ```
0  ldarg.2
1  brfalse 4
2  ldarg.0
3  br 5
4  ldarg.1
5  call B::.ctor
6  ldnull
7  throw
```
At 5 the `this` pointer of the call is `this` on one path and an argument on the other. The call is not
refused, and earns nothing (F-333). Author 1's draft refuses it (F-290). -/
def onSomePath (last : List Seen) : Setting Tracked Why :=
  following ctor ([ldarg 2, brfalse 4, ldarg 0, br 5, ldarg 1, callBase] ++ last)

theorem onSomePath_accepted : Accepted (onSomePath [ldnull, throw]) :=
  accepted_of_check (rounds := 10) (fuel := 14) (by decide +kernel)

example : [5, 6].map (componentAt (onSomePath [ldnull, throw]) 14) =
    [some ⟨true, [mayBeRaw]⟩, some ⟨true, []⟩] := by decide +kernel

/-- With a `ret` at 6 it is refused there: a constructor is still owed. -/
example : StopsAt (onSomePath [ret]) 14 6 .returnsWhilePending := by decide +kernel

/-- ```
0  ldarg.1
1  brfalse 6
2  ldarg.0
3  call B::.ctor
4  ldarg.2
5  br 7
6  ldarg.0
7  call B::.ctor
8  ret
```
Each path by itself calls the constructor on `this`. The slot at 7 is `this` on the only path that still
owes a constructor, and an argument on the other. What holds on each path is not kept apart (F-335), so
the call at 7 earns nothing, and the `ret` is refused. -/
example : StopsAt (following ctor
    [ldarg 1, brfalse 6, ldarg 0, callBase, ldarg 2, br 7, ldarg 0, callBase, ret]) 16 8
    .returnsWhilePending := by decide +kernel

/-! ### Handlers -/

/-- ```
0  ldarg.0          // try [0,3)
1  call B::.ctor
2  leave 7
3  pop              // catch handler [3,7)
4  ldarg.0
5  call B::.ctor
6  leave 7
7  ret
```
Each instruction of the protected block arrives at the handler with the component before it (F-313): at
the first two a constructor is owed, and at the `leave` it is not. In the handler `this` is
uninitialized, as the note of §III.1.8.1.4 says, and the second call counts (F-334). Author 2's draft
refuses this method at its `ret`. -/
def constructsAgain : Setting Tracked Why :=
  following ctor [ldarg 0, callBase, leave 7, pop, ldarg 0, callBase, leave 7, ret]
    [⟨0, 3, 3, 4, .catch 7⟩]

theorem constructsAgain_accepted : Accepted constructsAgain :=
  accepted_of_check (rounds := 14) (fuel := 16) (by decide +kernel)

example : [3, 4, 6, 7].map (componentAt constructsAgain 16) =
    [some ⟨true, [neither]⟩, some ⟨true, []⟩, some ⟨false, []⟩, some ⟨false, []⟩] := by decide +kernel

/-- With no call in the handler the method is refused at its `ret`. -/
example : StopsAt (following ctor [ldarg 0, callBase, leave 5, pop, leave 5, ret]
    [⟨0, 3, 3, 2, .catch 7⟩]) 16 5 .returnsWhilePending := by decide +kernel

/-- Where the constructor has been called before the protected block, the handler is entered with `this`
constructed, and the method may return after it (F-337, F-338). -/
example : Accepted (following ctor [ldarg 0, callBase, nop, leave 6, pop, leave 6, ret]
    [⟨2, 2, 4, 2, .catch 7⟩]) :=
  accepted_of_check (rounds := 12) (fuel := 14) (by decide +kernel)

/-- ```
0  leave 4          // try [0,1)
1  ldnull           // finally handler [1,4)
2  starg.s 0
3  endfinally
4  ldarg.0
5  call B::.ctor
6  ret
```
The finally handler is entered with a constructor owed, and may not replace argument 0. If it could, 4
would load what it stored, and nothing kept at 4 would say so: the target of a `leave` has the frame of
the `leave`, and not that of the handler (F-318). Author 2's draft allows the store. -/
example : StopsAt (following ctor [leave 4, ldnull, starg0, endfinally, ldarg 0, callBase, ret]
    [⟨0, 1, 1, 3, .finally⟩]) 14 2 .changesArgument0 := by decide +kernel

/-- Once `this` is constructed a store to argument 0 is allowed, here and in the rule of `starg`. -/
example : Accepted (following ctor [ldarg 0, callBase, ldnull, starg0, ret]) :=
  accepted_of_check (rounds := 6) (fuel := 6) (by decide +kernel)

/-- ```
0  ldarg.0          // try [0,3)
1  call B::.ctor
2  leave 4
3  endfinally       // finally handler [3,4)
4  ret
```
The finally handler is entered with a constructor owed, from 0 and 1. The target of the `leave` has the
frame of the `leave`, where none is owed, and the method may return. If the `endfinally` caused an arrival
at 4 from its own frame, which is another reading of F-318, a constructor would be owed there. -/
def cleansUp : Setting Tracked Why :=
  following ctor [ldarg 0, callBase, leave 4, endfinally, ret] [⟨0, 3, 3, 1, .finally⟩]

example : Accepted cleansUp :=
  accepted_of_check (rounds := 10) (fuel := 12) (by decide +kernel)

example : [3, 4].map (componentAt cleansUp 12) = [some ⟨true, []⟩, some ⟨false, []⟩] := by
  decide +kernel

end Codicil.Method.Marks.Examples
