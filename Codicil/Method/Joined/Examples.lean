import Codicil.Method.Joined
import Codicil.Method.Marks.Examples

/-!
# Methods of real instructions, followed with the rules of the library: examples

Lean's kernel checks each example by evaluation. The examples show what the joined judgments compute,
and not that they read the standard correctly.

* Constructors without a branch, and the places where the rules refuse an uninitialized `this`.
* Two methods of question Y of `docs/differences/method-marks.md`, and its catch block.
* A virtual method called on the result of `ldarg.0`, and on another value.
* An operand that names an address below 0, and why `Certified` asks that there is none.
* A map that lacks a mark, and why `Certified` asks for one mark for each item of each stack.
* A method that the procedure does not settle: it is neither accepted nor rejected.
* Each fact that a rule takes from the component, from the method or from what is given; what is
  given of each kind of operand; and the parts of the joining one at a time.

**Every instruction here is given length 1**, a branch and a call included, so that the instructions
are at 0, 1, 2 and so on. No real method is encoded so. Nothing in the judgments reads the length but
through the address of the next instruction.

The test for verifier-assignable-to that the merge takes is a list (`test`). Three examples check it for
each pair of the types in it. It is not right for every pair of types, so `TestRight` is not claimed of
these methods. Where one is accepted, it is by following every order.
-/

namespace Codicil.Method.Joined.Examples

open Codicil Codicil.Types
open Codicil.Method.Marks (Tracked Mark)
open Codicil.Method.Marks.Examples (ctor ordinary static rawThis result0 mayBeRaw neither)
open Codicil.Method.Whole.Examples (oneOf ordersWithin landings visits accepted_of_orders mem_orders
  landAll_arrive outcomes_within visitsWithin testBy)
open Codicil.Numeric (int32 int64 nativeInt)

/-! ## The program

System.Object is 0. The class `C` (5) extends `B` (6), which extends System.Object. `I` (7) is an
interface, and `D` (9) a delegate type. -/

def root : Ty := .named .classType 0 .nil
def C : Ty := .named .classType 5 .nil
def B : Ty := .named .classType 6 .nil
def I : Ty := .named .iface 7 .nil
def D : Ty := .named .delegate 9 .nil

def program : Program where
  objectName := 0
  arrayName := 1
  valueName := 2
  enumName := 3
  listName := 4
  extendsAt n _ := match n with
    | 0 => none
    | 3 => some (.named .classType 2 .nil)
    | 5 => some B
    | _ => some root
  implementsAt _ := []
  variance n := if n = 4 then [.invariant] else []
  constraints _ := []

/-- A measure that decreases along the base classes of the program. -/
def height : Height program where
  depth t :=
    match t with
    | .named .classType 0 _ | .named .delegate 0 _ => 0
    | .named _ 3 _ | .named _ 5 _ => 2
    | .named .. => 1
    | _ => 3
  decreases := by
    intro t b h
    cases t with
    | named k n a =>
      match n with
      | 0 | 1 | 2 | 3 | 4 | 5 | n + 6 =>
        cases k <;> simp [directBase, program, root, B] at h <;> subst h <;> simp
    | boxed v =>
      cases v <;> simp [directBase, program] at h <;>
        first | (subst h; simp) | (obtain ⟨_, rfl⟩ := h; simp)
    | array s e => simp [directBase, program] at h; subst h; simp
    | _ => simp [directBase] at h

/-- The types above each type of the program that meets another in these methods. -/
def above : List (Ty × List Ty) := [(C, [B, root]), (B, [root]), (root, []), (.null, [C, B, root])]

/-- The test for the merge. -/
def test : Ty → Ty → Bool := testBy above

/-- For each two types of the list the test agrees with the procedure that decides
verifier-assignable-to. -/
example : ∀ s ∈ above.map (·.1), ∀ t ∈ above.map (·.1),
    Types.Decide.decide program .working 40 (.ver s t) =
      if test s t then .holds else .doesNotHold := by decide
/-- That no class of the list is verifier-assignable-to null follows from the laws of the relation too, without
the procedure. -/
example : ∀ s ∈ [C, B, root], test s .null = false ∧ ¬ Verifier program s .null := fun s hs =>
  ⟨(by decide : ∀ s ∈ [C, B, root], test s .null = false) s hs, fun h =>
    absurd (region_list program [C, B, root] (by decide) (by decide) (by decide) (by decide) h hs)
      (by decide)⟩
/-- So does that null is verifier-assignable-to null. -/
example : test .null .null = true ∧ Verifier program .null .null := ⟨by decide, .equal⟩

/-! ## The methods

Each token names one thing. `calleeOf` answers for the methods that a `call` names, and `ctorOf` for the
constructors that a `newobj` names; where both answer, for 1, 2 and 3, it is for the same constructor.

| Token | It names |
|---|---|
| 1 | the constructor of `B`, the base class, without parameters |
| 2 | a constructor of `C`, other than the method checked |
| 3 | the constructor of `C` with two parameters of type `C`: the method checked, where that is a constructor |
| 4 | `V`, a virtual method of `C`, not final, that returns a `C` |
| 5 | `S`, a static method that takes a `C` |
| 6 | a static method that takes and returns nothing |
| 7 | a static virtual method of `I` |
| 8 | the class `C` |
| 9 | an init-only field of `C`, of type `C` |
| 10 | a static one |
| 11 | the constructor of the delegate type `D` |
| 12 | `V2`, as `V`, that takes a `C` |
| 13 | a constructor of `C` that takes a `C` |
-/

def calleeOf : Nat → Option Calls.Callee
  | 1 => some { Call.Examples.onInstance B with isChainConstructor := true }
  | 2 => some { Call.Examples.onInstance C with isChainConstructor := true }
  | 3 => some { Call.Examples.onInstance C [C, C] with isChainConstructor := true }
  | 4 => some { Call.Examples.onInstance C [] C with isVirtual := true }
  | 5 => some (Call.Examples.static [C])
  | 6 => some (Call.Examples.static [])
  | 7 => some { Call.Examples.static [] with owner := some I, isVirtual := true }
  | 12 => some { Call.Examples.onInstance C [C] C with isVirtual := true }
  | _ => none

/-- For `newobj`. The constructor of the delegate type is given with no parameters: the rule fixes the
two that it has. -/
def ctorOf : Nat → Option Objects.Ctor
  | 1 => some ⟨B, [], true, false, true⟩
  | 2 => some ⟨C, [], true, false, true⟩
  | 3 => some ⟨C, [C, C], true, false, true⟩
  | 11 => some ⟨D, [], true, false, true⟩
  | 13 => some ⟨C, [C], true, false, true⟩
  | _ => none

/-- Where both answer, they say the same of the class and of the parameters, and the rule of `call` is
given that the method is a constructor of the own class or of its base class. -/
example : ∀ t ∈ List.range 20, ∀ m ∈ calleeOf t, ∀ c ∈ ctorOf t,
    m.owner = some c.owner ∧ m.params = c.params ∧ m.isChainConstructor = true := by decide

/-- How the method of a token stands to the method checked, which `declared` describes. Token 3 is that
method only where it is a constructor; in any other method it is one more constructor of `C`. -/
def standing (declared : Declared) : Nat → Standing
  | 1 => .constructorOfBase
  | 2 | 13 => .constructorOfOwn false
  | 3 => .constructorOfOwn declared.instanceConstructor
  | _ => .other

def typeOf : Nat → Option Ty
  | 8 => some C
  | _ => none

def fieldOf : Nat → Option Objects.Field
  | 9 => some { Stfld.Examples.initOnly with owner := C, type := C }
  | 10 => some { Stfld.Examples.initOnlyStatic with owner := C, type := C }
  | _ => none

/-- A token names something where a lookup answers for it. -/
def names (t : Nat) : Bool :=
  (typeOf t).isSome || (fieldOf t).isSome || (calleeOf t).isSome || (ctorOf t).isSome

-- These are the tokens of the table.
example : (List.range 20).filter names = (List.range 14).drop 1 := by decide

/-- A method with this code and these arguments, argument 0 first. Its local variable 0 is of type `C`,
and 1 is an int64. It returns nothing. -/
def method (code : List Op) (args : List Ty) (table : Exceptions.Table Nat) : Codicil.Method where
  program := program
  reading := .working
  nullable := fun _ => none
  byrefLike := fun _ => false
  stringName := 30
  handles := Ldtoken.Examples.handles
  args := args
  locals := [C, int64]
  localsInit := true
  returns := .void
  returnsByrefLike := false
  writesArgument0 := false
  code := ⟨List.range code.length, code.length⟩
  table := table
  interior := []
  nextOf pc := pc + 1
  kindOf
    | 8 => .typeDef
    | 9 | 10 => .fieldDef
    | _ => .methodDef
  typeOf := typeOf
  fieldOf := fieldOf
  ctorOf := ctorOf
  invokeOf _ := Newobj.Examples.plain
  calleeOf := calleeOf
  stringLiteral _ := false
  names := names

/-- The method as this module takes it. No instruction has a prefix. The procedure is given fuel 40. The
instructions stand in an instance constructor of `C`, the class of both fields, exactly where the method
is declared as one. -/
def input (declared : Declared) (code : List Op) (table : Exceptions.Table Nat := []) : Input where
  method := method code [C, C, C] table
  instrs pc := code[pc]?.map (⟨[], ·⟩)
  declared := declared
  maxStack := 8
  standing := standing declared
  implementsInterface := fun _ => false
  inTypeInitializer := fun _ => false
  inInstanceConstructor := fun _ => declared.instanceConstructor
  fuel := 40
  height := height
  test := test

/-- The same with prefixes on the instruction at `pc`. -/
def prefixed (x : Input) (pc : Nat) (ps : List Slice.Prefix) : Input :=
  { x with instrs := fun a => (x.instrs a).map fun i => if a = pc then { i with prefixes := ps } else i }

/-- A constructor of `C`, a static method and an instance method of `C`. -/
def constructor (code : List Op) (table : Exceptions.Table Nat := []) : Input := input ctor code table
def staticMethod (code : List Op) : Input := input static code
def instanceMethod (code : List Op) : Input := input ordinary code

/-- The offset from the instruction at `pc` to `target`. -/
def to (pc target : Nat) : Int := (target : Int) - (pc + 1)
def br (pc target : Nat) : Op := .br .long (to pc target)
def brfalse (pc target : Nat) : Op := .brfalse .long (to pc target)
def leave (pc target : Nat) : Op := .leave .long (to pc target)

/-- `call B::.ctor`. -/
def callBase : Op := .call 1

/-! ## What following a method shows -/

/-- Two answers are compared, or the refusals. -/
@[instance_reducible, local instance] def exceptEq {E A : Type} [DecidableEq E] [DecidableEq A] :
    DecidableEq (Except E A)
  | .ok a, .ok b => decidable_of_iff (a = b) (by simp)
  | .error a, .error b => decidable_of_iff (a = b) (by simp)
  | .ok _, .error _ | .error _, .ok _ => .isFalse fun h => nomatch h

/-- The frame that is kept at an address when the method has been followed to an end. -/
def frameAt (x : Input) (fuel pc : Nat) : Option (Frame Ty Tracked) :=
  match solve x fuel with
  | .ok (.checked (.kept k)) => k.frame pc
  | _ => none

/-- The solver keeps frames. -/
def keeps (x : Input) (fuel : Nat) : Bool :=
  match solve x fuel with
  | .ok (.checked (.kept _)) => true
  | _ => false

/-- Then the method has a certificate. -/
theorem certified_of_keeps {x : Input} {fuel : Nat} (h : keeps x fuel = true) :
    ∃ k, Certified x k := by
  unfold keeps at h
  split at h
  · exact ⟨_, solve_certified (by assumption)⟩
  · cases h

/-- The solver is stopped at the instruction at `pc`, whose rule fails exactly these clauses. -/
def StopsAt (x : Input) (fuel pc : Nat) (cs : List Clause) : Prop :=
  solve x fuel = .ok (.checked (.stopped (.refused (.instruction pc) (.rule (.failed cs)))))

instance (x : Input) (fuel pc : Nat) (cs : List Clause) : Decidable (StopsAt x fuel pc cs) :=
  inferInstanceAs (Decidable (_ = _))

theorem StopsAt.rejected {x : Input} {fuel pc : Nat} {cs : List Clause} (h : StopsAt x fuel pc cs) :
    Rejected x := solve_stopped h rfl

/-- What following the method leads to from `new`, in every order, beside what was `found` before.
Nothing rests on this list being complete: `ordersWithin` checks that it is closed. -/
def search (x : Input) :
    (rounds : Nat) → (found new : List (Work (Frame Ty Tracked))) → List (Work (Frame Ty Tracked))
  | 0, found, _ => found
  | n + 1, found, new =>
    let next := (new.flatMap fun w => w.todo.flatMap fun pc =>
      (visits (Whole.steps (setting x)) w pc).filterMap Except.toOption).eraseDups.filter
        (!found.contains ·)
    search x n (found ++ next) next

/-- The same from the entry of the method. -/
def searched (x : Input) (rounds : Nat) : List (Work (Frame Ty Tracked)) :=
  let S := Whole.steps (setting x)
  let first := (landings S .entry ⟨[], []⟩ S.entry).filterMap Except.toOption
  search x rounds first first

/-- No operand names an address below 0; every order of the visits and of the arrivals is followed, and
none is stopped; and one of them ends. -/
def acceptedBy (x : Input) (rounds fuel : Nat) : Bool :=
  (belowZero x).isEmpty && (Whole.lexicalFaults (given x)).isEmpty &&
    ordersWithin (Whole.steps (setting x)) (searched x rounds) &&
    match Method.solve (Whole.steps (setting x)) fuel with
    | .kept _ => true
    | _ => false

/-- Then the method is accepted in every order. -/
theorem accepted_of_check {x : Input} {rounds fuel : Nat} (h : acceptedBy x rounds fuel = true) :
    Accepted x := by
  simp only [acceptedBy, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  split at h3
  · rename_i k e
    exact ⟨h0, accepted_of_orders (s := setting x) h1 h2 e⟩
  · cases h3

/-! ## Constructors without a branch -/

/-- ```
0  ldarg.0
1  call B::.ctor
2  ret
```
The usual constructor. -/
def usual : Input := constructor [.ldarg 0, callBase, .ret]

/-- It is followed to an end. At 1 a constructor is owed, and the item on the stack is an uninitialized
`this`; at 2 none is owed. -/
example : (List.range 3).map (frameAt usual 4) =
    [some ⟨⟨[]⟩, ⟨true, []⟩⟩, some ⟨⟨[C]⟩, ⟨true, [rawThis]⟩⟩, some ⟨⟨[]⟩, ⟨false, []⟩⟩] := by
  decide +kernel

/-- It is accepted in every order. -/
theorem usual_accepted : Accepted usual :=
  accepted_of_check (rounds := 4) (fuel := 4) (by decide +kernel)

example : ¬ Rejected usual := fun h => not_accepted_and_rejected _ ⟨usual_accepted, h⟩

/-- Three visits are needed. -/
example : keeps usual 3 = true ∧ keeps usual 2 = false := by decide +kernel

/-- A constructor that calls none is refused at its `ret`, by the clause that reads
`constructorPending`. -/
theorem noCall_stops : StopsAt (constructor [.ret]) 4 0 [.ret .constructed] := by decide +kernel
example : Rejected (constructor [.ret]) := noCall_stops.rejected

/-- In an ordinary method the same `ret` is accepted. -/
example : Accepted (instanceMethod [.ret]) :=
  accepted_of_check (rounds := 2) (fuel := 2) (by decide +kernel)

/-- ```
0  ldarg.0
1  ldarg.1
2  ldarg.2
3  call C::.ctor(C, C)
4  ret
```
A constructor that calls itself, with its own two arguments. The call passes: `this` lies beneath the
arguments, and each argument suits its parameter. But a call of the method itself does not count, so that
a constructor is still owed and the `ret` is refused (F-332). -/
def callsItself : Input := constructor [.ldarg 0, .ldarg 1, .ldarg 2, .call 3, .ret]

theorem callsItself_stops : StopsAt callsItself 6 4 [.ret .constructed] := by decide +kernel
example : Rejected callsItself := callsItself_stops.rejected

/-- One that calls a different constructor of its class is accepted. -/
example : Accepted (constructor [.ldarg 0, .call 2, .ret]) :=
  accepted_of_check (rounds := 4) (fuel := 4) (by decide +kernel)

/-- `ldarg.0; dup; call B::.ctor; pop; ret` is refused at its `dup` (F-117). -/
example : StopsAt (constructor [.ldarg 0, .dup, callBase, .pop, .ret]) 6 1 [.dup .early] := by
  decide +kernel

/-- Once `this` is constructed it may be duplicated. -/
example : Accepted (constructor [.ldarg 0, callBase, .ldarg 0, .dup, .pop, .pop, .ret]) :=
  accepted_of_check (rounds := 8) (fuel := 8) (by decide +kernel)

/-- `ldarg.0; stloc.0` is refused at the store (F-110). -/
example : StopsAt (constructor [.ldarg 0, .stloc 0, .ldarg 0, callBase, .ret]) 6 1
    [.stloc .sourceThis] := by decide +kernel

/-! ## Question Y of `docs/differences/method-marks.md` -/

/-- Its first method: a call after the meeting (F-334).
```
0  ldarg.1
1  brfalse 4
2  ldarg.0
3  call B::.ctor
4  ldarg.0
5  call B::.ctor
6  ret
``` -/
def laterCall : Input :=
  constructor [.ldarg 1, brfalse 1 4, .ldarg 0, callBase, .ldarg 0, callBase, .ret]

/-- At 4 a constructor is owed, on one of the two paths; at 6 none is. -/
example : [4, 5, 6].map (frameAt laterCall 12) =
    [some ⟨⟨[]⟩, ⟨true, []⟩⟩, some ⟨⟨[C]⟩, ⟨true, [rawThis]⟩⟩, some ⟨⟨[]⟩, ⟨false, []⟩⟩] := by
  decide +kernel

theorem laterCall_accepted : Accepted laterCall :=
  accepted_of_check (rounds := 9) (fuel := 12) (by decide +kernel)

/-- Its second method, the catch block that makes the call again (F-313, F-334).
```
0  ldarg.0          // try [0,3)
1  call B::.ctor
2  leave 7
3  pop              // catch handler [3,7), of the class C
4  ldarg.0
5  call B::.ctor
6  leave 7
7  ret
``` -/
def constructsAgain : Input :=
  constructor [.ldarg 0, callBase, leave 2 7, .pop, .ldarg 0, callBase, leave 6 7, .ret]
    [⟨0, 3, 3, 4, .catch 8⟩]

/-- The handler is entered with the exception object, which has neither mark, and with a constructor
owed. -/
example : [3, 7].map (frameAt constructsAgain 16) =
    [some ⟨⟨[C]⟩, ⟨true, [neither]⟩⟩, some ⟨⟨[]⟩, ⟨false, []⟩⟩] := by decide +kernel

/-- It is accepted in every order. Each instruction of the protected block arrives at the handler too, so
that there are more orders than for the method before it: following leads to 177 lists of what is kept
and what waits. -/
theorem constructsAgain_accepted : Accepted constructsAgain :=
  accepted_of_check (rounds := 9) (fuel := 16) (by decide +kernel)

/-- Its third method: the constructed `this` stored after the meeting (F-336).
```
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
``` -/
def onePath : Input :=
  constructor [.ldarg 1, brfalse 1 6, .ldarg 0, callBase, .ldarg 0, br 5 7, .ldnull, .stloc 0, .ldnull,
    .throw]

/-- At 7 a constructor is owed on the path from 6, and the item is `this`, constructed, on the path from
5. It is an uninitialized `this` on neither, and may be stored. `C` and null have merged to `C`. -/
example : frameAt onePath 16 7 = some ⟨⟨[C]⟩, ⟨true, [neither]⟩⟩ := by decide +kernel

/-- It is followed to an end, and has a certificate. That it is accepted in every order is not checked
here: following it leads to 570 lists of what is kept and what waits, and the kernel takes minutes over
them. -/
example : ∃ k, Certified onePath k := certified_of_keeps (fuel := 16) (by decide +kernel)

/-! ## A virtual method, not final, called by `call` (F-330) -/

/-- `ldarg.0; call instance C::V; pop; ret` in a static method. The call passes the clause that asks for
the result of `ldarg.0`, although argument 0 is no `this`. -/
def onArgument0 : Input := staticMethod [.ldarg 0, .call 4, .pop, .ret]

theorem onArgument0_accepted : Accepted onArgument0 :=
  accepted_of_check (rounds := 5) (fuel := 5) (by decide +kernel)

/-- What the call puts is not the result of `ldarg.0`. -/
example : [1, 2].map (frameAt onArgument0 5) =
    [some ⟨⟨[C]⟩, ⟨false, [result0]⟩⟩, some ⟨⟨[C]⟩, ⟨false, [neither]⟩⟩] := by decide +kernel

/-- On a value that `ldarg.1` loads the call is refused, by that clause. -/
example : StopsAt (staticMethod [.ldarg 1, .call 4, .pop, .ret]) 5 1 [.call .argument0] := by
  decide +kernel

/-- So it is on the result of `ldarg.0` where the body stores to argument 0 or takes its address, here at
an address that no path reaches (F-339). -/
example : ∀ op ∈ [Op.starg 0, .ldarga 0],
    StopsAt (staticMethod [.ldarg 0, .call 4, .pop, .ret, .ldnull, op, .ret]) 5 1
      [.call .argument0] := by decide +kernel

/-- A store to another argument does not matter: the method is followed to an end. What the
given method says of `writesArgument0`, and of an address within a sequence that creates a delegate, is not
read. -/
example : keeps (staticMethod [.ldarg 0, .call 4, .pop, .ldnull, .starg 1, .ret]) 7 = true := by
  decide +kernel
example :
    let x := staticMethod [.ldarg 0, .call 4, .pop, br 3 4, .ret]
    keeps { x with method := { x.method with writesArgument0 := true, interior := [4] } } 6 = true := by
  decide +kernel

/-- The `this` pointer of the call lies beneath its arguments: `V2` takes one. -/
example : keeps (staticMethod [.ldarg 0, .ldarg 1, .call 12, .pop, .ret]) 6 = true ∧
    StopsAt (staticMethod [.ldarg 1, .ldarg 0, .call 12, .pop, .ret]) 6 2 [.call .argument0] := by
  decide +kernel

/-! ## An operand that names an address below 0 -/

/-- `br` at 0, to 4 below 0. The solver says so, and the method is rejected. -/
theorem below_solve : solve (instanceMethod [.br .long (-5)]) 4 = .error [0] := by decide +kernel
example : Rejected (instanceMethod [.br .long (-5)]) := solve_below below_solve

/-- One of the offsets of a `switch` is enough. The others still name targets. -/
example :
    let x := instanceMethod [.ldcI4 0, .switch [0, -3, 0], .ret]
    solve x 4 = .error [1] ∧ (decoded x 1).map (·.targets) = some [2, 2] := by decide +kernel

/-- An offset that names the address 0 is not below 0, and the least that is names -1. -/
example : targetOf 2 (-2) = some 0 ∧ targetOf 2 (-3) = none ∧ targetOf 2 3 = some 5 := by decide
/-- `nop; br 0`: a loop without end, followed to an end in two visits. -/
example : keeps (instanceMethod [.nop, br 1 0]) 2 = true := by decide +kernel

/-- `ret`, and then a branch that no path reaches, whose offset names an address below 0. -/
def strayBranch : Input := instanceMethod [.ret, .br .long (-5)]

/-- The judgment on control flow alone is given no target for that branch, and passes it: a map with the
entry frame at 0 is a certificate of the setting. -/
theorem strayBranch_whole :
    Whole.Certified (setting strayBranch) [(0, ⟨⟨[]⟩, ⟨false, []⟩⟩)] :=
  Whole.solve_certified (fuel := 1) (by decide +kernel)

/-- That map is not `Certified`, and nor is any other. So the first part of `Certified` is needed; and so
is that of `Accepted`, since the setting is accepted in every order. -/
theorem strayBranch_not : ∀ k, ¬ Certified strayBranch k := fun _ h =>
  absurd h.1 (by decide +kernel)
theorem strayBranch_rejected : Rejected strayBranch :=
  solve_below (fuel := 0) (as := [1]) (by decide +kernel)
example : Whole.Accepted (setting strayBranch) ∧ ¬ Accepted strayBranch :=
  ⟨accepted_of_orders (ws := searched strayBranch 2) (n := 1) (k := [(0, ⟨⟨[]⟩, ⟨false, []⟩⟩)])
      (by decide +kernel) (by decide +kernel) (by decide +kernel),
    fun h => not_accepted_and_rejected _ ⟨h, strayBranch_rejected⟩⟩

/-- A branch to an address where no instruction begins is another fault: it breaks a condition that reads
no frame. -/
theorem lexical_solve : solve (instanceMethod [br 0 7, .ret]) 4 =
    .ok (.lexical [.failed 0 [.targetsBegin]]) := by decide +kernel
example : Rejected (instanceMethod [br 0 7, .ret]) := solve_lexical lexical_solve

/-! ## A map that lacks a mark -/

/-- `ldarg.0; throw` in a constructor. -/
def throwsThis : Input := constructor [.ldarg 0, .throw]

/-- The `throw` is refused, by the clause that refuses an uninitialized `this`. -/
theorem throwsThis_stops : StopsAt throwsThis 4 1 [.throw .initialized] := by decide +kernel
example : Rejected throwsThis := throwsThis_stops.rejected

/-- The entry frame at 0; and at 1 a stack with one item, a constructor owed, and no mark. -/
def noMark : Kept (Frame Ty Tracked) := [(0, ⟨⟨[]⟩, ⟨true, []⟩⟩), (1, ⟨⟨[C]⟩, ⟨true, []⟩⟩)]

/-- It is a certificate of the setting: the arrival at 1, whose item is marked, leaves the frame without a
mark as it is, and the rule of `throw` reads the item there as no uninitialized `this`. -/
theorem noMark_whole : Whole.Certified (setting throwsThis) noMark :=
  (Whole.certified_iff_certify _ _).2 (by decide +kernel)

/-- It is not `Certified`, since the frame at 1 has one item and no mark. No operand names an address
below 0, so that it is the third part of `Certified` that fails. -/
theorem noMark_not : belowZero throwsThis = [] ∧ ¬ Certified throwsThis noMark :=
  ⟨by decide +kernel, fun h => absurd (h.2.2 1 _ rfl) (by unfold InStep; decide)⟩

/-! ## A store that the procedure shows to be wrong, and one that it does not settle -/

/-- `ldc.i4.0; stloc.1; ret`, where the local variable is an int64. -/
def numbersStore : Input := instanceMethod [.ldcI4 0, .stloc 1, .ret]

/-- The procedure shows that an int32 is not verifier-assignable-to int64. So the store is refused by a clause
of its rule, and the method is rejected. -/
example : Types.Decide.decide program .working 40 (.ver int32 int64) = .doesNotHold := by decide
theorem numbersStore_stops : StopsAt numbersStore 4 1 [.stloc .verifiable] := by decide +kernel
example : Rejected numbersStore := numbersStore_stops.rejected

/-- An array of int32 of rank 1 that is no vector. -/
def numbers : Ty := .array (.general 1) int32

/-- `ldarg.1; stloc.1; ret`, where the argument is that array and the local variable is of the interface
type `I`. -/
def unsettledStore : Input :=
  let x := instanceMethod [.ldarg 1, .stloc 1, .ret]
  { x with method := { x.method with args := [C, numbers], locals := [C, I] } }

/-- The procedure does not settle whether the array is verifier-assignable-to the interface. -/
def unsettledStop : Stop (Frame Ty Tracked) (Whole.Refusal Why) :=
  .refused (.instruction 1) (.rule (.undecided (.ver numbers I)))

theorem unsettledStore_solve : solve unsettledStore 4 = .ok (.checked (.stopped unsettledStop)) := by
  decide +kernel

example : Types.Decide.decide program .working 40 (.ver numbers I) = .undecided := by decide +kernel

section Stops

variable {Fr E : Type} [DecidableEq Fr] [DecidableEq E]

/-- The beginning, and every visit from one of these `Work`s, in every order of the arrivals, gives one
of them or one of these stops. -/
def ordersOr (S : Steps Fr E) (ws : List (Work Fr)) (sts : List (Stop Fr E)) : Bool :=
  (landings S .entry ⟨[], []⟩ S.entry).all (oneOf ws sts) &&
    ws.all fun w => w.todo.all fun pc => (visits S w pc).all (oneOf ws sts)

/-- Then these are the only stops, in every order of the visits and of the arrivals. -/
theorem stops_within {S S' : Steps Fr E} (hr : Whole.Reordered S S') {ws : List (Work Fr)}
    {sts : List (Stop Fr E)} (h : ordersOr S ws sts = true) {st : Stop Fr E}
    (r : Runs S' (.stopped st)) : st ∈ sts := by
  simp only [ordersOr, Bool.and_eq_true, List.all_eq_true] at h
  have within : visitsWithin S' ws sts = true := by
    simp only [visitsWithin, Bool.and_eq_true, List.all_eq_true]
    constructor
    · unfold start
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
    · intro w hw pc hp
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
  rcases outcomes_within within r with ⟨_, _, _, e⟩ | ⟨_, m, e⟩
  · cases e
  · cases e; exact m

end Stops

/-- The method is not rejected, since that stop is the only one in every order; and it is not accepted.
The judgment of `Codicil/Method/Whole.lean` that counts every stop does reject it. -/
theorem unsettledStore_neither : ¬ Rejected unsettledStore ∧ ¬ Accepted unsettledStore ∧
    Whole.Rejected (setting unsettledStore) := by
  have hs : Whole.Rejected (setting unsettledStore) :=
    Whole.solve_rejected (solve_ok unsettledStore_solve).2
  refine ⟨?_, fun h => Whole.not_accepted_and_rejected _ ⟨h.2, hs⟩, hs⟩
  rintro (h | h | ⟨st, ⟨S', hr, r⟩, hu⟩)
  · exact h (by decide +kernel)
  · exact h ((Whole.lexical_iff_faults _).2 (by decide +kernel))
  · have m := stops_within (ws := searched unsettledStore 3) (sts := [unsettledStop]) hr
      (by decide +kernel) r
    rw [List.mem_singleton.1 m] at hu
    cases hu

/-! ## What the judgment on control flow is given -/

/-- The maximum stack is that of the input: 1 is enough for the usual constructor, and with 0 the arrival
at 1 is refused by a tree. Such a stop makes the method rejected. -/
theorem noStack_solve : solve { usual with maxStack := 0 } 4 =
    .ok (.checked (.stopped (.arrivalRefused (.instruction 0) 1 ⟨⟨[C]⟩, ⟨true, [rawThis]⟩⟩ none
      (.clauses [.maxStack])))) := by decide +kernel
example : Rejected { usual with maxStack := 0 } := solve_stopped noStack_solve rfl
example : keeps { usual with maxStack := 1 } 4 = true := by decide +kernel

/-- `localsinit` is that of the method. -/
example : solve { usual with method := { usual.method with localsInit := false } } 4 =
    .ok (.checked (.stopped (.refused .entry (.clauses [.localsInit])))) := by decide +kernel

/-! ## The facts that the rules take, one at a time

Each method is refused for the one fact that is named, or is followed to an end for it. `keeps` shows the
second, and not that the method is accepted in every order. The facts
`constructorPending`, `topIsUninitThis` and `receiverIsArgument0` have examples above. -/

/-- `argument0IsUninitThis`: while a constructor is owed, argument 0 may not be stored to (F-108), and
its address may not be taken (F-104). -/
example : StopsAt (constructor [.ldnull, .starg 0, .ret]) 4 1 [.starg .early] := by decide +kernel
example : StopsAt (constructor [.ldarga 0, .pop, .ret]) 4 0 [.ldarga .early] := by decide +kernel

/-- `belowIsUninitThis`: `ldarg.0; ldnull; ceq`. -/
example : StopsAt (constructor [.ldarg 0, .ldnull, .ceq, .pop, .ret]) 6 2 [.ceq .initialized] := by
  decide +kernel

/-- `thirdIsUninitThis`: `ldarg.0; ldc.i4.0; ldnull; stelem.ref`. `C` is no array, which is another
clause; it alone fails in an ordinary method. -/
example : StopsAt (constructor [.ldarg 0, .ldcI4 0, .ldnull, .stelem, .ret]) 6 3
      [.stelem .initialized, .stelem .array] ∧
    StopsAt (instanceMethod [.ldarg 0, .ldcI4 0, .ldnull, .stelem, .ret]) 6 3 [.stelem .array] := by
  decide +kernel

/-- `argumentIsUninitThis`: `this` as the argument of a static method; of a virtual one, `V2`, called by
`callvirt` on the value of `ldarg.1`; and of a constructor that `newobj` calls. -/
example : StopsAt (constructor [.ldarg 0, .call 5, .ret]) 4 1 [.call (.calls .initialized)] := by
  decide +kernel
example : StopsAt (constructor [.ldarg 1, .ldarg 0, .callvirt 12, .pop, .ret]) 6 2
    [.callvirt (.calls .initialized)] := by decide +kernel
example : StopsAt (constructor [.ldarg 0, .newobj 13, .pop, .ret]) 5 1 [.newobj .initialized] := by
  decide +kernel

/-- `receiverIsUninitThis`: a method that is no constructor, called on `this`. -/
example : StopsAt (constructor [.ldarg 0, .call 4, .pop, .ret]) 5 1 [.call .chain] := by
  decide +kernel

/-- `nextIsRet`: after `tail.` it is read whether the next instruction is `ret`. Where it is not, the
condition on the prefix that reads no frame fails first, and the method is not followed. The rule by
itself refuses the call too, by its own clause. -/
example : keeps (prefixed (staticMethod [.call 6, .ret]) 0 [.tail]) 4 = true := by decide +kernel
example :
    let x := prefixed (staticMethod [.call 6, .nop, .ret]) 0 [.tail]
    (facts x 0 ⟨[.tail], .call 6⟩ ⟨⟨[]⟩, ⟨false, []⟩⟩).nextIsRet = false ∧
    rule x 0 ⟨[.tail], .call, [], 1⟩ ⟨⟨[]⟩, ⟨false, []⟩⟩ =
      .error (.failed [.call (.calls .tailRet)]) ∧
    solve x 4 = .ok (.lexical [.failed 0 [.tailThenRet]]) := by decide +kernel

/-- `implementsInterface`, which is given: `constrained. C call I::…`, a static virtual method. The
program does not say that `C` implements `I`. In the second part the fact is given against the program, to
show the clause; and it is given at 0 alone, to show that it is read at the address of the call. -/
example :
    let x := prefixed (staticMethod [.call 7, .ret]) 0 [.constrained 8]
    StopsAt x 4 0 [.call .implementor] ∧
      keeps { x with implementsInterface := fun pc => pc == 0 } 4 = true := by decide +kernel

/-- `inInstanceConstructor`, which is given: a store to an init-only field of `this`, which may come
before the call of the constructor. It is followed to an end as it is declared. -/
def storesField : Input :=
  constructor [.ldarg 0, .ldarg 1, .stfld 9, .ldarg 0, callBase, .ret]

example : keeps storesField 7 = true := by decide +kernel

/-- Here the fact is given against the declaration, to show the clause: the instructions are said to stand
in a type initializer, and in no instance constructor. Then the fact is given at 2 alone, which no method
has, to show that it is read at the address of the store. -/
example : StopsAt { storesField with
      inInstanceConstructor := fun _ => false, inTypeInitializer := fun _ => true } 7 2
      [.stfld .initializer] ∧
    keeps { storesField with inInstanceConstructor := fun pc => pc == 2 } 7 = true := by
  decide +kernel

/-- `inTypeInitializer`, which is given: the same for a static field, in a static method. In the first part
`inInstanceConstructor` is given against the declaration, to show the clause. In the second
`inTypeInitializer` is given at 2 alone, to show that it is read at the address of the store; that is
against the declaration too, since a type initializer takes no arguments and this method has three. -/
example :
    let x := staticMethod [.ldarg 0, .ldarg 1, .stfld 10, .ret]
    StopsAt { x with inInstanceConstructor := fun _ => true } 5 2 [.stfld .initializer] ∧
      keeps { x with inTypeInitializer := fun pc => pc == 2 } 5 = true := by decide +kernel

/-- `sequence`: no instruction of the first slice loads a function, so that a delegate is never created
here. The other conditions hold. The constructor takes two items, although it is given with no
parameters. -/
def createsDelegate : Input := staticMethod [.ldnull, .ldcI4 0, .conv .i, .newobj 11, .pop, .ret]

example : StopsAt createsDelegate 7 3 [.newobj .sequence] := by decide +kernel
example (stack : List Ty) : counts createsDelegate stack (.newobj 11) = (2, 1) ∧
    counts createsDelegate stack (.newobj 13) = (1, 1) := ⟨rfl, rfl⟩

/-- `newobj` of a constructor that is no delegate's: followed to an end. -/
example : keeps (staticMethod [.ldarg 0, .newobj 13, .pop, .ret]) 5 = true := by decide +kernel

/-! ## What is given of an operand

The judgment `method-marks` reads no more of these than the number of an argument for `ldarg`, `ldarga`
and `starg`, and whether a method called has a `this` and how it stands. The rest is given and not
read, so that no method shows it. -/

example (x : Input) (n : Nat) :
    [Op.ldarg n, .ldarga n, .starg n].map (operand x) = List.replicate 3 (.argument n) ∧
    [Op.ldloc n, .ldloca n, .stloc n].map (operand x) = List.replicate 3 (.localVariable n) :=
  ⟨rfl, rfl⟩
example : [Op.call 1, .call 2, .call 3, .call 4, .call 5, .callvirt 4, .newobj 1, .newobj 13].map
      (operand usual) =
    [ .method ⟨true, false, false, .constructorOfBase⟩
    , .method ⟨true, false, false, .constructorOfOwn false⟩
    , .method ⟨true, false, false, .constructorOfOwn true⟩
    , .method ⟨true, true, false, .other⟩, .method ⟨false, false, false, .other⟩
    , .method ⟨true, true, false, .other⟩, .method ⟨true, false, false, .constructorOfBase⟩
    , .method ⟨true, false, false, .constructorOfOwn false⟩ ] := by decide
-- In a method that is no constructor, token 3 is not the method checked.
example : operand onArgument0 (.call 3) = .method ⟨true, false, false, .constructorOfOwn false⟩ := rfl
-- A token that names no method, and an instruction whose operand is not given.
example : [Op.call 99, .callvirt 99, .newobj 99, .dup, .ldcI4 0].map (operand usual) =
    List.replicate 5 .other := by decide

/-! ## The rule by itself -/

/-- A branch: the frame for the next instruction and the one for the target each have the component
after the instruction. -/
example : rule laterCall 1 ⟨[], .brfalse, [4], 2⟩ ⟨⟨[C]⟩, ⟨true, [neither]⟩⟩ =
    .ok ⟨some ⟨⟨[]⟩, ⟨true, []⟩⟩, [(4, ⟨⟨[]⟩, ⟨true, []⟩⟩)]⟩ := by decide +kernel

/-- `leave` takes the whole stack, and no mark is left. -/
example : rule constructsAgain 2 ⟨[], .leave, [7], 3⟩ ⟨⟨[C, C]⟩, ⟨true, [rawThis, mayBeRaw]⟩⟩ =
    .ok ⟨none, [(7, ⟨⟨[]⟩, ⟨true, []⟩⟩)]⟩ := by decide +kernel

/-- Where no instruction is given there is no flow. Following asks for none there: that is a condition
that reads no frame. -/
example : rule usual 9 ⟨[], .ret, [], 10⟩ ⟨⟨[]⟩, ⟨true, []⟩⟩ = .error .notGiven := rfl

/-! ## What the methods above do not show -/

/-- After `dup` both items have the marks of the one that was on top. -/
example : frameAt (constructor [.ldarg 0, callBase, .ldarg 0, .dup, .pop, .pop, .ret]) 8 4 =
    some ⟨⟨[C, C]⟩, ⟨false, [result0, result0]⟩⟩ := by decide +kernel

/-- Every family whose operand names addresses is seen to name one below 0. -/
example : ∀ op ∈ ([ .br .long (-5), .brfalse .long (-5), .brtrue .long (-5), .beq .long (-5)
      , .bge .long (-5), .bgeUn .long (-5), .bgt .long (-5), .bgtUn .long (-5), .ble .long (-5)
      , .bleUn .long (-5), .blt .long (-5), .bltUn .long (-5), .bneUn .long (-5), .leave .long (-5)
      , .switch [-5] ] : List Op), belowZero (instanceMethod [op]) = [0] := by decide

/-- The map that keeps nothing is no certificate, although no operand names an address below 0. -/
example : belowZero usual = [] ∧ ¬ Certified usual [] :=
  ⟨by decide +kernel, fun h => absurd ((Whole.certified_iff_certify _ _).1 h.2.1)
    (by decide +kernel)⟩

end Codicil.Method.Joined.Examples
