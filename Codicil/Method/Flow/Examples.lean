import Codicil.Method.Flow
import Codicil.Method.Orders

/-!
# Control flow in a whole method: examples

Each tree of `Codicil/Method/Flow.lean` is run by itself, on small methods made up for the purpose.
Lean's kernel checks each example by evaluation. The examples show what the trees compute, and not
that they read the standard correctly.

In most methods each instruction is one address long, so that the instructions are at 0, 1, 2 and so
on. No real method is encoded so; the trees take the addresses as given. The frames before and after
an instruction are written by hand: they are what the rule of the instruction would take and give,
except where a comment says that no rule gives them.

An example of a failure shows the whole list of failed clauses, so that it shows which condition
fails alone.

* The method: an accepted one, then each condition.
* Every instruction: accepted ones, then each condition, each at an instruction that no path reaches.
* An instruction that control reaches: three methods, with a catch handler, a finally handler and a
  filter, at every address; then nested entries, and each condition.
* From which frame a handler is entered, with an open component that shows it.
* An arrival: each condition, and what is kept.
-/

namespace Codicil.Method.Flow.Examples

open Codicil Codicil.Types
open Codicil.Exceptions (Table FallThroughClass CapableOfFallThrough)
open Siblings

/-! ## The program, and a test for verifier-assignable-to

The program is `Siblings.program`: two classes, `left` and `right`, extend System.Object, `root`,
and implement an interface, `shared`. -/

abbrev i32 : Ty := .integer .w32 false
abbrev i64 : Ty := .integer .w64 false
abbrev native : Ty := .integer .native false
/-- An interface that no type of the program implements. -/
def lone : Ty := .named .iface 9 .nil

/-- The pairs of different types that the test relates. -/
def related : List (Ty × Ty) :=
  [(i32, native), (native, i32), (left, shared), (.boolean, i32)]

/-- The pairs that it is asked of, in the examples, and does not relate. -/
def unrelated : List (Ty × Ty) :=
  [(i64, i32), (i32, i64), (lone, shared), (shared, lone), (shared, left)]

/-- The test for verifier-assignable-to that the examples use. -/
def test (s t : Ty) : Bool := s == t || related.contains (s, t)

/-- In `Siblings.program`, whatever a type with intermediate type int64 is related to has
intermediate type int64. -/
theorem int64_closed {rd : Reading} {f : Fact} (h : Holds program rd f) :
    let R := fun t => intermediateIn rd t = .integer .w64 false
    match f with
    | .sig x y | .method x y | .loc x y | .assign x y | .ver x y => R x → R y
    | _ => True := by
  dsimp only
  have fixed : ∀ t, intermediateIn rd (verificationIn rd t) = intermediateIn rd t := by
    intro t; simp only [intermediateIn, verification_fixed]
  induction h with
  | same | identity | equal => exact id
  | through _ _ a b | chain _ _ a b => exact fun e => b (a e)
  | methods _ a | ordinary _ _ _ a | compatible _ a | assignment _ a => exact a
  | representation e => simp only [e]; exact id
  | native32 a _ | toNative a _ => intro e; rw [a] at e; cases e
  | @via t v u _ _ a b =>
    simp only [fixed] at a b
    exact fun e => b (a e)
  | @parent t _ hr _ | @implements t _ hr _ =>
    intro e
    exfalso
    clear fixed
    obtain ⟨_, c, d⟩ := rd
    cases t <;> first
      | (cases hr; done)
      | (cases c <;> cases d <;> cases e)
  | vectors | arrays | list | variant | signature | pointers | controlled | restrict
  | boxParent | boxInterface | constraintType | nullRef =>
    intro e
    clear fixed
    obtain ⟨_, c, d⟩ := rd
    cases c <;> cases d <;> cases e
  | _ => trivial

/-- The test answers rightly for every pair that the examples ask it of: a type and itself, the
pairs it relates, and the pairs it does not. -/
theorem test_right :
    (∀ t, Verifier program t t) ∧ (∀ q ∈ related, Verifier program q.1 q.2) ∧
      ∀ q ∈ unrelated, ¬ Verifier program q.1 q.2 ∧ test q.1 q.2 = false := by
  refine ⟨fun _ => .equal, ?_, ?_⟩
  · intro q hq
    simp only [related, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (int32_native_both program).1
    · exact (int32_native_both program).2
    · exact common.1
    · exact .assignment (.representation rfl)
  · intro q hq
    simp only [unrelated, List.mem_cons, List.not_mem_nil, or_false] at hq
    have closedLone : ∀ {q r : Ty}, Verifier program q r → q ∈ [lone, root] → r ∈ [lone, root] :=
      fun h => region_list program [lone, root] (by decide) (by decide) (by decide) (by decide) h
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · refine ⟨fun h => ?_, by decide⟩
      have e := int64_closed h rfl
      cases e
    · refine ⟨fun h => ?_, by decide⟩
      rcases LoadsStores.Examples.numeric_closed h (.inr rfl) with e | e <;> cases e
    · exact ⟨fun h => absurd (closedLone h (by decide)) (by decide), by decide⟩
    · exact ⟨fun h => absurd (Orders.closedShared h (by decide)) (by decide), by decide⟩
    · exact ⟨Orders.apart.2.2.1, by decide⟩

/-- A measure that decreases along the base classes of the program. -/
def height : Height program where
  depth t :=
    match t with
    | .named .classType 0 _ | .named .delegate 0 _ => 0
    | .named _ 3 _ => 2
    | .named .. => 1
    | _ => 3
  decreases := by
    intro t b h
    cases t with
    | named k n a =>
      match n with
      | 0 | 1 | 2 | 3 | n + 4 =>
        cases k <;> simp [directBase, program, root] at h <;> subst h <;> simp
    | boxed v =>
      cases v <;> simp [directBase, program] at h <;>
        first | (subst h; simp) | (obtain ⟨_, rfl⟩ := h; simp)
    | array s e => simp [directBase, program] at h; subst h; simp
    | _ => simp [directBase] at h

/-! ## The methods, and the open component -/

/-- With nothing in the open component. -/
def nothing : Carry Unit :=
  { atEntry := (), combine := fun _ _ => some (), intoHandler := fun _ _ => () }

/-- A frame with nothing in the open component. The top of the stack is the first type. -/
def fr (stack : List Ty) : Frame Ty Unit := { state := { stack := stack }, more := () }

/-- The flow that falls through with a stack, that goes to an address, and that goes nowhere. -/
def falls (stack : List Ty) : Flow Ty Unit := ⟨some (fr stack), []⟩
def goes (target : Nat) (stack : List Ty) : Flow Ty Unit := ⟨none, [(target, fr stack)]⟩
def ends : Flow Ty Unit := ⟨none, []⟩

/-- One instruction. `past`: the address after it. -/
def ins (name : Slice.Follower) (past : Nat) (targets : List Nat := [])
    (prefixes : List Slice.Prefix := []) : Decoded :=
  { prefixes := prefixes, name := name, targets := targets, next := past }

/-- What the class tokens of the examples name: 7 the class `left`, 8 int32, 9 an array, 10 an
interface, 11 a generic parameter, 12 a typed reference, 13 void. No other token names a type. -/
def types : Nat → Option Ty
  | 7 => some left
  | 8 => some i32
  | 9 => some (.array .vector i32)
  | 10 => some shared
  | 11 => some (.param 0)
  | 12 => some .typedref
  | 13 => some .void
  | _ => none

/-- A method: its instructions, one address each, and its exception table. -/
def meth (code : List Decoded) (table : Table Nat := []) (maxStack : Nat := 8) : Given Ty :=
  { code := ⟨List.range code.length, code.length⟩
    table := table
    maxStack := maxStack
    localsInit := true
    decoded := fun a => code[a]?
    typeOf := types }

/-- `n` instructions, all nop, but endfilter at the addresses given. -/
def nops (n : Nat) (endfilters : List Nat := []) : List Decoded :=
  (List.range n).map fun a => ins (if a ∈ endfilters then .endfilter else .nop) (a + 1)

/-- The clauses that fail in `method`. -/
def bad (g : Given Ty) : List Clause := (method g nothing).run.failed

/-- The result of `lexical` at an address, for the instruction decoded there. -/
def lexicalAt (g : Given Ty) (pc : Nat) : Option (Result Clause Unit) :=
  (g.decoded pc).map fun i => (lexical g pc i).run

/-- The result of `instruction` at an address, for the instruction decoded there. -/
def reached (g : Given Ty) (pc : Nat) (before : List Ty) (after : Flow Ty Unit) :
    Option (Result Clause (List (Arrival Ty Unit))) :=
  (g.decoded pc).map fun i => (instruction g nothing program pc i (fr before) after).run

/-- The result of `arrival`. -/
def arrive (g : Given Ty) (target : Nat) (arriving : List Ty) (kept : Option (List Ty) := none) :
    Result Clause (Frame Ty Unit) :=
  (arrival g nothing height test target (fr arriving) (kept.map fr)).run

/-! ## Three methods -/

/-- A method with a catch handler:

```
0  nop          // try [0,2)
1  leave 4
2  pop          // catch [2,4), of the class left
3  leave 4
4  ret
```
-/
def catching : Given Ty :=
  meth [ins .nop 1, ins .leave 2 [4], ins .pop 3, ins .leave 4 [4], ins .ret 5]
    [⟨0, 2, 2, 2, .catch 7⟩] (maxStack := 1)

/-- A method with a finally handler:

```
0  nop          // try [0,2)
1  leave 4
2  nop          // finally [2,4)
3  endfinally
4  ret
```
-/
def cleaning : Given Ty :=
  meth [ins .nop 1, ins .leave 2 [4], ins .nop 3, ins .endfinally 4, ins .ret 5]
    [⟨0, 2, 2, 2, .finally⟩]

/-- A method with a filter:

```
0  nop          // try [0,2)
1  leave 7
2  pop          // filter [2,5)
3  ldc.i4 1
4  endfilter
5  pop          // filtered handler [5,7)
6  leave 7
7  ret
```
-/
def filtering : Given Ty :=
  meth [ ins .nop 1, ins .leave 2 [7], ins .pop 3, ins .ldcI4 4, ins .endfilter 5, ins .pop 6
       , ins .leave 7 [7], ins .ret 8]
    [⟨0, 2, 5, 2, .filtered 2⟩]

/-! ## The method -/

-- Each of the three is accepted, and is entered at 0 with an empty stack.
example : (method catching nothing).run = .ok [(0, fr [])] := by decide
example : (method cleaning nothing).run = .ok [(0, fr [])] := by decide
example : (method filtering nothing).run = .ok [(0, fr [])] := by decide

/-! ### The instruction block -/

/-- A method given by its starts, its size, and where each instruction ends. -/
def block (starts : List Nat) (size : Nat) (past : Nat → Option Nat) : Given Ty :=
  { meth [] with
    code := ⟨starts, size⟩
    decoded := fun a => (past a).map fun b => ins .nop b }

-- Two instructions, of two bytes and of one.
example : bad (block [0, 2] 3 fun a => if a = 0 then some 2 else some 3) = [] := by decide
-- The last instruction ends past the end of the block.
example : bad (block [0, 2] 3 fun a => if a = 0 then some 2 else some 4) = [.codeComplete] := by
  decide
-- An instruction begins within another one, at 1.
example : bad (block [0, 1, 2] 3 fun a => if a = 2 then some 3 else some 2) = [.codeComplete] := by
  decide
-- An instruction that ends where it begins.
example : bad (block [0] 1 fun _ => some 0) = [.codeComplete] := by decide
-- An address where nothing is decoded.
example : bad (block [0, 1] 2 fun a => if a = 0 then some 1 else none) = [.codeComplete] := by
  decide
-- An address listed twice is not noticed: that it is not is a condition on the input.
example : bad (block [0, 0] 1 fun _ => some 1) = [] := by decide

-- An empty instruction block is invalid (F-305).
example : bad (meth []) = [.firstInstruction] := by decide
example : (method (meth []) nothing).run.verdict? = some .invalid := by decide

/-! ### The exception table -/

-- A region that begins within an instruction: the one at 0 is two addresses long.
example : bad
    { meth [] [⟨1, 1, 2, 1, .finally⟩] with
      code := ⟨[0, 2, 3], 4⟩
      decoded := fun a => some (ins .nop (if a = 0 then 2 else a + 1)) }
    = [.beginsOnInstruction] := by decide
-- A handler that ends past the end of the block.
example : bad (meth (nops 3) [⟨0, 2, 2, 2, .finally⟩]) = [.endsOnBoundary] := by decide
-- An empty protected block, and an empty handler.
example : bad (meth (nops 3) [⟨0, 0, 1, 2, .finally⟩]) = [.nonEmpty] := by decide
example : bad (meth (nops 3) [⟨0, 1, 1, 0, .finally⟩]) = [.nonEmpty] := by decide
-- A filter that starts after its handler. It then holds no instruction, so no endfilter is its last
-- one: the two conditions fail together on every such table.
example : bad (meth (nops 6 [4]) [⟨0, 2, 2, 1, .filtered 4⟩]) =
    [.filterPrecedesHandler, .filterEndsWithEndfilter] := by decide
-- A filter without an endfilter.
example : bad (meth (nops 5) [⟨0, 2, 4, 1, .filtered 2⟩]) = [.filterEndsWithEndfilter] := by decide
-- A filter with an endfilter that is not its last instruction, besides the one that is.
example : bad (meth (nops 6 [2, 4]) [⟨0, 2, 5, 1, .filtered 2⟩]) = [.singleEndfilter] := by decide
-- A handler that overlaps its own protected block.
example : bad (meth (nops 3) [⟨0, 2, 1, 2, .finally⟩]) = [.regionsOfEntryDisjoint] := by decide
-- Two protected blocks that overlap, neither within the other.
example : bad (meth (nops 7) [⟨0, 3, 3, 2, .finally⟩, ⟨2, 3, 6, 1, .finally⟩]) =
    [.pairAllowed] := by decide
-- The outer protected block comes first.
example : bad (meth (nops 5) [⟨1, 2, 3, 1, .finally⟩, ⟨1, 1, 2, 1, .finally⟩]) =
    [.innerTryBlocksFirst] := by decide
-- An entry nested in the handler of another, whose handler starts where that one does.
example : bad (meth (nops 6) [⟨4, 2, 2, 2, .catch 7⟩, ⟨0, 2, 2, 4, .catch 7⟩]) =
    [.handlerStartsDistinct] := by decide
-- A handler at the start of the method.
example : bad (meth (nops 3) [⟨2, 1, 0, 2, .finally⟩]) = [.noHandlerAtStart] := by decide

/-! ### The types that catch handlers name -/

/-- `catching`, with a class token. -/
def catchOf (token : Nat) : Given Ty := { catching with table := [⟨0, 2, 2, 2, .catch token⟩] }

-- A token that names no type.
example : bad (catchOf 99) = [.catchTokenNamed] := by decide
example : (method (catchOf 99) nothing).run.verdict? = some .invalid := by decide
-- A class, a value type and an array are accepted (F-308).
example : [7, 8, 9].map (fun t => bad (catchOf t)) = [[], [], []] := by decide
-- An interface, a generic parameter, a typed reference and void are not. Author 1's draft accepts
-- each: it asks only that the token name a type.
example : [10, 11, 12, 13].map (fun t => bad (catchOf t)) =
    [[.catchTypeSuits], [.catchTypeSuits], [.catchTypeSuits], [.catchTypeSuits]] := by decide
example : (method (catchOf 10) nothing).run.verdict? = some .invalid := by decide

/-! ### localsinit -/

-- Without the flag a method is only unverifiable, and so is one with no local variables (F-309). A
-- method with a tiny header is one without the flag.
example : bad { catching with localsInit := false } = [.localsInit] := by decide
example : (method { catching with localsInit := false } nothing).run.verdict? =
    some .unverifiable := by decide

-- Several conditions fail at once, and all are reported.
example : bad { catchOf 99 with localsInit := false } = [.catchTokenNamed, .localsInit] := by decide

-- An accepted method rests on these findings of this module: each has a reading that would reject.
example : ((method catching nothing).run.restsOn methodShape).filterMap
    (fun f => match f with | .own x => some x | _ => none) =
      [.catchType, .localsInitScope, .exceptionPaths] := by
  decide

/-! ## Every instruction -/

-- Every instruction of the three methods is accepted.
example : (List.range 5).map (lexicalAt catching) = List.replicate 5 (some (.ok ())) := by decide
example : (List.range 5).map (lexicalAt cleaning) = List.replicate 5 (some (.ok ())) := by decide
example : (List.range 8).map (lexicalAt filtering) = List.replicate 8 (some (.ok ())) := by decide

/-! ### The class of fall through of each family -/

/-- The families of a class, in the order of the slice. -/
def ofClass (c : FallThroughClass) : List Slice.Follower :=
  Slice.Follower.all.filter fun f => fallClass f == c

example : ofClass .otherControlFlow =
    [.br, .ret, .leave, .throw, .rethrow, .endfilter, .endfinally] := by decide
example : ofClass .switchOrConditional =
    [ .brfalse, .brtrue, .beq, .bge, .bgeUn, .bgt, .bgtUn, .ble, .bleUn, .blt, .bltUn, .bneUn
    , .switch ] := by decide
example : ofClass .methodCall = [.call, .callvirt] := by decide

/-! ### Each condition, at an instruction that no path reaches

In each method the instruction at 0 is a ret, so no path reaches the one at 1 (F-310). Under author
1's reading these conditions bind only reached instructions, and all of these methods are accepted.
Each is accepted by the tree `method`. -/

/-- A method that begins with a ret, accepted by `method`; the clauses that `lexical` finds at 1. -/
def unreached (rest : List Decoded) (table : Table Nat := []) : List Clause × List Clause :=
  let g := meth (ins .ret 1 :: rest) table
  (bad g, ((lexicalAt g 1).map Result.failed).getD [])

-- A branch to an address where no instruction begins.
example : unreached [ins .br 2 [5]] = ([], [.targetsBegin]) := by decide
-- A tail. call that a throw follows. The rule of the call is not run here, since no path reaches
-- it: the condition is this tree's alone.
example : unreached [ins .call 2 [] [.tail], ins .throw 3] = ([], [.tailThenRet]) := by decide
example : unreached [ins .call 2 [] [.tail], ins .ret 3] = ([], []) := by decide
-- A tail. call at the end of the block: nothing follows it, and it falls off the end.
example : unreached [ins .call 2 [] [.tail]] = ([], [.tailThenRet, .insideMethod]) := by decide
-- A branch, and a leave, to a tail. call (F-311); and a branch to the ret after it.
example : unreached [ins .br 2 [2], ins .call 3 [] [.tail], ins .ret 4] =
    ([], [.noTailTarget]) := by decide
example : unreached [ins .leave 2 [2], ins .call 3 [] [.tail], ins .ret 4] =
    ([], [.noTailTarget]) := by decide
example : unreached [ins .br 2 [3], ins .call 3 [] [.tail], ins .ret 4] = ([], []) := by decide
-- A nop at the end of the block. A throw there is accepted.
example : unreached [ins .nop 2] = ([], [.insideMethod]) := by decide
example : unreached [ins .throw 2] = ([], []) := by decide
-- A nop before a handler, which is entered through the exception mechanism only.
example : unreached [ins .nop 2, ins .endfinally 3, ins .throw 4] [⟨3, 1, 2, 1, .finally⟩] =
    ([], [.noFallIntoHandler]) := by decide
example : unreached [ins .throw 2, ins .endfinally 3, ins .throw 4] [⟨3, 1, 2, 1, .finally⟩] =
    ([], []) := by decide
-- A nop at the end of a protected block, before code in no block.
example : unreached [ins .nop 2, ins .ret 3, ins .endfinally 4] [⟨1, 1, 3, 1, .finally⟩] =
    ([], [.noFallOutOfBlock]) := by decide
example : unreached [ins .br 2 [2], ins .ret 3, ins .endfinally 4] [⟨1, 1, 3, 1, .finally⟩] =
    ([], []) := by decide
-- A failure makes the method invalid: shown here for one of the six. The theorem `verdicts` of
-- `Codicil/Method/Flow.lean` has the kind of each.
example : (lexical (meth (nops 1)) 0 (ins .nop 1)).run.verdict? = some .invalid := by decide

-- A nop after a leave, never reached, at the end of a protected block and before its handler: it
-- falls into the one and out of the other.
example : (lexicalAt (meth [ins .leave 1 [3], ins .nop 2, ins .throw 3, ins .ret 4]
    [⟨0, 2, 2, 1, .catch 7⟩]) 1).map Result.failed =
    some [.noFallIntoHandler, .noFallOutOfBlock] := by decide

/-! ## An instruction that control reaches

### The method with a catch handler, at each address -/

-- The nop falls through; an exception there enters the handler with the object that it catches.
example : reached catching 0 [] (falls []) = some (.ok [(1, fr []), (2, fr [left])]) := by decide
-- The leave goes to 4. It is in the protected block, so the handler is reached from it too.
example : reached catching 1 [] (goes 4 []) = some (.ok [(4, fr []), (2, fr [left])]) := by decide
-- The handler is in no protected block.
example : reached catching 2 [left] (falls []) = some (.ok [(3, fr [])]) := by decide
example : reached catching 3 [] (goes 4 []) = some (.ok [(4, fr [])]) := by decide
example : reached catching 4 [] ends = some (.ok []) := by decide
-- What is on the stack where the exception occurs is lost: only the object is there.
example : reached catching 0 [i32, i32] (falls [i32, i32]) =
    some (.ok [(1, fr [i32, i32]), (2, fr [left])]) := by decide

/-! ### The method with a finally handler, at each address -/

example : reached cleaning 0 [] (falls []) = some (.ok [(1, fr []), (2, fr [])]) := by decide
-- The leave exits the protected block: it arrives at its target; at the handler, as for an exception;
-- and at the handler again, since it runs it (F-318).
example : reached cleaning 1 [] (goes 4 []) =
    some (.ok [(4, fr []), (2, fr []), (2, fr [])]) := by decide
example : reached cleaning 2 [] (falls []) = some (.ok [(3, fr [])]) := by decide
-- The endfinally ends the handler, and causes no arrival.
example : reached cleaning 3 [] ends = some (.ok []) := by decide
example : reached cleaning 4 [] ends = some (.ok []) := by decide

/-! ### The method with a filter, at each address -/

-- An exception in the protected block enters the filter, and not the handler, with System.Object.
example : reached filtering 0 [] (falls []) = some (.ok [(1, fr []), (2, fr [root])]) := by decide
example : reached filtering 1 [] (goes 7 []) = some (.ok [(7, fr []), (2, fr [root])]) := by decide
-- In the filter an exception is intercepted.
example : reached filtering 2 [root] (falls []) = some (.ok [(3, fr [])]) := by decide
example : reached filtering 3 [] (falls [i32]) = some (.ok [(4, fr [i32])]) := by decide
-- The endfilter enters the handler, with System.Object again (F-317, F-315).
example : reached filtering 4 [i32] ends = some (.ok [(5, fr [root])]) := by decide
example : reached filtering 5 [root] (falls []) = some (.ok [(6, fr [])]) := by decide
example : reached filtering 6 [] (goes 7 []) = some (.ok [(7, fr [])]) := by decide
example : reached filtering 7 [] ends = some (.ok []) := by decide

/-! ### The type that a catch handler is entered with (F-314) -/

/-- A handler for int32 that throws what it is given:

```
0  ldnull       // try [0,2)
1  throw
2  throw        // catch [2,3), of int32
```
-/
def catchInt : Given Ty :=
  meth [ins .ldnull 1, ins .throw 2, ins .throw 3] [⟨0, 2, 2, 1, .catch 8⟩] (maxStack := 1)

-- The handler has the boxed int32. In author 1's draft it had an int32, which throw may not take.
example : bad catchInt = [] := by decide
example : reached catchInt 1 [.null] ends = some (.ok [(2, fr [.boxed i32])]) := by decide
-- A token that names no type causes no arrival; `method` rejects it.
example : reached (catchOf 99) 0 [] (falls []) = some (.ok [(1, fr [])]) := by decide

/-! ### Nested entries, and the ways into a handler -/

/-- A protected block within the protected block of a fault entry; both are left by one leave:

```
0  nop          // inner try [0,2), outer try [0,3)
1  leave 5
2  endfinally   // finally [2,3) of the inner entry
3  endfault     // fault [3,4) of the outer entry
4  nop          // never reached
5  ret
```
-/
def nested : Given Ty :=
  meth [ ins .nop 1, ins .leave 2 [5], ins .endfinally 3, ins .endfinally 4, ins .nop 5
       , ins .ret 6]
    [⟨0, 2, 2, 1, .finally⟩, ⟨0, 3, 3, 1, .fault⟩]

-- Each entry whose protected block encloses the instruction is entered.
example : bad nested = [] := by decide
example : reached nested 0 [] (falls []) =
    some (.ok [(1, fr []), (2, fr []), (3, fr [])]) := by decide
-- The leave runs the finally handler, and not the fault handler.
example : reached nested 1 [] (goes 5 []) =
    some (.ok [(5, fr []), (2, fr []), (3, fr []), (2, fr [])]) := by decide
-- The finally handler is in the protected block of the outer entry only.
example : reached nested 2 [] ends = some (.ok [(3, fr [])]) := by decide
-- A leave that stays in the protected block runs nothing: here to 0, in both.
example : (instruction nested nothing program 1 (ins .leave 2 [0]) (fr []) (goes 0 [])).run =
    .ok [(0, fr []), (2, fr []), (3, fr [])] := by decide
-- Nor does a branch out of it run a finally handler: only a leave does. The rule of br rejects this.
example : (instruction nested nothing program 1 (ins .br 2 [5]) (fr []) (goes 5 [])).run =
    .ok [(5, fr []), (2, fr []), (3, fr [])] := by decide
-- A leave from outside the protected block runs nothing.
example : (instruction nested nothing program 4 (ins .leave 5 [5]) (fr []) (goes 5 [])).run =
    .ok [(5, fr [])] := by decide

/-- Two filtered entries, with the filters [1,2) and [3,4). -/
def twoFilters : Given Ty :=
  meth [ins .throw 1, ins .endfilter 2, ins .throw 3, ins .endfilter 4, ins .throw 5]
    [⟨0, 1, 2, 1, .filtered 1⟩, ⟨0, 1, 4, 1, .filtered 3⟩]

-- An endfilter enters the handler of its own filter only.
example : bad twoFilters = [] := by decide
example : reached twoFilters 0 [.null] ends =
    some (.ok [(1, fr [root]), (3, fr [root])]) := by decide
example : reached twoFilters 3 [i32] ends = some (.ok [(4, fr [root])]) := by decide

/-! ### How a finally or fault handler ends -/

/-- A filtered entry within a finally handler, which §I.12.4.2.7 allows:

```
0  leave 7      // outer try [0,1)
1  ldnull       // finally [1,7); inner try [1,3)
2  throw
3  pop          // filter [3,6)
4  ldc.i4 1
5  endfilter
6  throw        // filtered handler [6,7)
7  ret
```
-/
def filterInFinally : Given Ty :=
  meth [ ins .leave 1 [7], ins .ldnull 2, ins .throw 3, ins .pop 4, ins .ldcI4 5, ins .endfilter 6
       , ins .throw 7, ins .ret 8]
    [⟨1, 2, 6, 1, .filtered 3⟩, ⟨0, 1, 1, 6, .finally⟩] (maxStack := 1)

-- The endfilter ends the filter, and not the finally handler: accepted at every address. Author 1's
-- draft rejected the endfilter as invalid.
example : bad filterInFinally = [] := by decide
example : (List.range 8).map (lexicalAt filterInFinally) = List.replicate 8 (some (.ok ())) := by
  decide
example : reached filterInFinally 0 [] (goes 7 []) =
    some (.ok [(7, fr []), (1, fr []), (1, fr [])]) := by decide
example : reached filterInFinally 1 [] (falls [.null]) =
    some (.ok [(2, fr [.null]), (3, fr [root])]) := by decide
example : reached filterInFinally 2 [.null] ends = some (.ok [(3, fr [root])]) := by decide
example : reached filterInFinally 3 [root] (falls []) = some (.ok [(4, fr [])]) := by decide
example : reached filterInFinally 4 [] (falls [i32]) = some (.ok [(5, fr [i32])]) := by decide
example : reached filterInFinally 5 [i32] ends = some (.ok [(6, fr [root])]) := by decide
example : reached filterInFinally 6 [root] ends = some (.ok []) := by decide
example : reached filterInFinally 7 [] ends = some (.ok []) := by decide

/-- An instruction without a successor in place of the endfinally of a method, for each family given:
the clauses that fail. -/
def endedBy (g : Given Ty) (names : List Slice.Follower) : List (List Clause) :=
  names.map fun n => (instruction g nothing program 3 (ins n 4) (fr []) ends).run.failed

-- A ret where the finally handler returns control: the rule of ret rejects it as well. A throw or a
-- rethrow leaves the handler by an exception, and needs no endfinally (F-079).
example : endedBy cleaning [.endfinally, .throw, .rethrow, .ret] =
    [[], [], [], [.handlerEnds]] := by decide
-- The same at the end of the fault handler of `nested`.
example : endedBy nested [.endfinally, .throw, .rethrow, .ret] =
    [[], [], [], [.handlerEnds]] := by decide
-- In a catch handler nothing of the kind is asked.
example : endedBy catching [.ret] = [[]] := by decide
example : (instruction cleaning nothing program 3 (ins .ret 4) (fr []) ends).run.verdict? =
    some .invalid := by decide
-- An instruction that has a successor does not end the handler: one that falls through, and one that
-- jumps.
example : (instruction cleaning nothing program 2 (ins .br 3 [3]) (fr []) (goes 3 [])).run =
    .ok [(3, fr [])] := by decide

/-! ### An empty stack on falling into a protected block -/

/-- ```
0  ldc.i4       // before the try block
1  leave 3      // try [1,2)
2  endfinally   // finally [2,3)
3  ret
```
-/
def intoTry : Given Ty :=
  meth [ins .ldcI4 1, ins .leave 2 [3], ins .endfinally 3, ins .ret 4] [⟨1, 1, 2, 1, .finally⟩]

example : reached intoTry 0 [] (falls [i32]) = some (.fail [.fallsIntoTryEmpty]) := by decide
example : (instruction intoTry nothing program 0 (ins .ldcI4 1) (fr []) (falls [i32])).run.verdict? =
    some .invalid := by decide
example : (instruction intoTry nothing program 0 (ins .nop 1) (fr []) (falls [])).run =
    .ok [(1, fr [])] := by decide
-- A conditional branch falls through too; the condition is on the stack that falls through.
example : (instruction intoTry nothing program 0 (ins .brtrue 1 [3]) (fr [i32, i32])
    ⟨some (fr [i32]), [(3, fr [i32])]⟩).run.failed = [.fallsIntoTryEmpty] := by decide
-- A branch to the start of the block may carry a stack (F-072).
example : (instruction intoTry nothing program 0 (ins .br 1 [1]) (fr [i32]) (goes 1 [i32])).run =
    .ok [(1, fr [i32])] := by decide

/-! ### How a path ends -/

/-- The clauses that fail at 4 of `catching`, in no block, for an instruction without a successor. -/
def noSuccessor (i : Decoded) : List Clause :=
  (instruction catching nothing program 4 i (fr []) ends).run.failed

-- Each family at which a path may end (F-312, F-222), and a call after tail.
example : [Slice.Follower.ret, .throw, .rethrow, .endfilter, .endfinally].map
    (fun n => noSuccessor (ins n 5)) = [[], [], [], [], []] := by decide
example : noSuccessor (ins .call 5 [] [.tail]) = [] := by decide
-- A nop, a call and a br without a successor: no rule gives such a flow.
example : [Slice.Follower.nop, .call, .br, .leave].map (fun n => noSuccessor (ins n 5)) =
    [[.pathEnds], [.pathEnds], [.pathEnds], [.pathEnds]] := by decide
example : (instruction catching nothing program 4 (ins .nop 5) (fr []) ends).run.verdict? =
    some .invalid := by decide

-- The ret after a call with tail. is reached from the call, with the value that it returns (F-277).
example : reached (meth [ins .call 1 [] [.tail], ins .ret 2]) 0 [] (falls [i32]) =
    some (.ok [(1, fr [i32])]) := by decide

/-! ## From which frame a handler is entered

The open component is a number here. A handler is entered with 100 more; two components combine if
they agree but for that, and the larger is kept. -/

def counting : Carry Nat :=
  { atEntry := 0
    combine := fun a b => if a % 100 = b % 100 then some (max a b) else none
    intoHandler := fun _ n => n + 100 }

/-- A frame with a number. -/
def fn (stack : List Ty) (n : Nat) : Frame Ty Nat := { state := { stack := stack }, more := n }

example : (method cleaning counting).run = .ok [(0, fn [] 0)] := by decide

-- The leave of `cleaning`, with 1 before it and 2 in the frame that it gives its target. As for an
-- exception, the handler is entered from the frame before it, with 101; since the leave runs it, it
-- is entered from the frame of the target, with 102 (F-318). In author 2's draft there was only the
-- first. The two numbers are made up: the rules of the library do not speak of the open component.
example : (instruction cleaning counting program 1 (ins .leave 2 [4]) (fn [] 1)
    ⟨none, [(4, fn [] 2)]⟩).run = .ok [(4, fn [] 2), (2, fn [] 101), (2, fn [] 102)] := by decide
-- The two do not combine, and the method is unverifiable: so the arrival can matter.
example : (arrival cleaning counting height test 2 (fn [] 102) (some (fn [] 101))).run =
    .fail [.combine] := by decide

/-- A filter within an outer protected block:

```
0  throw        // inner try [0,1), outer try [0,6)
1  pop          // filter [1,4)
2  ldc.i4 1
3  endfilter
4  pop          // filtered handler [4,6)
5  leave 7
6  throw        // catch [6,7) of the outer entry
7  ret
```
-/
def filterInTry : Given Ty :=
  meth [ ins .throw 1, ins .pop 2, ins .ldcI4 3, ins .endfilter 4, ins .pop 5, ins .leave 6 [7]
       , ins .throw 7, ins .ret 8]
    [⟨0, 1, 4, 2, .filtered 1⟩, ⟨0, 6, 6, 1, .catch 7⟩]

example : bad filterInTry = [] := by decide
-- From the protected block both entries are reached, from the frame before the instruction.
example : (instruction filterInTry counting program 0 (ins .throw 1) (fn [.null] 1)
    ⟨none, []⟩).run = .ok [(1, fn [root] 101), (6, fn [left] 101)] := by decide
-- From the filter none is (F-313). In author 2's draft the outer handler was reached from here as
-- well, with 103.
example : (instruction filterInTry counting program 2 (ins .ldcI4 3) (fn [] 3)
    ⟨some (fn [i32] 4), []⟩).run = .ok [(3, fn [i32] 4)] := by decide
-- The endfilter enters its handler from the frame before it.
example : (instruction filterInTry counting program 3 (ins .endfilter 4) (fn [i32] 4)
    ⟨none, []⟩).run = .ok [(4, fn [root] 104)] := by decide
-- The filtered handler is in the outer protected block. That entry's handler is entered from the
-- frame before the instruction, whose component is 104 and becomes 204 on entry, and not from the
-- frame after it, whose component is 5.
example : (instruction filterInTry counting program 4 (ins .pop 5) (fn [root] 104)
    ⟨some (fn [] 5), []⟩).run = .ok [(5, fn [] 5), (6, fn [left] 204)] := by decide

/-! ### What is entered

The operation on the open component is told what control enters (`Entered`). Here it puts a number
for that in place of the component: 1 for a catch handler, 2 for a filter, 3 for the handler of a
filtered entry, 4 for a finally handler and 5 for a fault handler. -/

def naming : Carry Nat :=
  { atEntry := 0
    combine := fun a _ => some a
    intoHandler := fun what _ =>
      match what with
      | .catchHandler => 1
      | .filter => 2
      | .filteredHandler => 3
      | .finallyHandler => 4
      | .faultHandler => 5 }

-- An exception in the protected block of `filterInTry` enters the filter of the inner entry and the
-- catch handler of the outer one.
example : (instruction filterInTry naming program 0 (ins .throw 1) (fn [.null] 0)
    ⟨none, []⟩).run = .ok [(1, fn [root] 2), (6, fn [left] 1)] := by decide
-- The endfilter enters the handler of the filtered entry.
example : (instruction filterInTry naming program 3 (ins .endfilter 4) (fn [i32] 0)
    ⟨none, []⟩).run = .ok [(4, fn [root] 3)] := by decide
-- The finally handler of `cleaning`, entered twice from its leave: once as for an exception, and
-- once because the leave runs it.
example : (instruction cleaning naming program 1 (ins .leave 2 [4]) (fn [] 0)
    ⟨none, [(4, fn [] 0)]⟩).run = .ok [(4, fn [] 0), (2, fn [] 4), (2, fn [] 4)] := by decide

/-- `cleaning` with a fault handler in place of its finally handler. -/
def faulting : Given Ty := { cleaning with table := [⟨0, 2, 2, 2, .fault⟩] }

-- A fault handler is entered as for an exception only: the leave does not run it.
example : (instruction faulting naming program 1 (ins .leave 2 [4]) (fn [] 0)
    ⟨none, [(4, fn [] 0)]⟩).run = .ok [(4, fn [] 0), (2, fn [] 5)] := by decide

/-! ## An arrival -/

-- The first arrival is kept as it is.
example : arrive catching 2 [left] = .ok (fr [left]) := by decide

/-! ### The maximum stack -/

-- On both sides of the limit. The object at the entry of a handler counts (F-321).
example : arrive { catching with maxStack := 1 } 2 [left] = .ok (fr [left]) := by decide
example : arrive { catching with maxStack := 0 } 2 [left] = .fail [.maxStack] := by decide
example : arrive { catching with maxStack := 0 } 4 [] = .ok (fr []) := by decide
example : (arrive { catching with maxStack := 0 } 2 [left]).verdict? = some .invalid := by decide

/-! ### After an unconditional transfer: restriction 5 of §I.12.4 -/

/-- ```
0  br 3
1  pop
2  ret
3  ldnull
4  br 1
```
The only branch to 1 is a later one. -/
def backward : Given Ty :=
  meth [ins .br 1 [3], ins .pop 2, ins .ret 3, ins .ldnull 4, ins .br 5 [1]] (maxStack := 1)

-- The method is accepted but for the arrival from 4 at 1, which is invalid (F-219). Author 1's draft
-- accepts it.
example : bad backward = [] := by decide
example : (List.range 5).map (lexicalAt backward) = List.replicate 5 (some (.ok ())) := by decide
example : arrive backward 1 [.null] = .fail [.emptyAfterTransfer] := by decide
example : (arrive backward 1 [.null]).verdict? = some .invalid := by decide
-- An empty stack may arrive there, and any stack at an instruction that follows no transfer.
example : arrive backward 1 [] = .ok (fr []) := by decide
example : arrive backward 4 [.null] = .ok (fr [.null]) := by decide

/-- A method whose instruction at 1 follows the one given, and is named by no other. -/
def following (i : Decoded) : Given Ty := meth [i, ins .pop 2, ins .ret 3]

-- The transfers that the restriction names; leave and rethrow, which it does not (F-323); and a nop.
example : [Slice.Follower.br, .ret, .throw, .endfilter, .endfinally].map
    (fun n => (arrive (following (ins n 1)) 1 [i32]).failed) = List.replicate 5 [.emptyAfterTransfer] :=
  by decide
example : [Slice.Follower.leave, .rethrow, .nop].map
    (fun n => (arrive (following (ins n 1)) 1 [i32]).failed) = [[], [], []] := by decide

-- An earlier instruction that names the address allows a stack: a br to the next instruction, a
-- conditional branch, and a leave, whether or not a path reaches it (F-323).
example : arrive (following (ins .br 1 [1])) 1 [i32] = .ok (fr [i32]) := by decide
example : [Slice.Follower.brtrue, .leave].map (fun n =>
    (arrive (meth [ins .ret 1, ins n 2 [3], ins .ret 3, ins .pop 4, ins .ret 5]) 3 [i32]).failed) =
    [[], []] := by decide
-- An instruction that names itself is not an earlier one.
example : arrive (meth [ins .ret 1, ins .brtrue 2 [1], ins .ret 3]) 1 [i32] =
    .fail [.emptyAfterTransfer] := by decide

-- The first instruction of a filter or a handler is exempt (F-322): the filtered handler of
-- `filtering`, at 5, follows an endfilter, and the filter of `twoFilters`, at 1, a throw.
example : arrive filtering 5 [root] = .ok (fr [root]) := by decide
example : arrive twoFilters 1 [root] = .ok (fr [root]) := by decide
-- The first instruction of a protected block is not.
example : arrive (meth [ins .ret 1, ins .throw 2, ins .endfinally 3] [⟨1, 1, 2, 1, .finally⟩]) 1
    [.null] = .fail [.emptyAfterTransfer] := by decide
-- Nor is a later instruction of a handler: here the catch handler is [1,3), and its throw is at 1.
example : arrive (meth [ins .throw 1, ins .throw 2, ins .throw 3] [⟨0, 1, 1, 2, .catch 7⟩]) 2
    [.null] = .fail [.emptyAfterTransfer] := by decide

/-! ### Control arrives again -/

/-- A method with one instruction that control reaches again and again. -/
def again : Given Ty := meth [ins .nop 1, ins .br 2 [0]]

-- The same stack: the frame is kept.
example : arrive again 0 [i32] (some [i32]) = .ok (fr [i32]) := by decide
-- Different depths. The merge fails with them, always: it asks for one depth too. The clause on the
-- kinds says nothing of them.
example : arrive again 0 [i32] (some []) = .fail [.sameDepth, .merge] := by decide
example : arrive again 0 [i64, i32] (some [i32]) = .fail [.sameDepth, .merge] := by decide
example : (arrive again 0 [i32] (some [])).verdict? = some .invalid := by decide

-- An int32 meets a native int: the two merge, and the kinds alone fail (F-324). Author 1's draft
-- accepts this, and keeps whichever arrived first.
example : arrive again 0 [native] (some [i32]) = .fail [.sameKinds] := by decide
example : arrive again 0 [i32] (some [native]) = .fail [.sameKinds] := by decide
example : (arrive again 0 [native] (some [i32])).verdict? = some .invalid := by decide
-- An int32 meets an int64: neither the kinds nor the types agree. Author 1's draft makes it only
-- unverifiable.
example : arrive again 0 [i64] (some [i32]) = .fail [.sameKinds, .merge] := by decide
example : (arrive again 0 [i64] (some [i32])).verdict? = some .invalid := by decide
-- Two unrelated interfaces: both are object references, and they do not merge.
example : arrive again 0 [lone] (some [shared]) = .fail [.merge] := by decide
example : (arrive again 0 [lone] (some [shared])).verdict? = some .unverifiable := by decide
-- Every slot is looked at, and not the top one alone.
example : arrive again 0 [i32, i64] (some [i32, i32]) = .fail [.sameKinds, .merge] := by decide

-- The merge can change what is kept: the class and the interface that it implements.
example : arrive again 0 [shared] (some [left]) = .ok (fr [shared]) := by decide
example : arrive again 0 [left] (some [shared]) = .ok (fr [shared]) := by decide
-- A bool meets an int32: one kind, in two storage forms.
example : arrive again 0 [.boolean] (some [i32]) = .ok (fr [i32]) := by decide

-- Several conditions fail at once, and all are reported.
example : arrive { again with maxStack := 0 } 0 [i64] (some [i32]) =
    .fail [.maxStack, .sameKinds, .merge] := by decide

/-! ### The kind of a slot -/

/-- The kinds of some types, by the type that has the kind on the stack. -/
def sameKind (s t : Ty) : Bool := sameKinds [s] [t]

-- Every storage form of an int32 has its kind, and an enumeration has that of its underlying type.
example : [.boolean, .character, .integer .w8 true, .integer .w16 false, .integer .w32 true
    , .boolEnum 0, .charEnum 0, .enumeration 0 .w16 false].all (sameKind i32) = true := by decide
example : [.enumeration 0 .w64 true, .integer .w64 true].all (sameKind i64) = true := by decide
-- An unmanaged pointer and a method pointer have that of a native int (F-011, F-325).
example : [.unmanaged i32, .method ⟨true, 0, none⟩ .staticMethod .nil .void
    , .integer .native true, .enumeration 0 .native false].all (sameKind native) = true := by decide
-- The floating-point types have one kind.
example : [.f32, .f64].all (sameKind .floating) = true := by decide
-- The object references have one kind: null, classes, interfaces, arrays, and boxed values, that of a
-- generic parameter included (F-129).
example : [left, shared, .array .vector i32, .boxed i32, .boxed (.param 0)
    , .named .delegate 8 .nil].all (sameKind .null) = true := by decide
-- The managed pointers have one kind, controlled-mutability ones included.
example : [.byref i64, .controlled left].all (sameKind (.byref i32)) = true := by decide

/-- One type of each kind. -/
def oneOfEach : List Ty :=
  [ i32, i64, native, .floating, .byref i32, .null, .named .value 8 .nil, .named .value 9 .nil
  , .typedref, .param 0, .param 1 ]

-- No two of these have one kind: two value types, and two generic parameters, are apart too.
example : (List.range 11).all (fun i => (List.range 11).all fun j =>
    sameKind (oneOfEach[i]?.getD .void) (oneOfEach[j]?.getD .void) == (i == j)) = true := by decide

/-! ### The open component -/

-- Components that combine, and what is kept: the kept one is given first.
example : (arrival again counting height test 0 (fn [i32] 101) (some (fn [i32] 1))).run =
    .ok (fn [i32] 101) := by decide
example : (arrival again counting height test 0 (fn [i32] 1) (some (fn [i32] 101))).run =
    .ok (fn [i32] 101) := by decide
/-- A carry that keeps the component that was there. -/
def keepsFirst : Carry Nat := { counting with combine := fun a _ => some a }
example : (arrival again keepsFirst height test 0 (fn [] 2) (some (fn [] 1))).run =
    .ok (fn [] 1) := by decide
-- Components that do not: unverifiable (F-326).
example : (arrival again counting height test 0 (fn [i32] 2) (some (fn [i32] 1))).run =
    .fail [.combine] := by decide
example : (arrival again counting height test 0 (fn [i32] 2) (some (fn [i32] 1))).run.verdict? =
    some .unverifiable := by decide
-- Where nothing is kept, the component that arrives is kept, with no combination.
example : (arrival again { counting with combine := fun _ _ => none } height test 0 (fn [i32] 2)
    none).run = .ok (fn [i32] 2) := by decide
-- A failed merge hides a failed combination.
example : (arrival again counting height test 0 (fn [lone] 2) (some (fn [shared] 1))).run =
    .fail [.merge] := by decide

end Codicil.Method.Flow.Examples
