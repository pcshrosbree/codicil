import Codicil.Groups.Calls

/-!
# call — call a method (§III.3.19)

Most conditions are those that `callvirt` has too, and stand in `Codicil/Groups/Calls.lean`: on the token,
on `this` and the arguments, on what the method returns, and on `tail.` and `readonly.`. This module adds
what `call` asks and `callvirt` does not.

**The method.** It is not abstract. It is no instance method of an interface (finding F-271), and not the
`BeginInvoke` method of a delegate (finding F-284).

**After `constrained.`** the method named is a virtual static method of an interface, and may be
abstract. The type that the prefix names implements the interface; whether it does is input
(finding F-282). The first is tested whenever the prefix is there, and the second only if its operand names
a type.

**An uninitialized `this`** may be the `this` of a call of a constructor of the same class or its base
class, and of no other (finding F-279).

**A virtual method that is not final** is called without dispatch only on argument 0 of the calling method,
which that method neither stores to nor takes the address of. The condition binds a `this` that is an object
reference, and not a boxed value type (finding F-269).

The record of the prefixes comes from the rule on the list of prefixes (`Codicil/Groups/Prefixes.lean`).

What is left out: what a call of a constructor does to the mark of an uninitialized `this`, and where a
managed pointer passed after `tail.` points.
-/

namespace Codicil.Call

open Codicil Codicil.Types Codicil.Calls
open Codicil.Objects hiding Cited FindingId relationFindings
open Codicil.Prefixes (Prefixed constrainedAmended)

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## Conditions of this rule alone -/

/-- The method belongs to an interface. -/
def ofInterface (m : Callee) : Bool :=
  match m.owner with
  | some (.named .iface _ _) => true
  | _ => false

/-- The condition on argument 0 binds a call of `m` on `a`: the method is virtual and not final, and `a`
is an object reference other than a boxed value type (finding F-269). -/
def Bound (m : Callee) (a : Ty) : Prop :=
  m.isVirtual = true ∧ m.isFinal = false ∧ Numeric.KindOf a .object ∧
    ¬ ∃ v, a = .boxed v ∧ BoxableValue v

/-- The executable form of `Bound`. -/
def bound (m : Callee) (a : Ty) : Bool :=
  m.isVirtual && !m.isFinal && decide (Numeric.kindOf a = some .object) && !Newobj.boxedValue a

theorem bound_iff (m : Callee) (a : Ty) : Bound m a ↔ bound m a = true := by
  have e : (∃ v, a = .boxed v ∧ BoxableValue v) ↔ Newobj.boxedValue a = true := by
    cases a <;> simp [Newobj.boxedValue, boxableValue_iff]
  simp [Bound, bound, e, Numeric.kindOf_iff, and_assoc]

/-! ## Clauses -/

inductive Clause where
  /-- A clause that `callvirt` states too. -/
  | calls (c : Calls.Clause)
  | notAbstract | beginInvoke | interfaceCall | staticTarget | implementor | chain | argument0
  deriving DecidableEq, Repr

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo Cited
  | .calls c => Calls.Clause.info c
  | .notAbstract =>
    { kind := requires invalid
      text := "without constrained., the method is not abstract"
      sources :=
        [ .text (std .II [15, 2] "the sentence beginning \"Abstract virtual methods\"")
        , .text (std .II [3] "the sentence beginning \"Note that even if a program follows \
            the syntax\"")
        , .text (std .III [3, 19] "Verifiability, item (e)")
        , .text constrainedAmended
        , .finding (.own .abstractCall)
        , .finding (.own .constrainedCall) ] }
  | .beginInvoke =>
    { kind := requires invalid
      text := "the method is not the BeginInvoke method of a delegate"
      sources :=
        [ .text (std .II [14, 6, 3, 1] "paragraph 1, sentence 1 (\"An asynchronous call to a delegate shall begin by making a virtual call to the BeginInvoke method.\")")
        , .text (std .II [15, 2] "the paragraph beginning \"Virtual methods are associated\", last sentence")
        , .finding (.own .beginInvoke) ] }
  | .interfaceCall =>
    { kind := requires invalid
      text := "the method is not an instance method of an interface"
      sources :=
        [ .text (std .II [13, 3] "Table II.2, the row for call, column Interface (\"invalid\")")
        , .finding (.own .interfaceCall) ] }
  | .staticTarget =>
    { kind := requires invalid
      text := "after constrained., the method is a virtual static method of an interface"
      sources :=
        [ .text constrainedAmended
        , .text (.augment "Static Interface Methods" "II.15.2 Static, Instance and Virtual Methods (page 177)" .II [15, 2])
        , .text (.augment "Static Interface Methods" "III.3.19, call - call a method (page 342)" .III [3, 19])
        , .finding (.own .constrainedCall) ] }
  | .implementor =>
    { kind := requires unverifiable
      text := "after constrained., the type that the prefix names is constrained to implement the \
        interface that the method belongs to"
      sources := [ .text constrainedAmended, .finding (.own .constrainedCall) ]
      leftOut := some "Whether it is so is input. It is not asked where the operand names no type, which \
        is invalid by the rule on the list of prefixes. That the method found on that type has a body is not \
        asked." }
  | .chain =>
    { kind := requires unverifiable
      text := "if the this pointer is an uninitialized this, the method is a constructor of the same \
        class or of its base class"
      sources :=
        [ .text (std .III [1, 8, 1, 4] "paragraph 2")
        , .text (std .III [3, 19] "Verifiability, the paragraph beginning \"The call instruction can also be used\" (\"The call instruction can also be used to call an object’s base class constructor, or to initialize a value type location by calling an appropriate constructor, both of which are treated as special cases by verification.\")")
        , .text (std .II [10, 5, 1] "paragraph 1")
        , .finding (.own .uninitThis)
        , .finding (.own .constructorAgain) ]
      leftOut := some (Numeric.marksLeftOut ++ " What the call does to the mark, and that a value type \
        location is initialized, are not in the result.") }
  | .argument0 =>
    { kind := requires unverifiable
      text := "if the method is virtual and not final, and the this pointer is an object reference other \
        than a boxed value type, then it is the result of ldarg.0, ldarg 0 or ldarg.s 0, and the body of \
        the calling method has no starg.s 0, starg 0, ldarga.s 0 or ldarga 0"
      sources :=
        [ .text (std .III [3, 19] "Verifiability, the paragraph beginning \"When using the call opcode to call a non-final virtual method\"")
        , .text (std .III [3, 19] "Description, special case 1, the note")
        , .finding (.own .argument0)
        , .finding (.objects (.numeric .genericOperand)) ]
      leftOut := some "Where the this pointer comes from is not in the state, and is input, as is what \
        the body contains." }

instance : Clauses Clause Cited where
  info := Clause.info
  all :=
    [ .calls .tailRet, .calls .tailOutside, .calls .tailElse, .calls .delegates, .calls .method
    , .calls .global, .calls .accessible, .calls .address, .calls .byrefReturn, .calls .tailResult
    , .notAbstract, .beginInvoke, .interfaceCall, .staticTarget, .implementor
    , .calls .stack, .calls .initialized, .calls .thisCorrect, .calls .thisVerifiable, .calls .correct
    , .calls .verifiable, .calls .tailStack, .calls .tailPointers, .chain, .argument0
    , .calls .result ]

/-! ## The rule -/

def shape : Shape Clause :=
  beforeShape .calls <|
  methodShape .calls <|
  .test .notAbstract <|
  .test .beginInvoke <|
  .test .interfaceCall <|
  .test .staticTarget <|
  .test .implementor <|
  stackShape .calls <|
  .test .chain <|
  .test .argument0 <|
  .done (.calls .result)

/-- `p`: the program; `rd`: the reading of the shared definitions in force; `pre`: the record of the
prefixes; `implements`: the type that `constrained.` names is constrained to implement the interface that
the method belongs to; `callee`: the method that the token names; `c`: what the rule reads of the calling
method; `argumentIsUninitThis`, `thisIsUninitThis`: some argument, and the `this` pointer, is an
uninitialized `this`; `s`: the state before the instruction; `d`: the decisions the rule needs. -/
def rule {Tok : Type} (p : Program) (rd : Reading) (pre : Prefixed) (implements : Bool)
    (callee : Option Callee) (c : Caller Tok) (argumentIsUninitThis thisIsUninitThis : Bool)
    (s : State Ty) (d : ∀ m : {m // m ∈ callee}, Decisions p rd pre m.val c.returns s.stack) :
    Rule Clause (Succ Ty) shape :=
  beforeLines Clause.calls pre c <|
  methodLines Clause.calls p rd pre callee c.returns (fun m => (d m).result) fun m =>
  .test Clause.notAbstract (pre.constrained = none → m.val.isAbstract = false) <|
  .test Clause.beginInvoke (m.val.isBeginInvoke = false) <|
  .test Clause.interfaceCall (m.val.takesThis = true → ofInterface m.val = false) <|
  .test Clause.staticTarget (pre.constrained.isSome = true →
    m.val.takesThis = false ∧ m.val.isVirtual = true ∧ ofInterface m.val = true) <|
  .test Clause.implementor (pre.thisType.isSome = true → implements = true) <|
  stackLines Clause.calls p rd pre m.val s.stack argumentIsUninitThis (d m) fun q =>
  .test Clause.chain (thisIsUninitThis = true → m.val.isChainConstructor = true) <|
  .test Clause.argument0 (∀ a ∈ q.this, bound m.val a = true →
    c.thisIsArgument0 = true ∧ c.writesArgument0 = false) <|
  resultLine Clause.calls rd pre m.val s q

def family : Family Clause where
  name := "call"
  forms := ["call method"]
  parameters := "the method token, and the record of the prefixes on the instruction"
  describedIn := std .III [3, 19] "whole section"
  shape := shape
  authorship := .blind

/-! ## Checks on the form -/

theorem eachClauseOnce : family.eachClauseOnce = true := by decide
theorem noStrayClause : family.noStrayClause = true := by decide
theorem sourced : family.sourced = true := by decide
theorem wellKinded : shape.wellKinded = true := by decide
theorem findingsCited :
    family.findingsCited
      [ .own .argumentTypes, .own .badToken, .own .abstractCall, .own .byrefReturn, .own .thisSignature
      , .own .argument0, .own .controlledThis, .own .interfaceCall, .own .byrefLike, .own .tailThis
      , .own .framePointers, .own .tailFault, .own .tailCrossReference, .own .tailFallsThrough
      , .own .voidResult, .own .uninitThis, .own .constrainedCall, .own .beginInvoke, .own .endInvoke
      , .own .genericConstraints, .own .access, .own .explicitThis, .own .globalMethod
      , .own .constructorAgain, .objects (.numeric .genericOperand)
      , .objects (.types .controlledPointers) ] = true := by decide

/-- No validity clause of this rule needs a verifiability clause. -/
theorem crossVerdict : shape.crossVerdict = [] := by decide

/-- What the definitions of this module rest on. -/
def callStated : List (Stated Calls.FindingId) :=
  [ { declarations :=
        [ "Codicil.Call.Bound", "Codicil.Call.bound", "Codicil.Call.bound_iff"
        , "Codicil.Call.ofInterface" ]
      defines := "which calls of a virtual method shall be on argument 0 of the calling method, and \
        which methods belong to an interface"
      cites :=
        [ std .III [3, 19] "Verifiability, the paragraph beginning \"When using the call opcode to call a non-final virtual method\""
        , std .III [3, 19] "Description, special case 1, the note"
        , std .II [13, 3] "Table II.2, the row for call" ]
      findings := [ .argument0, .interfaceCall ]
      elsewhere := [129] } ]

/-! ## Examples

They run the checker on the program `Siblings.program` of `Codicil/Types/Laws.lean`, in which two
classes, `left` and `right`, extend System.Object, here `root`. Each decision of a relation is
built from a proof: `pair` takes one from the procedures of `Codicil/Types/Decide.lean`. Lean's
kernel checks each example by evaluation. A passing example shows only that the checker agrees
with what its author expected. A stack is written top first. -/

namespace Examples

open Siblings Objects.Examples Newobj.Examples
open Codicil.Numeric (int32 int64 nativeInt)
open Codicil.Numeric.Examples (ftn value)
open Codicil.LoadsStores.Examples (boxed_not_byref byref_not_byref native_not_byref controlled_not_byref
  native_not_left)

/-- An interface. -/
abbrev iface : Ty := .named .iface 7 .nil

/-- A static method of `left`, with nothing against it. -/
def static (params : List Ty) (ret : Ty := .void) : Callee :=
  { owner := some left, takesThis := false, params, ret }

/-- An instance method of `owner`, not virtual, with nothing against it. -/
def onInstance (owner : Ty) (params : List Ty := []) (ret : Ty := .void) : Callee :=
  { owner := some owner, takesThis := true, params, ret }

/-- A protected block over the addresses 0 and 1 with a filter at 2 and its handler at 3, and one over 4
with a fault handler at 5. -/
def table : Exceptions.Table Nat := [⟨0, 2, 3, 1, .filtered 2⟩, ⟨4, 1, 5, 1, .fault⟩]

/-- A call at the address 8, outside every block, in a method that returns void, with no ret after it
and with a `this` of unknown origin. -/
def site : Caller Nat :=
  { table, address := 8, returns := .void, nextIsRet := false, thisIsArgument0 := false
    writesArgument0 := false }

/-- The same, with a ret after it. -/
def beforeRet : Caller Nat := { site with nextIsRet := true }

/-- A decision for the method that is there. -/
def forMethod {p : Program} {rd : Reading} {pre : Prefixed} {m : Callee} {returns : Ty}
    {stack : List Ty} (d : Decisions p rd pre m returns stack) :
    ∀ n : {n // n ∈ some m}, Decisions p rd pre n.val returns stack := by
  rintro ⟨n, hn⟩
  change some m = some n at hn
  cases Option.some.inj hn
  exact d

/-- call of `m`. The decisions are found by the procedures where they settle them. -/
def run (m : Callee) (stack : List Ty) (pre : Prefixed := {}) (c : Caller Nat := site)
    (implements : Bool := true) (argumentUninit thisUninit : Bool := false) (p : Program := program)
    (r : pre.tail = true → Decidable (Holds p .working (.assign m.ret c.returns)) := by
      first | exact fun h => absurd h (by decide) | exact fun _ => settled (by decide))
    (t : pre.constrained = none → Decides p .working (verifies .working)
        ((receiver m stack).map seen) (thisSig m) := by
      first
        | exact fun h => absurd h (by decide)
        | exact fun _ => noFirst
        | exact fun _ => noSecond
        | exact fun _ => pair)
    (a : Newobj.EachDecision (VerifierIn p .working) (taken m stack) m.params := by
      exact settledEach _ _ (by decide)) :
    Result Clause (Succ Ty) :=
  (rule p .working pre implements (some m) c argumentUninit thisUninit ⟨stack⟩
    (forMethod ⟨r, t, a⟩)).run

/-- An accepted call that leaves this stack. -/
def leaves (stack : List Ty) : Result Clause (Succ Ty) := .ok (.fallThrough ⟨stack⟩)

/-- A `this` that is not related to the type of the signature. -/
@[instance_reducible] def thisApart {x y : Ty} (h : ¬ VerifierIn program .working x y) :
    Decides program .working (verifies .working) (some x) (some y) := given (isFalse h)

/-- In `Siblings.program`, under the working choices, whatever a type with the intermediate type int64 is
related to has that intermediate type too. -/
theorem from_int64 {f : Fact} (h : Holds program .working f) :
    let R := fun t => intermediateIn .working t = int64
    match f with
    | .sig x y | .method x y | .loc x y | .assign x y | .ver x y => R x → R y
    | _ => True := by
  dsimp only
  have fixed : ∀ t, intermediateIn .working (verificationIn .working t) = intermediateIn .working t := by
    intro t; simp only [intermediateIn, verification_fixed]
  induction h with
  | same | identity | equal => exact id
  | through _ _ a b | chain _ _ a b => exact fun e => b (a e)
  | methods _ a | ordinary _ _ _ a | compatible _ a | assignment _ a => exact a
  | representation e => simp only [e]; exact id
  | native32 a _ | toNative a _ => intro e; rw [e] at a; cases a
  | @via t v u _ _ a b =>
    simp only [fixed] at a b
    exact fun e => b (a e)
  | @parent t _ hr _ | @implements t _ hr _ =>
    intro e
    exfalso
    clear fixed
    cases t <;> first
      | (cases hr; done)
      | cases e
  | vectors | arrays | list | variant | signature | pointers | controlled | restrict
  | boxParent | boxInterface | constraintType | nullRef => intro e; cases e
  | _ => trivial

/-- An int64 is not related to an int32. -/
theorem int64_not_int32 : ¬ Verifier program int64 int32 := fun h => by
  cases from_int64 h rfl

/-! ### The method and the arguments -/

-- Static methods: no parameter; two, in the order they were pushed; a value returned, in its
-- intermediate type.
example : run (static []) [.null] = leaves [.null] := by decide
example : run (static [int32, root]) [left, int32, .null] = leaves [.null] := by decide
example : run (static [] .boolean) [.null] = leaves [int32, .null] := by decide
example : (run (static [int32, left]) [int32, left, .null]
    (a := (isFalse left_not, isFalse int32_not_left, ()))).failed
    = [.calls .correct, .calls .verifiable] := by decide

-- Instance methods of a class, through the class, a derived class and null.
example : run (onInstance left) [left, .null] = leaves [.null] := by decide
example : run (onInstance root [int32] left) [int32, left, .null] = leaves [left, .null] := by decide
example : run (onInstance left) [.null, .null] = leaves [.null] := by decide

-- A token that names nothing.
example : (rule (Tok := Nat) program .working {} true none site false false ⟨[]⟩
    (fun m => nomatch m.property)).run.failed = [.calls .method] := by decide
example : (rule (Tok := Nat) program .working {} true none site false false ⟨[]⟩
    (fun m => nomatch m.property)).run.verdict? = some .invalid := by decide

-- An instance method outside any type (F-289): invalid.
example : (run { onInstance left with owner := none } [left]).failed = [.calls .global] := by decide
example : (run { onInstance left with owner := none } [left]).verdict? = some .invalid := by decide
example : run { static [] with owner := none } [] = leaves [] := by decide

-- A method that is not accessible: unverifiable.
example : (run { static [] with accessible := false } []).failed = [.calls .accessible] := by decide
example : (run { static [] with accessible := false } []).verdict? = some .unverifiable := by decide

-- An abstract method (F-017): invalid.
example : (run { onInstance left with isAbstract := true, isFinal := true } [left]).failed
    = [.notAbstract] := by decide
example : (run { onInstance left with isAbstract := true } [left]).verdict? = some .invalid := by
  decide

-- BeginInvoke (F-284): invalid.
example : (run { onInstance left with isBeginInvoke := true } [left]).failed = [.beginInvoke] := by
  decide
example : (run { onInstance left with isBeginInvoke := true } [left]).verdict? = some .invalid := by
  decide

-- An instance method of an interface that is not abstract (F-271): invalid. Author 1's reading accepts
-- it. A static one is accepted.
example : (run (onInstance iface) [iface]).failed = [.interfaceCall] := by decide
example : (run (onInstance iface) [iface]).verdict? = some .invalid := by decide
example : (run (onInstance iface) [iface]).restsOn shape = [.own .interfaceCall] := by decide
example : run { static [] with owner := some iface } [] = leaves [] := by decide

-- The depth of the stack: one item for each parameter, and one for this.
example : (run (static [int32]) []).failed = [.calls .stack] := by decide
example : (run (static [int32]) []).verdict? = some .invalid := by decide
example : run (static [int32]) [int32] = leaves [] := by decide
example : (run (onInstance left [int32]) [int32]).failed = [.calls .stack] := by decide
example : run (onInstance left [int32]) [int32, left] = leaves [] := by decide

-- An argument of the wrong type (F-001): invalid, for an unrelated class, and for an int64 and an object
-- where an int32 is asked for. The former working choice makes each unverifiable, and author 2's reading
-- the first.
example : (run (static [right]) [left]).failed = [.calls .correct, .calls .verifiable] := by decide
example : (run (static [right]) [left]).verdict? = some .invalid := by decide
example : (run (static [int32]) [int64] (a := (isFalse int64_not_int32, ()))).failed
    = [.calls .correct, .calls .verifiable] := by decide
example : (run (static [int32]) [int64] (a := (isFalse int64_not_int32, ()))).verdict? = some .invalid := by
  decide
example : (run (static [int32]) [root] (a := (isFalse root_not, ()))).verdict? = some .invalid := by
  decide
-- A native int, and an unmanaged pointer, for a managed pointer: correct, and unverifiable.
example : (run (static [.byref int32]) [nativeInt]
    (a := (isFalse (native_not_byref _), ()))).failed = [.calls .verifiable] := by decide
example : (run (static [.byref int32]) [nativeInt]
    (a := (isFalse (native_not_byref _), ()))).verdict? = some .unverifiable := by decide
example : (run (static [.byref int32]) [.unmanaged int32]
    (a := (isFalse (native_not_byref _), ()))).failed = [.calls .verifiable] := by decide
-- A native int for a class, and a controlled-mutability managed pointer for an ordinary one: invalid.
example : (run (static [left]) [nativeInt] (a := (isFalse native_not_left, ()))).verdict?
    = some .invalid := by decide
example : (run (static [.byref int32]) [.controlled int32]
    (a := (isFalse (controlled_not_byref _ _), ()))).verdict? = some .invalid := by decide
-- A typed reference for one: accepted. Table III.9 as printed marks it invalid.
example : run (static [.typedref]) [.typedref] = leaves [] := by decide

-- A boxed generic parameter where its constraint, itself a generic parameter, is asked for: accepted.
-- Author 2's reading of F-001 rejects it.
example : run (static [.param 0]) [.boxed (.param 1)] (p := generic) = leaves [] := by decide

-- An uninitialized this as an argument (F-279): unverifiable.
example : (run (static [left]) [left] (argumentUninit := true)).failed = [.calls .initialized] := by
  decide
example : (run (static [left]) [left] (argumentUninit := true)).verdict? = some .unverifiable := by
  decide

/-! ### The this pointer -/

-- A this of an unrelated class: invalid.
example : (run (onInstance right) [left]).failed = [.calls .thisCorrect, .calls .thisVerifiable] := by
  decide
example : (run (onInstance right) [left]).verdict? = some .invalid := by decide

/-- System.Int32::ToString: a virtual method that a value type defines itself. -/
def toString : Callee := { onInstance int32 [] left with isVirtual := true }

-- The example of §II.13.3 (F-268): the address of an int32 local, and call of System.Int32::ToString.
-- Accepted. By sub-item 3 of §I.8.6.1.5 as printed it is invalid. The boxed value is invalid.
example : run toString [.byref int32] = leaves [left] := by decide
-- The same where the pointer is argument 0 of the caller (F-269): accepted too.
example : run toString [.byref int32] (c := { site with thisIsArgument0 := true }) = leaves [left] := by
  decide
example : (run toString [.boxed int32] (t := fun _ => thisApart (boxed_not_byref _ _))).failed
    = [.calls .thisCorrect, .calls .thisVerifiable] := by decide
example : (run toString [.boxed int32] (t := fun _ => thisApart (boxed_not_byref _ _))).verdict?
    = some .invalid := by decide

-- The same for a method that is not virtual, and for a declared value type.
example : run (onInstance int32) [.byref int32] = leaves [] := by decide
example : run (onInstance value) [.byref value] = leaves [] := by decide

-- Through a controlled-mutability managed pointer (F-270): accepted.
example : run (onInstance value) [.controlled value] = leaves [] := by decide

-- A native int as the this of a method of a value type (§I.12.4.1.4): correct, and unverifiable. As
-- the this of a method of a class: invalid.
example : (run (onInstance value) [nativeInt]
    (t := fun _ => thisApart (native_not_byref _))).failed = [.calls .thisVerifiable] := by decide
example : (run (onInstance value) [nativeInt]
    (t := fun _ => thisApart (native_not_byref _))).verdict? = some .unverifiable := by decide
example : (run (onInstance left) [nativeInt]
    (t := fun _ => thisApart native_not_left)).verdict? = some .invalid := by decide

-- An explicit this (F-288) is the type that the signature gives.
example : run { onInstance left with explicitThis := some (.byref left) } [.byref left] = leaves [] := by
  decide
example : (run { onInstance value with explicitThis := some left } [right]).failed
    = [.calls .thisCorrect, .calls .thisVerifiable] := by decide

-- An uninitialized this (F-279): accepted by a constructor of the class or its base class only.
example : run { onInstance root with isChainConstructor := true } [left] (thisUninit := true)
    = leaves [] := by decide
example : (run (onInstance left) [left] (thisUninit := true)).failed = [.chain] := by decide
example : (run (onInstance left) [left] (thisUninit := true)).verdict? = some .unverifiable := by
  decide
-- A constructor of an object that is initialized (F-290): accepted.
example : run { onInstance left with isChainConstructor := true } [left] = leaves [] := by decide

/-- A virtual method of `left`, not final. -/
def virtual : Callee := { onInstance left with isVirtual := true }

/-- The site in a body where `this` is the result of ldarg.0. -/
def ofArgument0 : Caller Nat := { site with thisIsArgument0 := true }

-- A virtual method that is not final: accepted on argument 0 only, in a body that neither stores to it
-- nor takes its address.
example : run virtual [left] (c := ofArgument0) = leaves [] := by decide
example : (run virtual [left]).failed = [.argument0] := by decide
example : (run virtual [left]).verdict? = some .unverifiable := by decide
example : (run virtual [left] (c := { ofArgument0 with writesArgument0 := true })).failed
    = [.argument0] := by decide
example : run { virtual with isFinal := true } [left] = leaves [] := by decide
-- null, too, is an object reference.
example : (run virtual [.null]).failed = [.argument0] := by decide

-- A boxed value type is exempt. A boxed generic parameter is not (F-269), as long as it counts as an
-- object reference (F-129).
example : run { virtual with owner := some root } [.boxed int32] = leaves [] := by decide
example : (run virtual [.boxed (.param 2)] (p := generic)).failed = [.argument0] := by decide
example : (run virtual [.boxed (.param 2)] (p := generic)).restsOn shape
    = [.own .argument0, .objects (.numeric .genericOperand)] := by decide

/-! ### readonly. and constrained. -/

/-- The Address method of a general array of `left` of rank 2. -/
def address : Callee :=
  { onInstance (.array (.general 1) left) [int32, int32] (.byref left) with isArrayAddress := true }

-- A call of the Address method of an array (F-023): unverifiable, with readonly. and without. Author 2's
-- reading accepts both.
example : (run address [int32, int32, .array (.general 1) left]).failed = [.calls .byrefReturn] := by
  decide
example : (run address [int32, int32, .array (.general 1) left]).verdict? = some .unverifiable := by
  decide
example : (run address [int32, int32, .array (.general 1) left] { readonly := true }).failed
    = [.calls .byrefReturn] := by decide
-- What the rule would push: a controlled-mutability managed pointer after readonly.
example : pushed .working true (.byref left) = some (.controlled left) := by decide
example : pushed .working false (.byref left) = some (.byref left) := by decide
example : pushed .working true (.byref .boolean) = some (.controlled .boolean) := by decide
example : pushed .working true .boolean = some int32 := by decide

/-- An enumeration over int32. -/
def enum : Ty := .enumeration 3 .w32 false

-- After readonly., for an array of an enumeration (F-032): the pointer pushed is to the enumeration under
-- the working choice, and to int32 where the element is reduced as for an ordinary managed pointer. The
-- examples of ldflda and stfld go on with the two. The call itself is unverifiable by F-023, and that
-- rejection does not rest on F-032.
example : pushed .working true (.byref enum) = some (.controlled enum) := by decide
example : pushed .controlledAsOrdinary true (.byref enum) = some (.controlled int32) := by decide
example : (run { address with owner := some (.array (.general 1) enum), ret := .byref enum }
      [int32, int32, .array (.general 1) enum] { readonly := true }).restsOn shape
    = [.own .byrefReturn, .own .byrefLike] := by decide
-- readonly. on another method: invalid.
example : (run (static []) [] { readonly := true }).failed = [.calls .address] := by decide
example : (run (static []) [] { readonly := true }).verdict? = some .invalid := by decide

-- A method that returns a typed reference, or another byref-like type (F-272): unverifiable.
example : (run (static [] .typedref) []).failed = [.calls .byrefReturn] := by decide
example : (run { static [] value with returnsByrefLike := true } []).failed = [.calls .byrefReturn] := by
  decide
example : (run (static [] .typedref) []).verdict? = some .unverifiable := by decide

/-- A virtual static method of an interface, abstract. -/
def staticVirtual : Callee :=
  { owner := some iface, takesThis := false, params := [int32], ret := .void, isVirtual := true
    isAbstract := true }

/-- The record of constrained. with `left`. -/
def onLeft : Prefixed := { constrained := some (some left) }

/-- The record of constrained. with an operand that names no type. -/
def onNothing : Prefixed := { constrained := some none }

-- constrained. call (F-282) of a virtual static method of an interface, which may be abstract.
example : run staticVirtual [int32] onLeft = leaves [] := by decide
example : (run staticVirtual [int32]).failed = [.notAbstract] := by decide
example : (run staticVirtual [int32] onLeft (implements := false)).failed = [.implementor] := by decide
example : (run staticVirtual [int32] onLeft (implements := false)).verdict? = some .unverifiable := by
  decide
-- Of a static method that is not virtual, one of a class, and an instance method: invalid.
example : (run { staticVirtual with isVirtual := false } [int32] onLeft).failed = [.staticTarget] := by
  decide
example : (run { staticVirtual with owner := some left } [int32] onLeft).failed = [.staticTarget] := by
  decide
example : (run { staticVirtual with takesThis := true, isFinal := true } [int32, left] onLeft).failed
    = [.interfaceCall, .staticTarget] := by decide
example : (run (static []) [] onLeft).verdict? = some .invalid := by decide
-- An abstract method of another sort, after the prefix, fails that clause and not the one on bodies.
example : (run { static [] with isAbstract := true } [] onLeft).failed = [.staticTarget] := by decide
-- An operand that names no type, which the rule on the list makes invalid: what depends on the prefix alone
-- is still asked of the method, and what reads the type is not.
example : (run (static []) [] onNothing).failed = [.staticTarget] := by decide
example : run staticVirtual [int32] onNothing (implements := false) = leaves [] := by decide
example : (run (onInstance right) [left] onNothing).failed = [.staticTarget] := by decide

/-! ### tail. -/

/-- The record of tail. -/
def tail : Prefixed := { tail := true }

-- Accepted: void to void (F-278); a class to its base class, with an argument and a this.
example : run (static []) [] tail beforeRet = leaves [] := by decide
example : run (onInstance left [int32] left) [int32, left] tail { beforeRet with returns := root }
    = leaves [left] := by decide

-- Each of the five conditions, failing alone. No ret after it.
example : (run (static []) [] tail).failed = [.calls .tailRet] := by decide
example : (run (static []) [] tail).verdict? = some .invalid := by decide
-- Within a protected block, a filter, a handler, and a fault handler (F-275).
example : (run (static []) [] tail { beforeRet with address := 1 }).failed = [.calls .tailOutside] := by
  decide
example : (run (static []) [] tail { beforeRet with address := 2 }).failed = [.calls .tailOutside] := by
  decide
example : (run (static []) [] tail { beforeRet with address := 3 }).failed = [.calls .tailOutside] := by
  decide
example : (run (static []) [] tail { beforeRet with address := 5 }).failed = [.calls .tailOutside] := by
  decide
example : (run (static []) [] tail { beforeRet with address := 5 }).verdict? = some .invalid := by
  decide
-- A return type that does not match: another class, a value for void, and void for a value.
example : (run (static [] left) [] tail { beforeRet with returns := right }).failed
    = [.calls .tailResult] := by decide
example : (run (static [] left) [] tail { beforeRet with returns := right }).verdict?
    = some .invalid := by decide
example : (run (static [] left) [] tail beforeRet).failed = [.calls .tailResult] := by decide
example : (run (static []) [] tail { beforeRet with returns := left }).failed
    = [.calls .tailResult] := by decide
-- Something beneath the arguments.
example : (run (static [int32]) [int32, .null] tail beforeRet).failed = [.calls .tailStack] := by decide
example : (run (static [int32]) [int32, .null] tail beforeRet).verdict? = some .invalid := by decide
-- A managed pointer passed: as an argument, as this (F-273) and as a controlled-mutability this; a
-- typed reference and another byref-like type (F-272). Unverifiable.
example : (run (static [.byref left]) [.byref left] tail beforeRet).failed
    = [.calls .tailPointers] := by decide
example : (run (static [.byref left]) [.byref left] tail beforeRet).verdict?
    = some .unverifiable := by decide
example : (run (onInstance value) [.byref value] tail beforeRet).failed = [.calls .tailPointers] := by
  decide
example : (run (onInstance value) [.controlled value] tail beforeRet).failed
    = [.calls .tailPointers] := by decide
example : (run (static [.typedref]) [.typedref] tail beforeRet).failed = [.calls .tailPointers] := by
  decide
example : (run { static [value] with takesByrefLike := true } [value] tail beforeRet).failed
    = [.calls .tailPointers] := by decide
-- Without tail. none of them is asked.
example : run { static [value] with takesByrefLike := true } [value, .null] = leaves [.null] := by
  decide
example : run (static [] left) [] (c := { site with address := 1 }) = leaves [left] := by decide

/-! ### What an outcome rests on -/

-- Every clause that fails is reported, in the order of the rule.
example : (run { static [.byref left] (.byref left) with accessible := false } [.byref left, .null]
      tail site (r := fun _ => settled (by decide))).failed
    = [.calls .tailRet, .calls .accessible, .calls .byrefReturn, .calls .tailResult, .calls .tailStack
      , .calls .tailPointers] := by decide

-- A wrong argument rests on the finding about the types of arguments.
example : ((run (static [right]) [left]).restsOn shape).contains (.own .argumentTypes) = true := by
  decide
-- An accepted call rests on the findings that have a reading that would reject it.
example : ((run toString [.byref int32]).restsOn shape).contains (.own .thisSignature) = true := by
  decide
-- F-032 is one, for the type pushed. It is reported for every accepted call, since what an outcome rests
-- on is found clause by clause.
example : ((run (static []) []).restsOn shape).contains (.objects (.types .controlledPointers)) = true := by
  decide
example : (run (static []) []).basis shape = .workingChoice := by decide

end Examples

end Codicil.Call
