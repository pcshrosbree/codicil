import Codicil.Families.Branches
import Codicil.Types.Decide.Local.Examples

/-!
# ret — return from method (§III.3.57)

The rule asks that `ret` be within no protected block, filter or handler; that in a constructor
another constructor has been called; and, unless the method returns void, for a value on the stack
with nothing beneath it. The value must be no uninitialized `this`, no controlled-mutability managed
pointer, and verifier-assignable-to the declared return type; a value that fails the last condition
makes the instruction unverifiable. For a method that returns void the stack must be empty.

**A return type that holds an address.** `ret` is unverifiable in a method that returns a managed
pointer, a typed reference or a value of another byref-like type (finding F-210). Whether the return
type is a byref-like type other than the typed reference is an input about the declared type, as the
types of the library do not tell. The first sentence of §III.1.8.1.2.1 that the clause cites also
says that the call of such a method is not verifiable. That is for the rules for the calls
(`Codicil/Groups/Calls.lean`), and not for this one.

Verifier-assignable-to is `VerifierIn` of `Codicil/Types/Relations.lean`, under the reading the rule
is given. The rule takes a decision of it for the value it finds and the return type. The clause that
tests it cites the findings on the shared definitions that it depends on
(`LoadsStores.relationFindings`).

What is left out: that `this` of a value type does not escape through the value returned (finding
F-213), which the augments document asks of modules that opt in; and what the caller receives. The
marks of the uninitialized `this` are inputs.
-/

namespace Codicil.Ret

open Codicil Codicil.Types Codicil.Branches
open Codicil.LoadsStores (controlled Decision)

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## The value returned -/

/-- `Returned retType stack v rest`: a method that returns `retType` returns the value `v` from a
stack, and leaves `rest`. A method that returns void returns no value, and leaves the whole
stack. -/
def Returned (retType : Ty) (stack : List Ty) (v : Option Ty) (rest : List Ty) : Prop :=
  (retType = .void ∧ v = none ∧ rest = stack) ∨
    (retType ≠ .void ∧ ∃ x, v = some x ∧ stack = x :: rest)

/-- The value that a method with the return type returns from the stack, if there is one. -/
def valueReturned (retType : Ty) (stack : List Ty) : Option Ty :=
  match retType with
  | .void => none
  | _ => stack.head?

/-- The executable form of `Returned`: `none` if there has to be a value and the stack is empty. -/
def returned (retType : Ty) (stack : List Ty) : Option (Option Ty × List Ty) :=
  match retType, stack with
  | .void, stack => some (none, stack)
  | _, x :: rest => some (some x, rest)
  | _, [] => none

theorem returned_iff (retType : Ty) (stack : List Ty) (v : Option Ty) (rest : List Ty) :
    Returned retType stack v rest ↔ returned retType stack = some (v, rest) := by
  unfold Returned
  cases retType <;> cases stack <;> simp [returned] <;> grind

theorem returned_value {retType : Ty} {stack : List Ty} {x : Option Ty × List Ty}
    (h : x ∈ returned retType stack) : x.1 = valueReturned retType stack := by
  cases retType <;> cases stack <;> simp [returned] at h <;> subst h <;> rfl

/-- Whether the value `v`, if there is one, is verifier-assignable-to the return type: decided from
a decision for the value `w`, which is the same. -/
@[instance_reducible] def decideReturned {p : Program} {rd : Reading} {retType : Ty}
    {v w : Option Ty} (e : v = w) (d : Decision p rd w (some retType)) :
    Decidable (∀ t ∈ v, VerifierIn p rd t retType) :=
  match v, e with
  | none, _ => isTrue fun _ h => nomatch h
  | some x, e =>
    match d ⟨x, e.symm⟩ ⟨retType, rfl⟩ with
    | isTrue h => isTrue fun t ht => by cases ht; exact h
    | isFalse h => isFalse fun g => h (g x rfl)

/-- The return type is a managed pointer, a typed reference or, as the input says, another byref-like
type. -/
def HoldsAddress (retType : Ty) (otherByrefLike : Bool) : Prop :=
  (∃ v, retType = .byref v) ∨ retType = .typedref ∨ otherByrefLike = true

/-- The executable form of `HoldsAddress`. -/
def holdsAddress (retType : Ty) (otherByrefLike : Bool) : Bool :=
  match retType with
  | .byref _ | .typedref => true
  | _ => otherByrefLike

theorem holdsAddress_iff (retType : Ty) (otherByrefLike : Bool) :
    HoldsAddress retType otherByrefLike ↔ holdsAddress retType otherByrefLike = true := by
  cases retType <;> simp [HoldsAddress, holdsAddress]

/-- What the definitions of this module rest on. -/
def retStated : List (Stated Branches.FindingId) :=
  [ { declarations :=
        [ "Codicil.Ret.Returned", "Codicil.Ret.valueReturned", "Codicil.Ret.returned"
        , "Codicil.Ret.returned_iff", "Codicil.Ret.returned_value" ]
      defines := "the value that ret takes from the stack, and what it leaves"
      cites :=
        [ std .III [3, 57] "Stack Transition, and Description, paragraph 1, sentence 2" ] }
  , { declarations :=
        [ "Codicil.Ret.HoldsAddress", "Codicil.Ret.holdsAddress", "Codicil.Ret.holdsAddress_iff" ]
      defines := "whether a return type is a managed pointer or a byref-like type"
      cites :=
        [ std .I [8, 2, 1, 1] "paragraph 1, last sentence"
        , .augment "Ref Fields" "I.8.2.1.1 Managed pointers and related types" .I [8, 2, 1, 1]
        , .augment "ByRefLike types in generics" "II.10.1.7" .II [10, 1, 7] ]
      findings := [ .byrefReturn ] } ]

/-! ## Clauses -/

inductive Clause where
  | outside | holdsNoAddress | constructed | escape | value | rest | initialized | notControlled
  | verifiable | result
  deriving DecidableEq, Repr

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo Cited
  | .outside =>
    { kind := requires invalid
      text := "the instruction is within no protected block, filter or handler"
      sources :=
        [ .text (std .I [12, 4, 2, 8, 2, 3] "source, rule 1")
        , .text (std .III [3, 57] "Description, paragraph 2 (\"The ret instruction cannot be used to transfer control out of a try, filter, catch, or finally block.\")")
        , .text (std .III [3, 57] "Correctness")
        , .text (std .III [3, 34] "Description, paragraph 3 (\"it is not valid to execute a ret or leave instruction within a filter block\")")
        , .text (std .III [3, 35] "Description, paragraph 4, last sentence") ] }
  | .holdsNoAddress =>
    { kind := requires unverifiable
      text := "the declared return type is not a managed pointer, a typed reference or another \
        byref-like type; a generic parameter that allows byref-like types counts as one"
      sources :=
        [ .text (std .I [8, 2, 1, 1] "paragraph 1, last sentence (\"Using a managed pointer type for the return type of methods (§I.8.6.1.5) is not verifiable (§I.8.8).\")")
        , .text (std .III [1, 8, 1, 2, 1] "the paragraph after the informative table (\"A method can be defined as returning a managed pointer, but calls upon such methods are not verifiable. When returning byrefs, verification is done at the return site, not at the call site.\"), and its rationale")
        , .text (.augment "Ref Fields" "I.8.2.1.1 Managed pointers and related types" .I [8, 2, 1, 1])
        , .text (std .II [10, 1, 7] "the constraints on a generic parameter")
        , .text (.augment "ByRefLike types in generics" "II.10.1.7" .II [10, 1, 7])
        , .finding (.own .byrefReturn) ]
      leftOut := some "Whether the declared type is a byref-like type other than the typed \
        reference, or a generic parameter that allows such types, is an input of the rule: the \
        types of the library do not say it. That the call of such a method is not verifiable is for \
        the rules for the calls." }
  | .constructed =>
    { kind := requires unverifiable
      text := "in an object constructor, a constructor of the base class or another constructor of \
        the class has been called on this"
      sources :=
        [ .text (std .III [1, 8, 1, 4] "paragraph 2, sentence 1 (\"An object constructor shall not return unless a constructor for the base class or a different construct for the object’s class has been called on the newly constructed object.\")")
        , .finding (.own .constructorReturns), .finding (.own .objectConstructor) ]
      leftOut := some "Whether such a call has been made on every path is an input of the rule. The \
        state does not carry it." }
  | .escape =>
    { kind := allows
      text := "whether this escapes through the value returned is not asked"
      sources :=
        [ .text (.augmentHeading "Ref Fields" "III.1.7.7 Opt-in restrictions › III.1.7.7.1 (Version 11 and above) Escaping `this` from value type instance methods")
        , .finding (.own .thisEscapes) ]
      leftOut := some "In a module that opts in, valid IL ensures that this, in an instance method \
        of a value type, does not escape, and returning it is one way to escape. Whether a value \
        comes from this is a fact about the data flow of the whole method. The judgment \
        method-marks, which says what is kept along the paths of a method, keeps nothing of where \
        a pointer came from (finding F-340), so that no judgment states the condition. Where the \
        instance resides, which \
        exempts it, is a fact of run time." }
  | .value =>
    { kind := requires invalid
      text := "unless the return type is void, the stack holds a value"
      sources :=
        [ .text (std .III [3, 57] "Stack Transition (\"retVal on callee evaluation stack (not always present)\")")
        , .text (std .III [3, 57] "Description, paragraph 1, sentence 2 (\"The return type, if any, of the current method determines the type of value to be fetched from the top of the stack\")")
        , .text LoadsStores.stackHolds ] }
  | .rest =>
    { kind := requires invalid
      text := "nothing is on the stack but the value returned; if the return type is void, nothing \
        at all"
      sources :=
        [ .text (std .III [3, 57] "Description, paragraph 1, last sentence (\"The evaluation stack for the current method shall be empty except for the value to be returned.\")")
        , .text (std .I [12, 4] "the list of restrictions, item 3 (\"The evaluation stack shall be empty after the return value is popped by a ret instruction.\")")
        , .finding (.own .belowReturned) ] }
  | .initialized =>
    { kind := requires unverifiable
      text := "the value returned is not an uninitialized this"
      sources := initializedSources
      leftOut := some (Numeric.marksLeftOut ++ " Only a constructor has an uninitialized this, and \
        an instance constructor \"shall not return a value\" (§II.10.5.1), so in a method whose \
        signature is valid this condition cannot fail.") }
  | .notControlled =>
    { kind := requires invalid
      text := "the value returned is not a controlled-mutability managed pointer"
      sources := [ .text LoadsStores.controlledUses ] }
  | .verifiable =>
    { kind := requires unverifiable
      text := "the type of the value returned is verifier-assignable-to the declared return type"
      sources :=
        [ .text (std .III [3, 57] "Verifiability (\"Verification requires that the type of retVal is verifier-assignable-to the declared return type of the current method.\")")
        , .text (std .III [1, 8, 1, 2, 3] "paragraph 2 and rules 1-9")
        , .finding (.own .returnType) ]
        ++ LoadsStores.relationFindings.map fun f => .finding (.shared f) }
  | .result =>
    { kind := defines
      text := "control leaves the method; there is no fall through"
      sources :=
        [ .text (std .III [3, 57] "Description, paragraph 1, sentence 1 (\"Return from the current method.\")")
        , .text (std .III [1, 8, 1, 1] "the paragraph beginning \"With the exception of the unconditional branch instructions\", sentence 1")
        , .text noFallThrough ]
      leftOut := some "That the value goes onto the stack of the caller belongs to the rule for the \
        call. Whether a short value is truncated on the way is finding F-220. The demand of \
        §I.12.4, item 5, on the stack at the instruction after ret is for the judgment on control \
        flow in a whole method (finding F-219)." }

instance : Clauses Clause Cited where
  info := Clause.info
  all :=
    [.outside, .holdsNoAddress, .constructed, .escape, .value, .rest, .initialized, .notControlled,
     .verifiable, .result]

/-! ## The rule -/

def shape : Shape Clause :=
  .test .outside <|
  .test .holdsNoAddress <|
  .test .constructed <|
  .note .escape <|
  .bind .value <|
  .test .rest <|
  .test .initialized <|
  .test .notControlled <|
  .test .verifiable <|
  .done .result

/-- `p`: the program; `rd`: the reading of the shared definitions in force; `retType`: the declared
return type of the method, `void` if it returns nothing; `otherByrefLike`: that type is a byref-like
type other than the typed reference, or a generic parameter that allows byref-like types;
`constructorPending`: the method is an object constructor, and on some path to the instruction no
constructor of the base class, and no other constructor of the class, has been called on `this`;
`topIsUninitThis`: the value
on top of the stack is an uninitialized `this`; `table`: the method's exception table; `address`:
that of the instruction; `s`: the state before the instruction; `d`: a decision of
verifier-assignable-to for the value returned and the return type. -/
def rule {Tok : Type} (p : Program) (rd : Reading) (retType : Ty)
    (otherByrefLike constructorPending topIsUninitThis : Bool) (table : Exceptions.Table Tok)
    (address : Nat) (s : State Ty)
    [d : Decision p rd (valueReturned retType s.stack) (some retType)] :
    Rule Clause (Succ Ty) shape :=
  .test Clause.outside (Exceptions.retSource table address = true) <|
  .test Clause.holdsNoAddress (holdsAddress retType otherByrefLike = false) <|
  .test Clause.constructed (constructorPending = false) <|
  .note Clause.escape <|
  .bind Clause.value (returned retType s.stack).attach fun ⟨(v, rest), h⟩ =>
  letI := decideReturned (returned_value h) d
  .test Clause.rest (rest = []) <|
  .test Clause.initialized (v = none ∨ topIsUninitThis = false) <|
  .test Clause.notControlled (v.all (fun t => !controlled t) = true) <|
  .test Clause.verifiable (∀ t ∈ v, VerifierIn p rd t retType) <|
  .done Clause.result exits

def family : Family Clause where
  name := "ret"
  forms := ["ret"]
  parameters := "none"
  describedIn := std .III [3, 57] "whole section"
  shape := shape
  authorship := .blind

/-! ## Checks on the form -/

theorem eachClauseOnce : family.eachClauseOnce = true := by decide
theorem noStrayClause : family.noStrayClause = true := by decide
theorem sourced : family.sourced = true := by decide
theorem wellKinded : shape.wellKinded = true := by decide
theorem findingsCited :
    family.findingsCited
      ([ .own .byrefReturn, .own .constructorReturns, .own .objectConstructor, .own .thisEscapes
       , .own .belowReturned, .own .uninitThis, .own .returnType ]
        ++ LoadsStores.relationFindings.map .shared) = true := by decide

/-- No validity clause of this rule needs a verifiability clause. -/
theorem crossVerdict : shape.crossVerdict = [] := by decide

/-! ## Examples

They run the checker on the program `Siblings.program` of `Codicil/Types/Laws.lean`, in which two
classes, `left` and `right`, extend System.Object, here `root`. Each takes a decision of
verifier-assignable-to that is built from a proof. Lean's kernel checks each by evaluation. A
passing example shows only that the checker agrees with what its author expected. -/

namespace Examples

open Siblings LoadsStores.Examples

/-- A protected block over 0 and 1 with a filter at 2 and its handler at 3. -/
def table : Exceptions.Table Nat := [⟨0, 2, 3, 1, .filtered 2⟩]

/-- A return at the address 4, outside every block, unless another is given, from a method that
returns `retType`. The value returned is on top of the stack. -/
def run (retType : Ty) (stack : List Ty)
    (d : Decision program .working (valueReturned retType stack) (some retType))
    (address : Nat := 4) (otherByrefLike : Bool := false) (constructorPending : Bool := false)
    (topIsUninitThis : Bool := false) : Result Clause (Succ Ty) :=
  (@rule Nat program .working retType otherByrefLike constructorPending topIsUninitThis table
    address ⟨stack⟩ d).run

/-- int32. -/
def i32 : Ty := .integer .w32 false
/-- int64. -/
def i64 : Ty := .integer .w64 false
/-- native int. -/
def native : Ty := .integer .native false
/-- A value type. -/
def v : Ty := .named .value 9 .nil

-- Accepted: a class as its base class, null as a class, an int32 as a bool, a native int as an
-- int32, a value type as itself, and nothing from a method that returns void.
example : run root [left] (yes upper.1) = .ok ⟨none, []⟩ := by decide
example : run root [.null] (yes (.nullRef rfl)) = .ok ⟨none, []⟩ := by decide
example : run .boolean [i32] (yes (.assignment (.representation rfl))) = .ok ⟨none, []⟩ := by decide
example : run i32 [native] (yes (.assignment (.native32 rfl rfl))) = .ok ⟨none, []⟩ := by decide
example : run v [v] (yes .equal) = .ok ⟨none, []⟩ := by decide
example : run .void [] (noTop _) = .ok ⟨none, []⟩ := by decide

-- A class as an unrelated class: unverifiable, by the working choice of finding F-209. The
-- rejection rests on every finding that the failed clause cites.
example : (run right [left] (no incomparable.1)).failed = [.verifiable] := by decide
example : (run right [left] (no incomparable.1)).verdict? = some .unverifiable := by decide
example : (run right [left] (no incomparable.1)).restsOn shape
    = .own .returnType :: LoadsStores.relationFindings.map .shared := by decide

-- A native int as a class: unverifiable. Author 2's reading of finding F-209 makes it invalid.
example : (run left [native] (no native_not_left)).failed = [.verifiable] := by decide
example : (run left [native] (no native_not_left)).verdict? = some .unverifiable := by decide

-- Within a protected block, a filter and a handler: invalid.
example : (run root [left] (yes upper.1) (address := 1)).failed = [.outside] := by decide
example : (run root [left] (yes upper.1) (address := 2)).failed = [.outside] := by decide
example : (run root [left] (yes upper.1) (address := 3)).failed = [.outside] := by decide
example : (run root [left] (yes upper.1) (address := 1)).verdict? = some .invalid := by decide

-- A managed pointer, although the value is verifier-assignable-to the return type: unverifiable, by
-- the working choice of finding F-210. Author 1's reading accepts it.
example : (run (.byref left) [.byref left] (yes .equal)).failed = [.holdsNoAddress] := by decide
example : (run (.byref left) [.byref left] (yes .equal)).verdict? = some .unverifiable := by decide
example : (run (.byref left) [.byref left] (yes .equal)).restsOn shape = [.own .byrefReturn] := by
  decide

-- A typed reference; another byref-like type, and a generic parameter that allows such types, as
-- the input says: unverifiable.
example : (run .typedref [.typedref] (yes .equal)).failed = [.holdsNoAddress] := by decide
example : (run .typedref [.typedref] (yes .equal)).verdict? = some .unverifiable := by decide
example : (run v [v] (yes .equal) (otherByrefLike := true)).failed = [.holdsNoAddress] := by decide
example : (run (.param 0) [.param 0] (yes .equal) (otherByrefLike := true)).failed
    = [.holdsNoAddress] := by decide
example : run (.param 0) [.param 0] (yes .equal) = .ok ⟨none, []⟩ := by decide

-- In a constructor, before another constructor is called: unverifiable.
example : (run .void [] (noTop _) (constructorPending := true)).failed = [.constructed] := by decide
example : (run .void [] (noTop _) (constructorPending := true)).verdict? = some .unverifiable := by
  decide
example : (run .void [] (noTop _) (constructorPending := true)).restsOn shape
    = [.own .constructorReturns, .own .objectConstructor] := by decide

-- The depth of the stack. A method that returns a value: none is too few, and two are too many.
-- One that returns void: one is too many. All invalid. The mark of an uninitialized this on a stack
-- from which nothing is returned is not read.
example : (run root [] (noTop _)).failed = [.value] := by decide
example : (run root [] (noTop _)).verdict? = some .invalid := by decide
example : (run root [left, .null] (yes upper.1)).failed = [.rest] := by decide
example : (run root [left, .null] (yes upper.1)).verdict? = some .invalid := by decide
example : (run root [left, .null] (yes upper.1)).restsOn shape = [.own .belowReturned] := by decide
example : (run .void [left] (noTop _)).failed = [.rest] := by decide
example : (run .void [left] (noTop _)).verdict? = some .invalid := by decide
example : (run .void [left] (noTop _) (topIsUninitThis := true)).failed = [.rest] := by decide

-- An uninitialized this: unverifiable, by the working choice of finding F-202.
example : (run root [left] (yes upper.1) (topIsUninitThis := true)).failed = [.initialized] := by
  decide
example : (run root [left] (yes upper.1) (topIsUninitThis := true)).verdict?
    = some .unverifiable := by decide
example : (run root [left] (yes upper.1) (topIsUninitThis := true)).restsOn shape
    = [.own .uninitThis] := by decide

-- A controlled-mutability managed pointer from a method that returns a managed pointer: invalid.
example : (run (.byref left) [.controlled left] (no (controlled_not_byref _ _))).failed
    = [.holdsNoAddress, .notControlled, .verifiable] := by decide
example : (run (.byref left) [.controlled left] (no (controlled_not_byref _ _))).verdict?
    = some .invalid := by decide

/-- The decision for a pair that is related, in any program. -/
@[instance_reducible] def related {p : Program} {rd : Reading} {x y : Ty} (h : VerifierIn p rd x y) :
    Decision p rd (some x) (some y) := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  change some x = some a at ha
  change some y = some b at hb
  cases Option.some.inj ha
  cases Option.some.inj hb
  exact isTrue h

-- A boxed generic parameter returned as its constraint type, int8, in a program in which every
-- parameter has that constraint: accepted, since the relation holds. The relation is proved from the search of
-- `Codicil/Types/Decide/Local/`.
example : (@rule Nat Decide.Local.Examples.byteConstraint .working (.integer .w8 false) false false false table 4
      ⟨[.boxed (.param 0)]⟩ (related (Decide.Local.sound (by decide)))).run = .ok ⟨none, []⟩ := by
  decide

end Examples

end Codicil.Ret
