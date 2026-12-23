import Codicil.Families.Call

/-!
# callvirt — call a method associated, at runtime, with an object (§III.4.2)

Most conditions are those that `call` has too, and stand in `Codicil/Groups/Calls.lean`. This module adds
what `callvirt` asks and `call` does not, `constrained.` included: the prefix is no family of its own, and
its conditions are clauses of this rule.

**The method** takes a `this` pointer. It need not be virtual (finding F-019). There is no condition about
value types (finding F-018), and none about constructors (finding F-281). The `this` pointer is never an
uninitialized `this` (finding F-279).

**After `constrained.`** the value in the place of `this`, ptr, is a managed pointer to the type that the
prefix names, thisType. A ptr that is no managed pointer is invalid, and one to another type unverifiable
(findings F-024 and F-025). thisType is a type that the prefix has a meaning for; any other is invalid. A
typed reference is one, and is unverifiable, since it has no boxed form (finding F-283). In place
of ptr, the boxed form of thisType is compared with the class that the method belongs to, or with an
explicit type of `this` (`Compared`, `comparedWith`, finding F-013). No condition on the type of ptr itself
against the signature remains.

The record of the prefixes comes from the rule on the list of prefixes (`Codicil/Groups/Prefixes.lean`).

What is left out: how the method is found when the program runs, and the exceptions thrown then.
-/

namespace Codicil.Callvirt

open Codicil Codicil.Types Codicil.Calls
open Codicil.Objects hiding Cited FindingId relationFindings
open Codicil.Prefixes (Prefixed constrainedAmended)

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## What is compared after `constrained.` -/

/-- `Compared nullable owner t u`: after `constrained.` with the type `t`, for a method that belongs to
`owner`, `u` stands in the place of the type of ptr (finding F-013). For a value type to which the method
itself belongs it is the boxed form of that type. Otherwise it is what `box` gives for `t`: the boxed form
of a value type or a generic parameter, boxed `T` for `Nullable<T>`, and a reference type itself. A type
that cannot be boxed stands as it is here, and the rule does not compare it. -/
inductive Compared (nullable : Ty → Option Ty) (owner : Option Ty) : Ty → Ty → Prop where
  | itself {t : Ty} : some t = owner → HasBoxedForm t → Compared nullable owner t (.boxed t)
  | boxes {t u : Ty} : (some t = owner → ¬ HasBoxedForm t) → Boxable t → BoxedForm nullable t u →
      Compared nullable owner t u
  | none {t : Ty} : ¬ Boxable t → Compared nullable owner t t

/-- The executable form of `Compared`. -/
def compared (nullable : Ty → Option Ty) (owner : Option Ty) (t : Ty) : Ty :=
  if decide (some t = owner) && hasBoxedForm t then .boxed t
  else if boxable t then boxedForm nullable t else t

theorem compared_iff (nullable : Ty → Option Ty) (owner : Option Ty) (t u : Ty) :
    Compared nullable owner t u ↔ u = compared nullable owner t := by
  constructor
  · intro h
    cases h with
    | itself a b => simp [compared, a.symm, (hasBoxedForm_iff _).1 b]
    | boxes a b c =>
      rw [boxedForm_iff] at c
      have b' := (boxable_iff _).1 b
      by_cases e : some t = owner
      · have n := a e
        rw [hasBoxedForm_iff] at n
        simp [compared, n, b', c]
      · simp [compared, e, b', c]
    | none a =>
      have n : hasBoxedForm t = false := by
        cases h : hasBoxedForm t with
        | false => rfl
        | true => exact absurd (.inl ((hasBoxedForm_iff t).2 h)) a
      rw [boxable_iff] at a
      simp [compared, n, a]
  · rintro rfl
    unfold compared
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact .itself h.1 ((hasBoxedForm_iff t).2 h.2)
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at h
      split
      · rename_i b
        exact .boxes (fun e k => h e ((hasBoxedForm_iff t).1 k)) ((boxable_iff t).2 b)
          ((boxedForm_iff nullable t _).2 rfl)
      · rename_i b
        exact .none fun k => b ((boxable_iff t).1 k)

/-- What it is compared with: the class that the method belongs to, a value type that can be boxed in its
boxed form; or the type of `this` that the signature gives, where that is explicit. -/
def comparedWith (m : Callee) : Option Ty :=
  match m.explicitThis with
  | some t => some t
  | none => m.owner.map fun o => if boxableValue o then .boxed o else o

/-! ## Clauses -/

inductive Clause where
  /-- A clause that `call` states too. -/
  | calls (c : Calls.Clause)
  | domain | boxed | takesThis | nonVirtual | constructors | subclass | notUninit | pointer | pointsTo
  deriving DecidableEq, Repr

/-- Why the conditions of `callvirt` hold of the prefixed instruction. -/
private def callvirtRulesApply : Place :=
  std .III [2, 1] "Verifiability, sentence 2 (\"In addition all the normal verification rules of the callvirt instruction apply after the ptr transformation as described above.\")"

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo Cited
  | .calls c => Calls.Clause.info c
  | .domain =>
    { kind := requires invalid
      text := "after constrained., thisType is a reference type, a value type or a generic parameter"
      sources :=
        [ .text (std .III [2, 1] "Description, the three cases of thisType")
        , .finding (.own .constrainedDomain)
        , .finding (.objects (.types .referenceTypes)) ] }
  | .boxed =>
    { kind := requires unverifiable
      text := "after constrained., thisType is not a typed reference, which is a value type with no \
        boxed form"
      sources :=
        [ .text (std .III [2, 1] "Verifiability, sentence 3 (\"This is equivalent to requiring that a boxed thisType must be a subclass of the class which method belongs to.\")")
        , .text (std .I [8, 2, 4] "the list of boxable types, item 1 (\"A value type (including instantiations of generic value types) excluding typed references\")")
        , .text (.augment "ByRefLike types in generics" "III.2.1" .III [2, 1])
        , .finding (.own .constrainedDomain)
        , .finding (.objects (.types .boxedForm)) ]
      leftOut := some "That thisType is byref-like and does not implement the method is a cause of an \
        exception when the program runs, and is not tested. By the augments document this \"can only \
        occur when method was defined on System.Object or is a Default Interface Method\"." }
  | .takesThis =>
    { kind := requires invalid
      text := "the method takes a this pointer"
      sources :=
        [ .text (std .III [4, 2] "Description, paragraph beginning \"The arguments are placed \
            on the stack\" (\"The this pointer (always required for callvirt) shall be pushed \
            first\")")
        , .text (std .III [4, 2] "Description, paragraph 1, sentence 3 (\"callvirt can be used to call both virtual and instance methods.\")")
        , .finding (.own .callvirtStatic) ] }
  | .nonVirtual =>
    { kind := allows
      text := "the method need not be virtual, and may belong to an interface"
      sources :=
        [ .text (std .III [4, 2] "Description, paragraph 1, sentence 3 (\"callvirt can be used to call both virtual and instance methods.\")")
        , .text (std .I [12, 4, 1, 2] "the item on callvirt (\"The callvirt instruction is used both for instance methods and methods on interfaces.\")")
        , .text (.augment "Default Interface Methods" "Proposed specification change" .III [4, 2])
        , .finding (.own .virtualAncestor)
        , .finding (.own .unboxedValueType) ] }
  | .constructors =>
    { kind := allows
      text := "a constructor is treated as any instance method"
      sources :=
        [ .text (std .III [4, 2] "the whole section, which says nothing of constructors")
        , .finding (.own .callvirtConstructor) ] }
  | .subclass =>
    { kind := requires unverifiable
      text := "after constrained., boxed thisType is verifier-assignable-to the class that the method \
        belongs to, or to the type of this where the signature gives one: a reference type is taken as \
        it is, Nullable<T> as boxed T unless the method belongs to it, and a class that is a value type \
        in its boxed form; a thisType with no boxed form that is no reference type is not compared"
      sources :=
        [ .text (std .III [2, 1] "Verifiability, sentence 3 (\"This is equivalent to requiring that a boxed thisType must be a subclass of the class which method belongs to.\")")
        , .text callvirtRulesApply
        , .text constrainedAmended
        , .text (std .III [2, 1] "Description, the three cases of thisType")
        , .text (std .III [1, 8, 1, 1] "the paragraph \"In the verification semantics\"")
        , .text (std .III [4, 1] "Verifiability, sentences 2-3")
        , .text (.augment "Default Interface Methods" "Proposed specification change" .III [2, 1])
        , .finding (.own .subclass)
        , .finding (.objects (.types .boxedForm))
        , .finding (.objects (.types .referenceTypes)) ]
        ++ targetFindings.map fun f => .finding (.objects f) }
  | .notUninit =>
    { kind := requires unverifiable
      text := "the this pointer is not an uninitialized this"
      sources := [ .text LoadsStores.uninitThis, .finding (.own .uninitThis) ]
      leftOut := some Numeric.marksLeftOut }
  | .pointer =>
    { kind := requires invalid
      text := "after constrained., ptr is a managed pointer, an ordinary or a controlled-mutability one"
      sources :=
        [ .text (std .III [2, 1] "Description, sentence 2 (\"The type of ptr must be a managed pointer (&) to thisType.\")")
        , .text constrainedAmended
        , .text (std .III [1, 8, 1, 2, 2] "paragraph 2, item 1")
        , .finding (.own .notAPointer) ] }
  | .pointsTo =>
    { kind := requires unverifiable
      text := "after constrained., the type that ptr points to has the verification type of thisType"
      sources :=
        [ .text (std .III [2, 1] "Verifiability, sentence 1 (\"The ptr argument will be a managed pointer (&) to thisType.\")")
        , .text (std .III [2, 1] "Description, sentence 2")
        , .text constrainedAmended
        , .text (std .I [8, 7, 2] "the definition of pointer-element-compatible-with")
        , .finding (.own .pointerTo) ]
        ++ pushedFindings.map fun f => .finding (.objects f) }

instance : Clauses Clause Cited where
  info := Clause.info
  all :=
    [ .domain, .boxed, .calls .tailRet, .calls .tailOutside, .calls .tailElse, .calls .delegates
    , .calls .method, .calls .global, .calls .accessible, .calls .address, .calls .byrefReturn
    , .calls .tailResult, .takesThis, .nonVirtual, .constructors, .subclass
    , .calls .stack, .calls .initialized, .calls .thisCorrect, .calls .thisVerifiable, .calls .correct
    , .calls .verifiable, .calls .tailStack, .calls .tailPointers, .notUninit, .pointer, .pointsTo
    , .calls .result ]

/-! ## The rule -/

def shape : Shape Clause :=
  .test .domain <|
  .test .boxed <|
  beforeShape .calls <|
  methodShape .calls <|
  .test .takesThis <|
  .note .nonVirtual <|
  .note .constructors <|
  .test .subclass <|
  stackShape .calls <|
  .test .notUninit <|
  .test .pointer <|
  .test .pointsTo <|
  .done (.calls .result)

/-- The decisions that the rule needs for the method found: those of the shared lines, and
verifier-assignable-to for what is compared after `constrained.`, if anything is. -/
structure Decided (p : Program) (rd : Reading) (nullable : Ty → Option Ty) (pre : Prefixed)
    (m : Callee) (returns : Ty) (stack : List Ty) where
  shared : Decisions p rd pre m returns stack
  subclass : ∀ (t : {t // t ∈ pre.thisType}) (u : {u // u ∈ comparedWith m}), boxable t.val = true →
    Decidable (VerifierIn p rd (compared nullable m.owner t.val) u.val)

/-- `p`: the program; `rd`: the reading of the shared definitions in force; `nullable`: `nullable t` is
`some a` where `t` is `System.Nullable<a>` (§I.8.2.4), which the program gives; `pre`: the record of the
prefixes; `callee`: the method that the token names; `c`: what the rule reads of the calling method;
`argumentIsUninitThis`, `thisIsUninitThis`: some argument, and the `this` pointer, is an uninitialized
`this`; `s`: the state before the instruction; `d`: the decisions the rule needs. -/
def rule {Tok : Type} (p : Program) (rd : Reading) (nullable : Ty → Option Ty) (pre : Prefixed)
    (callee : Option Callee) (c : Caller Tok) (argumentIsUninitThis thisIsUninitThis : Bool)
    (s : State Ty) (d : ∀ m : {m // m ∈ callee}, Decided p rd nullable pre m.val c.returns s.stack) :
    Rule Clause (Succ Ty) shape :=
  .test Clause.domain
    (∀ t ∈ pre.thisType, (reference t || valueType t || parameter t) = true) <|
  .test Clause.boxed (∀ t ∈ pre.thisType, valueType t = true → boxableValue t = true) <|
  beforeLines Clause.calls pre c <|
  methodLines Clause.calls p rd pre callee c.returns (fun m => (d m).shared.result) fun m =>
  letI : Decidable (∀ t ∈ pre.thisType, ∀ u ∈ comparedWith m.val, boxable t = true →
      VerifierIn p rd (compared nullable m.val.owner t) u) :=
    onFound pre.thisType fun t => onFound (comparedWith m.val) fun u =>
      letI := (d m).subclass t u
      inferInstance
  .test Clause.takesThis (m.val.takesThis = true) <|
  .note Clause.nonVirtual <|
  .note Clause.constructors <|
  .test Clause.subclass (∀ t ∈ pre.thisType, ∀ u ∈ comparedWith m.val, boxable t = true →
    VerifierIn p rd (compared nullable m.val.owner t) u) <|
  stackLines Clause.calls p rd pre m.val s.stack argumentIsUninitThis (d m).shared fun q =>
  .test Clause.notUninit (thisIsUninitThis = false) <|
  .test Clause.pointer
    (pre.constrained.isSome = true → ∀ a ∈ q.this, (points a).isSome = true) <|
  .test Clause.pointsTo (∀ t ∈ pre.thisType, ∀ v ∈ q.this.bind points,
    verificationIn rd v = verificationIn rd t) <|
  resultLine Clause.calls rd pre m.val s q

def family : Family Clause where
  name := "callvirt"
  forms := ["callvirt method", "constrained. thisType callvirt method"]
  parameters := "the method token, and the record of the prefixes on the instruction"
  describedIn := std .III [4, 2] "whole section"
  shape := shape
  authorship := .blind

/-! ## Checks on the form -/

theorem eachClauseOnce : family.eachClauseOnce = true := by decide
theorem noStrayClause : family.noStrayClause = true := by decide
theorem sourced : family.sourced = true := by decide
theorem wellKinded : shape.wellKinded = true := by decide
theorem findingsCited :
    family.findingsCited
      [ .own .argumentTypes, .own .badToken, .own .subclass, .own .unboxedValueType
      , .own .virtualAncestor, .own .byrefReturn, .own .pointerTo, .own .notAPointer
      , .own .thisSignature, .own .controlledThis, .own .byrefLike, .own .tailThis
      , .own .framePointers, .own .tailFault, .own .tailCrossReference, .own .tailFallsThrough
      , .own .voidResult, .own .uninitThis, .own .callvirtStatic, .own .callvirtConstructor
      , .own .constrainedDomain, .own .endInvoke, .own .genericConstraints, .own .access
      , .own .explicitThis, .own .globalMethod, .objects (.types .boxedForm)
      , .objects (.types .referenceTypes) ] = true := by decide

/-- No validity clause of this rule needs a verifiability clause. -/
theorem crossVerdict : shape.crossVerdict = [] := by decide

/-- What the definitions of this module rest on. -/
def callvirtStated : List (Stated Calls.FindingId) :=
  [ { declarations :=
        [ "Codicil.Callvirt.Compared", "Codicil.Callvirt.compared", "Codicil.Callvirt.compared_iff"
        , "Codicil.Callvirt.comparedWith" ]
      defines := "what is compared after constrained., and with what"
      cites :=
        [ std .III [2, 1] "Description, the three cases of thisType, and Verifiability, sentences 2-3"
        , constrainedAmended
        , std .III [1, 8, 1, 1] "the paragraph \"In the verification semantics\""
        , std .III [4, 1] "Verifiability, sentences 2-3" ]
      findings := [ .subclass, .constrainedDomain, .explicitThis ]
      elsewhere := [33] } ]

/-! ## Examples

They run the checker on the program `Siblings.program` of `Codicil/Types/Laws.lean`, in which two
classes, `left` and `right`, extend System.Object, here `root`, and `left` implements the interface
`shared`. Each decision of a relation is built from a proof: `pair` takes one from the procedures of
`Codicil/Types/Decide.lean`. Lean's kernel checks each example by evaluation. A passing example shows
only that the checker agrees with what its author expected. A stack is written top first. -/

namespace Examples

open Siblings Objects.Examples Call.Examples
open Codicil.Newobj.Examples (settledEach)
open Codicil.Numeric (int32 int64 nativeInt)
open Codicil.Numeric.Examples (ftn value)
open Codicil.LoadsStores.Examples (boxed_not_byref native_not_byref)

/-- Decisions for the method that is there. -/
def forCallee {p : Program} {rd : Reading} {nullable : Ty → Option Ty} {pre : Prefixed} {m : Callee}
    {returns : Ty} {stack : List Ty} (d : Decided p rd nullable pre m returns stack) :
    ∀ n : {n // n ∈ some m}, Decided p rd nullable pre n.val returns stack := by
  rintro ⟨n, hn⟩
  change some m = some n at hn
  cases Option.some.inj hn
  exact d

/-- The decision for the type that constrained. names and what it is compared with. -/
@[instance_reducible] def forTwo {p : Program} {rd : Reading} {nullable : Ty → Option Ty} {owner : Option Ty}
    {t o : Ty} (d : boxable t = true → Decidable (VerifierIn p rd (compared nullable owner t) o)) :
    ∀ (t' : {t' // t' ∈ some t}) (o' : {o' // o' ∈ some o}), boxable t'.val = true →
      Decidable (VerifierIn p rd (compared nullable owner t'.val) o'.val) := by
  rintro ⟨t', ht⟩ ⟨o', ho⟩
  change some t = some t' at ht
  change some o = some o' at ho
  cases Option.some.inj ht
  cases Option.some.inj ho
  exact d

/-- In `Siblings.program`, under the working choices, a managed pointer of either sort is related only
to managed pointers. -/
theorem from_pointer {f : Fact} (h : Holds program .working f) :
    let R := fun t => (∃ v, t = .byref v) ∨ ∃ v, t = .controlled v
    match f with
    | .sig x y | .method x y | .loc x y | .assign x y | .ver x y => R x → R y
    | _ => True := by
  dsimp only
  induction h with
  | same | identity | equal => exact id
  | through _ _ a b | chain _ _ a b => exact fun e => b (a e)
  | methods _ a | ordinary _ _ _ a | compatible _ a | assignment _ a => exact a
  | parent hr _ | implements hr _ => rintro (⟨x, rfl⟩ | ⟨x, rfl⟩) <;> cases hr
  | pointers => intro; exact .inl ⟨_, rfl⟩
  | controlled | restrict => intro; exact .inr ⟨_, rfl⟩
  | @representation t u e =>
    rintro (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · obtain ⟨y, h⟩ := LoadsStores.Examples.intermediate_byref (x := pointee .working x) e.symm
      exact .inl ⟨y, h⟩
    · exact .inr ⟨x, eq_of_intermediate_stuck (.inl ⟨x, rfl⟩) e.symm⟩
  | native32 e | toNative e => rintro (⟨x, rfl⟩ | ⟨x, rfl⟩) <;> cases e
  | @via t v u _ _ a b =>
    intro r
    have r : (∃ w, verificationIn .working t = .byref w) ∨
        ∃ w, verificationIn .working t = .controlled w := by
      rcases r with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact .inl ⟨_, rfl⟩
      · exact .inr ⟨_, rfl⟩
    rcases b (a r) with ⟨x, e⟩ | ⟨x, e⟩
    · exact .inl (LoadsStores.Examples.verification_byref e)
    · exact .inr ⟨x, eq_of_verification_controlled e⟩
  | vectors | arrays | list | variant | signature | boxParent | boxInterface | constraintType
  | nullRef => rintro (⟨x, h⟩ | ⟨x, h⟩) <;> cases h
  | _ => trivial

/-- A managed pointer is not related to System.Object. -/
theorem byref_not_root (v : Ty) : ¬ Verifier program (.byref v) root := fun h => by
  rcases from_pointer h (.inl ⟨_, rfl⟩) with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e

/-- In `Siblings.program`, under the working choices, nothing but itself is related to a boxed type. -/
theorem to_boxed {f : Fact} (h : Holds program .working f) :
    match f with
    | .sig x y | .method x y | .loc x y | .assign x y | .ver x y => ∀ v, y = .boxed v → x = y
    | _ => True := by
  induction h with
  | same | identity | equal => intro _ _; rfl
  | through _ _ a b | chain _ _ a b =>
    intro v e
    have h := b v e
    exact (a v (h.trans e)).trans h
  | methods _ a | ordinary _ _ _ a | compatible _ a | assignment _ a => exact a
  | @parent t u hr e =>
    rintro v rfl
    rcases directBase_named_or_declared hr e with h | ⟨n, a, h⟩
    · obtain ⟨_, _, _, h⟩ := h; cases h
    · simp only [program] at h
      split at h <;> cases h
  | @implements t u _ e =>
    rintro v rfl
    have h := mem_interfaces e
    simp only [program] at h
    split at h <;> simp [shared] at h
  | @representation t u e =>
    rintro v rfl
    cases t with
    | integer w _ => cases w <;> cases e
    | enumeration _ w _ => cases w <;> cases e
    | boxed => exact e
    | _ => cases e
  | native32 _ e | toNative _ e => rintro v rfl; cases e
  | @via t v u _ _ a b =>
    rintro w rfl
    have h := b w rfl
    have h := (a w h).trans h
    cases t with
    | integer w _ => cases w <;> cases h
    | boxed => exact h
    | _ => cases h
  | @boxParent v u e =>
    rintro w rfl
    cases v <;> simp [directBase] at e <;> (try (split at e <;> cases e))
  | @boxInterface v u _ e =>
    rintro w rfl
    have h := mem_interfaces e
    simp only [program] at h
    split at h <;> simp [shared] at h
  | constraintType e => rintro _ rfl; simp [program] at e
  | nullRef e => rintro _ rfl; cases e
  | vectors | arrays | list | variant | signature | pointers | controlled | restrict =>
    intro _ e; cases e
  | _ => trivial

/-- A boxed int32 is not related to a boxed value type that is declared. -/
theorem boxed_int32_not_boxed : ¬ Verifier program (.boxed int32) (.boxed value) := fun h => by
  cases to_boxed h _ rfl

/-- callvirt of `m`. The decisions are found by the procedures where they settle them. -/
def run (m : Callee) (stack : List Ty) (pre : Prefixed := {}) (c : Caller Nat := site)
    (argumentUninit thisUninit : Bool := false) (p : Program := program)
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
      exact settledEach _ _ (by decide))
    (b : ∀ (t : {t // t ∈ pre.thisType}) (u : {u // u ∈ comparedWith m}), boxable t.val = true →
        Decidable (VerifierIn p .working (compared nullable m.owner t.val) u.val) := by
      first
        | exact forTwo fun _ => settled (by decide)
        | exact forTwo fun h => absurd h (by decide)
        | exact fun t => nomatch t.property) :
    Result Clause (Succ Ty) :=
  (rule p .working nullable pre (some m) c argumentUninit thisUninit ⟨stack⟩
    (forCallee ⟨⟨r, t, a⟩, b⟩)).run

/-- An accepted call that leaves this stack. -/
def leaves (stack : List Ty) : Result Clause (Succ Ty) := .ok (.fallThrough ⟨stack⟩)

/-! ### Without a prefix -/

-- A virtual method, and one that is not (F-019), through the class, a derived class and null.
example : run virtual [left, .null] = leaves [.null] := by decide
example : run (onInstance left) [left, .null] = leaves [.null] := by decide
example : run (onInstance root [int32] .boolean) [int32, left, .null] = leaves [int32, .null] := by
  decide
example : run virtual [.null] = leaves [] := by decide

-- A method of an interface, abstract or not, and an abstract method of a class: accepted.
example : run { virtual with isAbstract := true } [left] = leaves [] := by decide
example : run { onInstance iface with isAbstract := true, isVirtual := true } [iface] = leaves [] := by
  decide
example : run (onInstance iface) [iface] = leaves [] := by decide
example : run { onInstance left with isBeginInvoke := true } [left] = leaves [] := by decide

-- A static method (F-280): invalid. A constructor (F-281): accepted.
example : (run (static []) []).failed = [.takesThis] := by decide
example : (run (static []) []).verdict? = some .invalid := by decide
example : (run (static []) []).restsOn shape = [.own .callvirtStatic] := by decide
example : run { onInstance left with isChainConstructor := true } [left] = leaves [] := by decide

-- A token that names nothing.
example : (rule (Tok := Nat) program .working nullable {} none site false false ⟨[]⟩
    (fun m => nomatch m.property)).run.failed = [.calls .method] := by decide
example : (rule (Tok := Nat) program .working nullable {} none site false false ⟨[]⟩
    (fun m => nomatch m.property)).run.verdict? = some .invalid := by decide

-- An instance method outside any type: invalid.
example : (run { onInstance left with owner := none } [left]).failed = [.calls .global] := by decide

-- Not accessible; returning a managed pointer: unverifiable.
example : (run { virtual with accessible := false } [left]).failed = [.calls .accessible] := by decide
example : (run (onInstance left [] (.byref int32)) [left]).failed = [.calls .byrefReturn] := by decide
example : (run address [int32, int32, .array (.general 1) left] { readonly := true }).failed
    = [.calls .byrefReturn] := by decide
example : (run virtual [left] { readonly := true }).failed = [.calls .address] := by decide

-- The depth of the stack: one item for each parameter, and one for this.
example : (run (onInstance left [int32]) [int32]).failed = [.calls .stack] := by decide
example : (run (onInstance left [int32]) [int32]).verdict? = some .invalid := by decide
example : run (onInstance left [int32]) [int32, left] = leaves [] := by decide

-- An argument of the wrong type (F-001): invalid; a native int for a managed pointer: unverifiable.
example : (run (onInstance left [right]) [left, left]).failed
    = [.calls .correct, .calls .verifiable] := by decide
example : (run (onInstance left [right]) [left, left]).verdict? = some .invalid := by decide
example : (run (onInstance left [.byref int32]) [nativeInt, left]
    (a := (isFalse (native_not_byref _), ()))).failed = [.calls .verifiable] := by decide

-- An obj of an unrelated class: invalid.
example : (run (onInstance right) [left]).failed = [.calls .thisCorrect, .calls .thisVerifiable] := by
  decide
example : (run (onInstance right) [left]).verdict? = some .invalid := by decide

-- An uninitialized this (F-279), as an argument and as obj, a constructor's included: unverifiable.
example : (run (onInstance left [left]) [left, left] (argumentUninit := true)).failed
    = [.calls .initialized] := by decide
example : (run (onInstance left) [left] (thisUninit := true)).failed = [.notUninit] := by decide
example : (run { onInstance left with isChainConstructor := true } [left] (thisUninit := true)).failed
    = [.notUninit] := by decide
example : (run (onInstance left) [left] (thisUninit := true)).verdict? = some .unverifiable := by
  decide

-- A method of a value type (F-018, F-268): obj is a managed pointer to it, virtual or not. The boxed
-- value is invalid. Author 2's reading has the two the other way round.
example : run toString [.byref int32] = leaves [left] := by decide
example : run (onInstance value) [.byref value] = leaves [] := by decide
example : run (onInstance value) [.controlled value] = leaves [] := by decide
example : (run toString [.boxed int32] (t := fun _ => thisApart (boxed_not_byref _ _))).verdict?
    = some .invalid := by decide
example : (run (onInstance value) [nativeInt]
    (t := fun _ => thisApart (native_not_byref _))).failed = [.calls .thisVerifiable] := by decide
-- The second part of the example of §II.13.3: System.Object::ToString on a boxed int32.
example : run { onInstance root [] left with isVirtual := true } [.boxed int32] = leaves [left] := by
  decide
-- An explicit this that is a managed pointer: accepted. Author 2's reading makes it invalid.
example : run { onInstance left with explicitThis := some (.byref left) } [.byref left] = leaves [] := by
  decide

/-! ### After constrained. -/

/-- The record of constrained. with the type. -/
def on (t : Ty) : Prefixed := { constrained := some (some t) }

/-- The record of constrained. with an operand that names no type. -/
def onNothing : Prefixed := { constrained := some none }

/-- A method of System.Object, virtual. -/
def ofObject : Callee := { onInstance root [int32] with isVirtual := true }

-- A method of System.Object on a value type, which does not override it: accepted. Without the prefix the
-- same stack is invalid.
example : run ofObject [int32, .byref value, .null] (on value) = leaves [.null] := by decide
example : (run ofObject [int32, .byref value, .null] (t := fun _ => thisApart (byref_not_root _))).failed
    = [.calls .thisCorrect, .calls .thisVerifiable] := by decide
example : (run ofObject [int32, .byref value, .null] (t := fun _ => thisApart (byref_not_root _))).verdict?
    = some .invalid := by decide

-- A method of the value type itself, virtual and not (F-013): accepted.
example : run toString [.byref int32] (on int32) = leaves [left] := by decide
example : run (onInstance value) [.byref value] (on value) = leaves [] := by decide
-- A method of another value type: unverifiable.
example : (run (onInstance value) [.byref int32] (on int32)
    (b := forTwo fun _ => isFalse boxed_int32_not_boxed)).failed = [.subclass] := by decide

-- A reference type, through a pointer to it: a method of its base class, of its own, and of the interface
-- that it implements.
example : run ofObject [int32, .byref left] (on left) = leaves [] := by decide
example : run virtual [.byref left] (on left) = leaves [] := by decide
example : run (onInstance shared) [.byref left] (on left) = leaves [] := by decide
-- A method of an unrelated class: unverifiable.
example : (run (onInstance right) [.byref left] (on left)).failed = [.subclass] := by decide
example : (run (onInstance right) [.byref left] (on left)).verdict? = some .unverifiable := by decide

-- A generic parameter constrained to a class: accepted for a method of the class.
example : run virtual [.byref (.param 2)] (on (.param 2)) (p := generic) = leaves [] := by decide

/-- `Nullable<int32>`. -/
def nullableInt : Ty := .named .value 8 (.cons int32 .nil)

-- Nullable<T> (F-013): boxed T is compared, and boxed Nullable<T> for its own methods.
example : compared nullable (some root) nullableInt = .boxed int32 := by decide
example : compared nullable (some nullableInt) nullableInt = .boxed nullableInt := by decide
-- A typed reference has no boxed form, and the function gives the type itself. The rule does not compare it.
example : compared nullable (some root) .typedref = .typedref := by decide
example : run ofObject [int32, .byref nullableInt] (on nullableInt) = leaves [] := by decide
example : run (onInstance nullableInt) [.byref nullableInt] (on nullableInt) = leaves [] := by decide

/-- The program in which int32 implements the interface `shared` too. -/
def implementing : Program :=
  { program with implementsAt := fun t => if t = int32 then [shared] else program.implementsAt t }

-- So a method of an interface that T implements is accepted on Nullable<T>. Author 1's draft makes it
-- unverifiable.
example : run (onInstance shared) [.byref nullableInt] (on nullableInt) (p := implementing)
    = leaves [] := by decide

-- An explicit this (F-288) is what thisType is compared with. One that is a managed pointer to the class
-- is not met by the object that ptr points to.
example : (run { onInstance left with explicitThis := some (.byref left) } [.byref left] (on left)
    (b := forTwo fun _ => isFalse left_not)).failed = [.subclass] := by decide
example : run { onInstance left with explicitThis := some root } [.byref left] (on left) = leaves [] := by
  decide

-- An unmanaged pointer type and a method pointer type (F-283): invalid.
example : (run ofObject [int32, .byref (.unmanaged int32)] (on (.unmanaged int32))).failed = [.domain] := by
  decide
example : (run ofObject [int32, .byref (.unmanaged int32)] (on (.unmanaged int32))).verdict?
    = some .invalid := by decide
example : (run ofObject [int32, .byref (.unmanaged int32)] (on (.unmanaged int32))).restsOn shape
    = [.own .constrainedDomain, .objects (.types .referenceTypes)] := by decide
example : (run ofObject [int32, .byref ftn] (on ftn)).failed = [.domain] := by decide
-- A typed reference (F-283), for its own method and for one of System.Object: unverifiable. It has no boxed
-- form to compare with the class of the method.
example : (run (onInstance .typedref) [.byref .typedref] (on .typedref)).failed = [.boxed] := by decide
example : (run (onInstance .typedref) [.byref .typedref] (on .typedref)).verdict? = some .unverifiable := by
  decide
example : (run (onInstance .typedref) [.byref .typedref] (on .typedref)).restsOn shape
    = [.own .constrainedDomain, .objects (.types .boxedForm)] := by decide
example : (run (onInstance .typedref) [.byref .typedref] (on .typedref)).basis shape = .workingChoice := by
  decide
example : (run ofObject [int32, .byref .typedref] (on .typedref)).failed = [.boxed] := by decide
example : (run (onInstance right) [.byref .typedref] (on .typedref)).failed = [.boxed] := by decide
example : (Findings.info (Cited.objects (.types .boxedForm))).basis = .ruling .text := by decide
example : ((run (onInstance right) [.byref left] (on left)).restsOn shape).contains
    (.objects (.types .boxedForm)) = true := by decide

-- An operand that names no type, which the rule on the list makes invalid: that ptr is a managed pointer is
-- still asked, and nothing that reads the type. Nor is what callvirt asks of obj without the prefix.
example : run ofObject [int32, .byref value] onNothing = leaves [] := by decide
example : (run virtual [left] onNothing).failed = [.pointer] := by decide
example : (run (onInstance right) [left] onNothing).failed = [.pointer] := by decide

-- ptr is no managed pointer (F-025): invalid. The value itself, an object, and a native int.
example : (run (onInstance value) [value] (on value)).failed = [.pointer] := by decide
example : (run (onInstance value) [value] (on value)).verdict? = some .invalid := by decide
example : (run virtual [left] (on left)).failed = [.pointer] := by decide
example : (run virtual [nativeInt] (on left)).failed = [.pointer] := by decide

-- A pointer to another type: unverifiable. To a type with the same verification type (F-024): accepted.
-- Through a controlled-mutability managed pointer: accepted.
example : (run virtual [.byref root] (on left)).failed = [.pointsTo] := by decide
example : (run virtual [.byref root] (on left)).verdict? = some .unverifiable := by decide
example : run (onInstance int32) [.byref uint32] (on int32) = leaves [] := by decide
example : run (onInstance value) [.controlled value] (on value) = leaves [] := by decide

-- Every condition that fails is reported, whatever ptr is.
example : (run (onInstance right [right]) [left, left] (on left)).failed
    = [.subclass, .calls .correct, .calls .verifiable, .pointer] := by decide
example : (run (onInstance right [right]) [] (on left)).failed = [.subclass, .calls .stack] := by decide

/-! ### After tail. -/

-- Accepted; and each of the five conditions, failing alone.
example : run (onInstance left [] left) [left] tail { beforeRet with returns := root } = leaves [left] := by
  decide
example : (run virtual [left] tail).failed = [.calls .tailRet] := by decide
example : (run virtual [left] tail { beforeRet with address := 5 }).failed = [.calls .tailOutside] := by
  decide
example : (run (onInstance left [] left) [left] tail { beforeRet with returns := right }).failed
    = [.calls .tailResult] := by decide
example : (run virtual [left, .null] tail beforeRet).failed = [.calls .tailStack] := by decide
example : (run (onInstance value) [.byref value] tail beforeRet).failed = [.calls .tailPointers] := by
  decide
example : (run (onInstance value) [.byref value] tail beforeRet).verdict? = some .unverifiable := by
  decide

/-! ### What an outcome rests on -/

example : ((run (onInstance right) [.byref left] (on left)).restsOn shape).take 1 = [.own .subclass] := by
  decide
-- An accepted call rests on the findings that have a reading that would reject it.
example : [Cited.own .virtualAncestor, .own .unboxedValueType, .own .pointerTo, .own .subclass].all
    ((run virtual [left]).restsOn shape).contains = true := by decide

end Examples

end Codicil.Callvirt
