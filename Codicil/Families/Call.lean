import Codicil.Family
import Codicil.State
import Codicil.Stack
import Codicil.Groups.Calls

/-!
# call — call a method (§III.3.19)

The "typical use" only: items (a) to (e) of the Verifiability paragraph.
Constructors, `tail.`, the restriction on calling a non-final virtual method,
and calls to virtual static methods, which the augments document adds, are not
written.

Written by one reader before the two authors' drafts, and not shown to them. It
is compared with their drafts as a third reading.
-/

namespace Codicil.Call

open Codicil Codicil.Calls

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## Findings -/

inductive FindingId where
  | badToken
  | abstractCall
  deriving DecidableEq, Repr

def FindingId.info : FindingId → Finding
  | .badToken =>
    { number := 9
      kind := .ambiguous
      about :=
        [ std .III [1, 8] "paragraph 5, sentence 1"
        , std .III [3, 19] "Verifiability, item (a)"
        , std .III [3, 19] "Description, paragraph 1"
        , std .III [4, 2] "Correctness, sentence 1" ]
      summary := "Under Verifiability, call lists \"method refers to a valid methodref, \
        methoddef, or methodspec token\" among the things verification checks. §III.1.8 says \
        that \"The verifiability section of each operation description specifies \
        requirements both for correct CIL generation and for verification\", and item (a) \
        does not say which of the two it is. The Description defines call only for a token \
        that names a method, so it gives no meaning to a call whose token names none. \
        For callvirt the standard differs. Its Correctness paragraph says that correct CIL \
        \"ensures that the destination method exists\", so for callvirt a bad token is plainly \
        invalid."
      workingChoice := "A token that does not refer to a method makes the call invalid."
      alternatives :=
        [ { reading := "Item (a) is a condition of verification, as its place in the list \
              says: a token that does not refer to a method makes the call unverifiable, and \
              not invalid."
            effect := .verdictOnly } ] }
  | .abstractCall =>
    { number := 17
      kind := .ambiguous
      about :=
        [ std .III [1, 8] "paragraph 5, sentence 1"
        , std .II [15, 2] "the sentence beginning \"Abstract virtual methods\""
        , std .II [3] "the sentence beginning \"Note that even if a program follows the \
            syntax\""
        , std .III [3, 19] "Verifiability, item (e)" ]
      summary := "Partition II says that \"Abstract virtual methods (which shall only be \
        defined in abstract classes or interfaces) shall be called only with a callvirt \
        instruction\", and that \"valid code shall adhere to restrictions presented in this \
        Partition and in Partition III\". Read together, the two say that a call \
        instruction whose method is abstract is not valid CIL. §III.3.19 lists \"the method \
        is not abstract\" among \
        the things verification checks. That does not settle the verdict by itself: §III.1.8 \
        says that \"The verifiability section of each operation description specifies \
        requirements both for correct CIL generation and for verification\", and item (e) \
        does not say which of the two it is. The augments document amends the first paragraph of §II.15.2 for \
        static methods of interfaces; the rule written so far covers no such method."
      workingChoice := "A call instruction whose method is abstract is invalid."
      alternatives :=
        [ { reading := "Item (e) is a condition of verification, as its place in the list \
              says: a call to an abstract method is unverifiable, and not invalid. \
              Against this reading, the two sentences of Partition II quoted above make such \
              a call invalid whichever list item (e) stands in."
            effect := .verdictOnly } ] }

instance : Findings FindingId where
  info := FindingId.info
  all := [.badToken, .abstractCall]

/-- The findings a clause of this family may cite: those of the clauses shared by the
rules for calls, and the family's own. -/
abbrev Cited := WithGroup Calls.FindingId FindingId

/-! ## Clauses -/

inductive Clause where
  /-- A clause shared with the other rules for calls. -/
  | calls (c : Calls.Clause)
  | token | accessible | notAbstract | stack | this | args | result
  deriving DecidableEq, Repr

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo Cited
  | .calls c => (Calls.Clause.info c).map WithGroup.group
  | .token =>
    { kind := requires invalid
      text := "method is a methodref, methoddef or methodspec token that refers to a method"
      sources :=
        [ .text (std .III [3, 19] "Description, paragraph 1")
        , .text (std .III [3, 19] "Verifiability, item (a)")
        , .finding (.own .badToken) ] }
  | .accessible =>
    { kind := requires unverifiable
      text := "the method is accessible from the call site"
      sources := [.text (std .III [3, 19] "Verifiability, item (d)")] }
  | .notAbstract =>
    { kind := requires invalid
      text := "the method is not abstract"
      sources :=
        [ .text (std .II [15, 2] "the sentence beginning \"Abstract virtual methods\"")
        , .text (std .II [3] "the sentence beginning \"Note that even if a program follows \
            the syntax\"")
        , .text (std .III [3, 19] "Verifiability, item (e)")
        , .finding (.own .abstractCall) ] }
  | .stack =>
    { kind := requires invalid
      text := "the stack holds the this pointer, if the method requires one, and one item \
               for each parameter"
      sources :=
        [ .text (std .III [3, 19] "Stack Transition")
        , .text (std .III [3, 19] "Correctness, sentence 1") ] }
  | .this =>
    { kind := requires unverifiable
      text := "the type of the this pointer on the stack is verifier-assignable-to the this \
               type of the method's signature"
      sources :=
        [ .text (std .III [3, 19] "Verifiability, item (b)")
        , .finding (.group .argumentTypes) ] }
  | .args =>
    { kind := requires unverifiable
      text := "the type of each argument on the stack is verifier-assignable-to the type of \
               the corresponding parameter"
      sources :=
        [ .text (std .III [3, 19] "Verifiability, item (c)")
        , .text (std .III [1, 6] "paragraph 2")
        , .finding (.group .argumentTypes) ]
      leftOut := some "The Correctness paragraph of §III.3.19 also asks for \"the correct \
        number and type of arguments\". The number is the clause on the stack. No clause \
        states what the correct type is as a condition of validity: finding F-001 says \
        why. The augments document says that implicit argument coercion as defined in \
        §III.1.6 does not match existing practice. It gives one example and no replacement \
        wording, so there is nothing to apply." }
  | .result =>
    { kind := defines
      text := "the this pointer and the arguments are popped; if the method returns a value, \
               the intermediate type of its return type is pushed"
      sources :=
        [ .text (std .III [3, 19] "Stack Transition")
        , .text (std .III [3, 19] "Description, last paragraph")
        , .text (std .III [3, 19] "Verifiability, paragraph after item (e)") ] }

instance : Clauses Clause Cited where
  info := Clause.info
  all :=
    [ .token, .accessible, .notAbstract, .calls .noByrefReturn, .stack, .this, .args, .result ]

/-! ## Predicates, each written twice -/

/-- The number of `this` pointers the method takes: one or none. -/
def thisCount {Ty : Type} (m : Callee Ty) : Nat := m.this.toList.length

/-- The number of items a call pops. -/
def arity {Ty : Type} (m : Callee Ty) : Nat := thisCount m + m.params.length

/-- If the method takes a `this` pointer, the first of the actual arguments is
verifier-assignable-to the method's `this` type. -/
def ThisAssignable {Ty : Type} (VA : Ty → Ty → Prop) (m : Callee Ty) (actuals : List Ty) : Prop :=
  ∀ tt a, m.this = some tt → actuals.head? = some a → VA a tt

def thisAssignable {Ty : Type} (VA : Ty → Ty → Prop) [DecidableRel VA] (m : Callee Ty)
    (actuals : List Ty) : Bool :=
  match m.this, actuals.head? with
  | some tt, some a => decide (VA a tt)
  | _, _ => true

theorem thisAssignable_iff {Ty : Type} (VA : Ty → Ty → Prop) [DecidableRel VA] (m : Callee Ty)
    (actuals : List Ty) : thisAssignable VA m actuals = true ↔ ThisAssignable VA m actuals := by
  unfold thisAssignable ThisAssignable
  cases hth : m.this <;> cases hh : actuals.head? <;> simp

instance {Ty : Type} (VA : Ty → Ty → Prop) [DecidableRel VA] (m : Callee Ty) (actuals : List Ty) :
    Decidable (ThisAssignable VA m actuals) :=
  decidable_of_iff _ (thisAssignable_iff VA m actuals)

/-! ## The rule

The rule takes what it reads of types: `pointee`, giving `T` for a managed
pointer type `T&`; the relation verifier-assignable-to; and the function giving
the intermediate type of a type. `callee` is what the method token refers to, if
it refers to a method. `actuals` are the popped items in the order they were
pushed: the `this` pointer first, if the method takes one. -/

def shape : Shape Clause :=
  .bind .token <|
  .test .accessible <|
  .test .notAbstract <|
  .test (.calls .noByrefReturn) <|
  .bind .stack <|
  .test .this <|
  .test .args <|
  .done .result

def rule {Ty : Type} (pointee : Ty → Option Ty) (VerifierAssignableTo : Ty → Ty → Prop)
    [DecidableRel VerifierAssignableTo] (intermediate : Ty → Ty) (callee : Option (Callee Ty))
    (s : State Ty) : Rule Clause (Succ Ty) shape :=
  .bind Clause.token callee fun m =>
  .test Clause.accessible (m.accessible = true) <|
  .test Clause.notAbstract (m.abstract = false) <|
  noByrefReturnLine Clause.calls pointee m <|
  .bind Clause.stack (popN (arity m) s.stack) fun (actuals, rest) =>
  .test Clause.this (ThisAssignable VerifierAssignableTo m actuals) <|
  .test Clause.args (Forall₂ VerifierAssignableTo (actuals.drop (thisCount m)) m.params) <|
  .done Clause.result (.fallThrough (s.withStack ((m.ret.map intermediate).toList ++ rest)))

def family : Family Clause where
  name := "call"
  forms := ["call method"]
  parameters := "the method token"
  describedIn := std .III [3, 19] "whole section"
  shape := shape
  authorship := .thirdDraft

/-! ## Checks on the form -/

theorem eachClauseOnce : family.eachClauseOnce = true := by decide
theorem noStrayClause : family.noStrayClause = true := by decide
theorem sourced : family.sourced = true := by decide
theorem wellKinded : shape.wellKinded = true := by decide
theorem findingsCited :
    family.findingsCited ((Findings.all (F := FindingId)).map WithGroup.own) = true := by
  decide
theorem findingsHaveReadings : Codicil.findingsHaveReadings Cited = true := by decide
theorem rulingsChooseAReading : Codicil.rulingsChooseAReading Cited = true := by decide

/-- No validity clause of this rule needs a verifiability clause. -/
theorem crossVerdict : shape.crossVerdict = [] := by decide

/-! ## Examples

These run the checker on a toy type system, and Lean's kernel checks each by
evaluation. A passing example shows only that the checker agrees with what its
author expected. -/

namespace Examples

inductive Toy where
  | int32 | float | object | string
  | byref (pointee : Toy)
  deriving DecidableEq, Repr

def toyPointee : Toy → Option Toy
  | .byref t => some t
  | _ => none

/-- A toy relation: a type to itself, and `string` to `object`. -/
def ToyAssignable (t u : Toy) : Prop := t = u ∨ (t = .string ∧ u = .object)

instance : DecidableRel ToyAssignable := fun t u => by unfold ToyAssignable; infer_instance

/-- A static method taking `(int32, object)` and returning `int32`. -/
def static : Callee Toy :=
  { owner := .object, this := none, params := [.int32, .object], ret := some .int32
    accessible := true, abstract := false }

/-- An instance method on `object` taking `(int32)` and returning nothing. -/
def instanceMethod : Callee Toy :=
  { owner := .object, this := some .object, params := [.int32], ret := none
    accessible := true, abstract := false }

/-- The stack is written top first. -/
def run (callee : Option (Callee Toy)) (stack : List Toy) : Result Clause (Succ Toy) :=
  (rule toyPointee ToyAssignable id callee ⟨stack⟩).run

example : run (some static) [.string, .int32, .float] = .ok (.fallThrough ⟨[.int32, .float]⟩) := by
  decide
example : run (some instanceMethod) [.int32, .string] = .ok (.fallThrough ⟨[]⟩) := by decide

-- An argument of the wrong type: unverifiable.
example : (run (some static) [.int32, .int32]).failed = [.args] := by decide
example : (run (some static) [.int32, .int32]).verdict? = some .unverifiable := by decide

-- A this pointer of the wrong type.
example : (run (some instanceMethod) [.int32, .float]).failed = [.this] := by decide

-- Stack depth, on both sides.
example : (run (some static) [.object]).failed = [.stack] := by decide
example : (run (some instanceMethod) [.int32]).failed = [.stack] := by decide

-- A token that refers to no method: invalid, by the working choice of a finding.
example : (run none []).failed = [.token] := by decide
example : (run none []).verdict? = some .invalid := by decide
example : (run none []).restsOn shape = [.own .badToken] := by decide

-- An argument of the wrong type rests on the finding about the types of arguments,
-- and so on a working choice.
example :
    (run (some static) [.int32, .int32]).restsOn shape = [.group .argumentTypes] := by decide
example : (run (some static) [.int32, .int32]).basis shape = .workingChoice := by decide

-- A call to an abstract method is invalid (finding F-017). A call to a method that
-- is only inaccessible is unverifiable.
example :
    (run (some { instanceMethod with abstract := true }) [.int32, .string]).failed
      = [.notAbstract] := by decide
example :
    (run (some { instanceMethod with abstract := true }) [.int32, .string]).verdict?
      = some .invalid := by decide
example :
    (run (some { instanceMethod with abstract := true }) [.int32, .string]).restsOn shape
      = [.own .abstractCall] := by decide
example :
    (run (some { instanceMethod with accessible := false }) [.int32, .string]).verdict?
      = some .unverifiable := by decide

-- An abstract method that is not accessible and returns a managed pointer.
example :
    (run (some { static with abstract := true, accessible := false, ret := some (.byref .int32) })
        [.object, .int32]).failed
      = [.accessible, .notAbstract, .calls .noByrefReturn] := by decide

-- An accepted call rests on the text alone.
example : (run (some static) [.string, .int32]).restsOn shape = [] := by decide

end Examples

end Codicil.Call
