import Codicil.Family
import Codicil.State

/-!
# Clauses shared by the rules for calls

Some conditions on a call are stated once in the standard and apply to more than
one instruction. They are written once here, each with its data and with the
line of a rule that states it, and the families that use them take them from
here. A family cannot restate one differently, because it does not restate it.

* `noByrefReturn` is shared by `call`, `callvirt` and `constrained. callvirt`.
* `method`, `hasThis`, `accessible` and `args` are the conditions of §III.4.2,
  shared by `callvirt` and `constrained. callvirt`.

Written by one reader before the two authors' drafts, and not shown to them.
-/

namespace Codicil.Calls

open Codicil

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-- The facts about a called method that the rules for calls read. All of it is
input, supplied as data. -/
structure Callee (Ty : Type) where
  /-- The type the method belongs to. -/
  owner : Ty
  /-- The type of the `this` parameter, if the method requires one. -/
  this : Option Ty
  /-- The parameter types, in order, not counting `this`. -/
  params : List Ty
  /-- The return type; `none` for `void`. -/
  ret : Option Ty
  /-- Is the method accessible from the calling method? -/
  accessible : Bool
  /-- Is the method abstract? -/
  abstract : Bool

/-! ## Predicates, each written twice -/

/-- `Forall₂ R as bs`: the two lists have the same length, and `R` holds of each
pair of corresponding items. -/
inductive Forall₂ {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Forall₂ R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → Forall₂ R as bs → Forall₂ R (a :: as) (b :: bs)

/-- Do two lists have the same length, with `p` true of each pair? -/
def all2 {α β : Type} (p : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => p a b && all2 p as bs
  | _, _ => false

theorem all2_iff {α β : Type} {p : α → β → Bool} {R : α → β → Prop}
    (h : ∀ a b, p a b = true ↔ R a b) :
    ∀ as bs, all2 p as bs = true ↔ Forall₂ R as bs
  | [], [] => by simp [all2, Forall₂.nil]
  | a :: as, b :: bs => by
    simp only [all2, Bool.and_eq_true, h, all2_iff h as bs]
    constructor
    · intro ⟨h1, h2⟩
      exact .cons h1 h2
    · intro h'
      cases h' with
      | cons h1 h2 => exact ⟨h1, h2⟩
  | [], _ :: _ => by
    simp only [all2]
    constructor
    · intro h'; cases h'
    · intro h'; cases h'
  | _ :: _, [] => by
    simp only [all2]
    constructor
    · intro h'; cases h'
    · intro h'; cases h'

instance {α β : Type} (R : α → β → Prop) [DecidableRel R] (as : List α) (bs : List β) :
    Decidable (Forall₂ R as bs) :=
  decidable_of_iff _ (all2_iff (p := fun a b => decide (R a b)) (by simp) as bs)

/-- The method does not return a managed pointer. `pointee` gives, for a managed
pointer type `T&`, `T`. -/
def NoByrefReturn {Ty : Type} (pointee : Ty → Option Ty) (m : Callee Ty) : Prop :=
  ∀ r, m.ret = some r → pointee r = none

def noByrefReturn {Ty : Type} (pointee : Ty → Option Ty) (m : Callee Ty) : Bool :=
  match m.ret with
  | none => true
  | some r => (pointee r).isNone

theorem noByrefReturn_iff {Ty : Type} (pointee : Ty → Option Ty) (m : Callee Ty) :
    noByrefReturn pointee m = true ↔ NoByrefReturn pointee m := by
  unfold noByrefReturn NoByrefReturn
  cases hr : m.ret <;> simp

instance {Ty : Type} (pointee : Ty → Option Ty) (m : Callee Ty) :
    Decidable (NoByrefReturn pointee m) :=
  decidable_of_iff _ (noByrefReturn_iff pointee m)

/-! ## Findings -/

inductive FindingId where
  | argumentTypes
  | byrefReturn
  | virtualAncestor
  deriving DecidableEq, Repr

def FindingId.info : FindingId → Finding
  | .argumentTypes =>
    { number := 1
      kind := .ambiguous
      about :=
        [ std .III [3, 19] "Correctness"
        , std .III [4, 2] "Correctness"
        , std .I [12, 4, 1, 4] "item 1"
        , std .I [12, 3, 2, 1] "the item beginning \"When a method is called\""
        , std .III [1, 6] "Table III.9 (informative)"
        , .augment "Implict argument coercion rules" "Implict argument coercion rules"
            .III [1, 6] ]
      summary := "The standard does not say when an argument of the wrong type makes a call \
        invalid and when it makes it only unverifiable. The Correctness paragraph of call \
        asks for \"the correct number and type of arguments\", and that of callvirt that \
        \"the values on the stack correspond to the types of the parameters of the method \
        being called\". Neither says at which level of type it is stated, or by what \
        relation. Both add that correct CIL \"also allows a native int to be passed as a \
        byref (&)\", which can be read as saying that correct CIL allows the argument types \
        that verified CIL allows and that one more. Two places in Partition I do name a kind \
        of type: §I.12.4.1.4 says that \"For methods on objects (including boxed value \
        types), the this pointer is of type O (object reference)\", and §I.12.3.2.1 says \
        that an unmanaged pointer may match a parameter that requires a managed pointer, and \
        that \"The reverse, however, is not permitted\". The rules written so far state \
        neither of these two requirements. Table III.9, in §III.1.6, would settle the \
        matter for call, but it is \
        informative. The augments document casts doubt on that section as a whole: \
        \"Implicit argument coercion as defined in section III.1.6 does not match with \
        existing practice in CLR runtimes.\" It then gives one example, introduced by \
        \"Notably\", and no replacement wording. So it gives nothing that can be applied, \
        and it does not make the table normative."
      workingChoice := "A this pointer or an argument that is not verifier-assignable-to what \
        the method's signature asks for makes the call unverifiable. The requirements on \
        type that the Correctness paragraphs state in general words have no clause of their \
        own, so such a call is reported as unverifiable even where the other reading of \
        those paragraphs would make it invalid."
      convention := some .C1
      alternatives :=
        [ { reading := "The Correctness paragraphs state a condition of validity: correct \
              CIL allows the argument types that verified CIL allows, and a native int \
              passed as a byref. Any other argument that is not verifier-assignable-to its \
              parameter makes the call invalid."
            effect := .verdictOnly } ] }
  | .byrefReturn =>
    { number := 23
      kind := .conflict
      about := [ std .III [1, 8, 1, 2, 1] "paragraph after the table, sentences 1 and 2" ]
      summary := "The standard says that \"A method can be defined as returning a managed \
        pointer, but calls upon such methods are not verifiable.\" The next sentence says \
        that \"When returning byrefs, verification is done at the return site, not at the \
        call site.\" If verification is done at the return site and not at the call site, it \
        is not clear what makes the call unverifiable."
      workingChoice := "The first sentence after the table in §III.1.8.1.2.1 governs: a \
        call to a method that returns a managed pointer is unverifiable."
      alternatives :=
        [ { reading := "The second sentence governs: nothing is checked at the call site, so \
              the call is not rejected on this ground, and the returned pointer is checked \
              where the called method returns it."
            effect := .acceptsMore } ] }
  | .virtualAncestor =>
    { number := 19
      kind := .conflict
      about :=
        [ std .I [12, 4, 1, 3] "paragraph 1, sentence 3"
        , std .III [4, 2] "Description, paragraph 1, sentence 3" ]
      summary := "The description of callvirt says that \"callvirt can be used to call both \
        virtual and instance methods\", and sends the reader to §I.12.4.1.3 for how the \
        method is found. That section says: \"The method token shall refer to a virtual \
        method on a class that is a direct ancestor of the class of the first argument.\" \
        Read alone, it forbids callvirt on a method that is not virtual, and on a method of \
        an interface, which is no ancestor of a class."
      workingChoice := "§III.4.2 is followed: the method need not be virtual. Whether the \
        method belongs to a type that the first argument's type derives from or implements \
        is left to the condition on the type of obj."
      alternatives :=
        [ { reading := "§I.12.4.1.3 governs: the method must be a virtual method of a class \
              that is a direct ancestor of the class of obj. A callvirt on a method that is not \
              virtual, or on a method of an interface, is then invalid."
            effect := .rejectsMore } ] }

instance : Findings FindingId where
  info := FindingId.info
  all := [.argumentTypes, .byrefReturn, .virtualAncestor]

/-! ## Clauses -/

inductive Clause where
  | method | hasThis | accessible | noByrefReturn | args
  deriving DecidableEq, Repr

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo FindingId
  | .method =>
    { kind := requires invalid
      text := "method is a methoddef, methodref or methodspec token that refers to a method"
      sources :=
        [ .text (std .III [4, 2] "Description, paragraph beginning \"method is a metadata \
            token\"")
        , .text (std .III [4, 2] "Correctness, sentence 1")
        , .finding .virtualAncestor ] }
  | .hasThis =>
    { kind := requires invalid
      text := "the method takes a this pointer"
      sources :=
        [ .text (std .III [4, 2] "Description, paragraph beginning \"The arguments are placed \
            on the stack\" (\"The this pointer (always required for callvirt) shall be pushed \
            first\")") ] }
  | .accessible =>
    { kind := requires unverifiable
      text := "the method is accessible from the call site"
      sources := [.text (std .III [4, 2] "Verifiability, item (d)")] }
  | .noByrefReturn =>
    { kind := requires unverifiable
      text := "the method does not return a managed pointer"
      sources :=
        [ .text (std .III [1, 8, 1, 2, 1] "paragraph after the table, sentence 1 (\"A method \
            can be defined as returning a managed pointer, but calls upon such methods are not \
            verifiable.\")")
        , .finding .byrefReturn ] }
  | .args =>
    { kind := requires unverifiable
      text := "the type of each argument on the stack is verifier-assignable-to the type of \
               the corresponding parameter"
      sources :=
        [ .text (std .III [4, 2] "Verifiability, item (c)")
        , .text (std .III [1, 6] "paragraph 2")
        , .finding .argumentTypes ]
      leftOut := some "The Correctness paragraph of §III.4.2 also asks that \"the values on \
        the stack correspond to the types of the parameters of the method being called\". \
        No clause states that as a condition of validity: finding F-001 says why. The \
        augments document says that implicit argument coercion as defined in §III.1.6 does \
        not match existing practice. It gives one example and no replacement wording, so \
        there is nothing to apply." }

instance : Clauses Clause FindingId where
  info := Clause.info
  all := [.method, .hasThis, .accessible, .noByrefReturn, .args]

/-! ## The lines that state these clauses

A family places these lines in its rule, naming each clause with its own name for
it through `emb`. -/

section
variable {D Ty σ : Type}

/-- The shape of `methodLines`. -/
def methodShape (emb : Clause → D) (rest : Shape D) : Shape D :=
  .bind (emb .method) <|
  .bind (emb .hasThis) <|
  .test (emb .accessible) <|
  .test (emb .noByrefReturn) <|
  rest

/-- The lines about the method called through `callvirt`: the token refers to a
method, the method takes a `this` pointer, it is accessible, and it does not
return a managed pointer. The lines below may use the method and its `this`
type. -/
def methodLines (emb : Clause → D) (pointee : Ty → Option Ty) (callee : Option (Callee Ty))
    {rest : Shape D} (next : Callee Ty → Ty → Rule D σ rest) :
    Rule D σ (methodShape emb rest) :=
  .bind (emb .method) callee fun m =>
  .bind (emb .hasThis) m.this fun thisType =>
  .test (emb .accessible) (m.accessible = true) <|
  .test (emb .noByrefReturn) (NoByrefReturn pointee m) <|
  next m thisType

/-- The line about the arguments: each is verifier-assignable-to the type of its
parameter. -/
def argsLine (emb : Clause → D) (VerifierAssignableTo : Ty → Ty → Prop)
    [DecidableRel VerifierAssignableTo] (args params : List Ty) {rest : Shape D}
    (next : Rule D σ rest) : Rule D σ (.test (emb .args) rest) :=
  .test (emb .args) (Forall₂ VerifierAssignableTo args params) next

/-- The line about the return type alone, for a rule that states the other
conditions itself. -/
def noByrefReturnLine (emb : Clause → D) (pointee : Ty → Option Ty) (m : Callee Ty)
    {rest : Shape D} (next : Rule D σ rest) : Rule D σ (.test (emb .noByrefReturn) rest) :=
  .test (emb .noByrefReturn) (NoByrefReturn pointee m) next

end

/-! ## Checks on the form -/

theorem findingsHaveReadings : Codicil.findingsHaveReadings FindingId = true := by decide

end Codicil.Calls
