import Codicil.Families.Objects

/-!
# newobj — create a new object (§III.4.21)

The rule asks that the token name an instance constructor of a type that is not abstract, and that
the stack hold an argument for each of its parameters. It pops the arguments and pushes the type
that declares the constructor.

**An object that is not a delegate.** Each argument is verifier-assignable-to its parameter, or is
a native int for a parameter of managed pointer type. The second is correct and unverifiable; any
other argument is invalid.

**A delegate.** A constructor is a delegate's if the type that declares it is a delegate type, which
the rule reads from the type (`delegateType`). It takes a target and a method pointer (§II.14.6).
Verification accepts it only at the end of one of two sequences, `dup; ldvirtftn; newobj` and
`ldftn; newobj`, and has a list of conditions for each. Outside them the instruction is correct and
unverifiable.

The instructions before `newobj` are not in the state, and what they are is input (`Sequence`), with
what the function token names (`Function`). So is the signature of the `Invoke` method of the
delegate type.

The mark for an uninitialized `this` is input too. It says something of an argument that the
instruction takes. So its test, `initialized`, stands below the lookup that finds the arguments,
though it reads only the mark: where the stack is too short there is no list of arguments that the
mark could be about.

**Delegate-assignable-to** (§II.14.6.1) is defined here, as printed (`DelegateAssignable`). Finding
F-052 of the shared definitions asks whether its directions are the ones that are meant.
-/

namespace Codicil.Newobj

open Codicil Codicil.Types Codicil.Objects

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## Lists of types, compared one by one -/

/-- The two lists have the same length, and `R` relates each item of the first to the item of the
second in the same place. -/
inductive Each (R : Ty → Ty → Prop) : List Ty → List Ty → Prop where
  | nil : Each R [] []
  | cons {x y : Ty} {xs ys : List Ty} : R x y → Each R xs ys → Each R (x :: xs) (y :: ys)

/-- A decision of `R` for each two items in the same place of two lists. -/
def EachDecision (R : Ty → Ty → Prop) : List Ty → List Ty → Type
  | x :: xs, y :: ys => Decidable (R x y) × EachDecision R xs ys
  | _, _ => Unit

/-- `Each` decided from a decision for each two items. -/
@[instance_reducible] def decideEach {R : Ty → Ty → Prop} :
    (xs ys : List Ty) → EachDecision R xs ys → Decidable (Each R xs ys)
  | [], [], _ => isTrue .nil
  | [], _ :: _, _ => isFalse nofun
  | _ :: _, [], _ => isFalse nofun
  | _ :: xs, _ :: ys, (d, ds) =>
    match d, decideEach xs ys ds with
    | isTrue h, isTrue hs => isTrue (.cons h hs)
    | isFalse h, _ => isFalse fun | .cons a _ => h a
    | _, isFalse h => isFalse fun | .cons _ a => h a

/-- The executable form of `Each`, for a test that computes `R`. -/
def each (test : Ty → Ty → Bool) : List Ty → List Ty → Bool
  | [], [] => true
  | x :: xs, y :: ys => test x y && each test xs ys
  | _, _ => false

theorem each_iff {R : Ty → Ty → Prop} {test : Ty → Ty → Bool}
    (ok : ∀ x y, R x y ↔ test x y = true) (xs ys : List Ty) :
    Each R xs ys ↔ each test xs ys = true := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨fun _ => rfl, fun _ => .nil⟩
    | cons => exact ⟨nofun, nofun⟩
  | cons x xs ih =>
    cases ys with
    | nil => exact ⟨nofun, nofun⟩
    | cons y ys =>
      simp only [each, Bool.and_eq_true, ← ok, ← ih]
      exact ⟨fun | .cons a b => ⟨a, b⟩, fun h => .cons h.1 h.2⟩

/-! ## Delegate-assignable-to (§II.14.6.1) -/

/-- A signature as delegate-assignable-to compares it: the calling convention, the types of the
parameters without `this`, and the return type. "The delegate-assignable-to relation is defined in
terms of the parameter types, ignoring the this parameter, if any, the return type and calling
convention." -/
structure Signature where
  convention : ConventionKey
  params : List Ty
  result : Ty
  deriving DecidableEq

/-- `DelegateAssignable p rd t d`: a target method of signature `t` is delegate-assignable-to a
delegate of signature `d`. "1. The calling conventions of T and D shall match exactly, ignoring the
distinction between static and instance methods"; "2. T and D have the same number of parameters";
"3. For each parameter type U of T, …, and corresponding type V of D, U is assignable-to (§I.8.7.3)
V."; "4. The return type U of T and return type V of D, V is assignable-to U." Rules 2 and 3 are
one condition here. The directions are those printed. -/
def DelegateAssignable (p : Program) (rd : Reading) (t d : Signature) : Prop :=
  t.convention = d.convention ∧
    Each (fun x y => Holds p rd (.assign x y)) t.params d.params ∧
    Holds p rd (.assign d.result t.result)

/-- The executable form of `DelegateAssignable`, for a test that computes assignable-to. -/
def delegateAssignable (test : Ty → Ty → Bool) (t d : Signature) : Bool :=
  t.convention == d.convention && each test t.params d.params && test d.result t.result

theorem delegateAssignable_iff {p : Program} {rd : Reading} {test : Ty → Ty → Bool}
    (ok : ∀ x y, Holds p rd (.assign x y) ↔ test x y = true) (t d : Signature) :
    DelegateAssignable p rd t d ↔ delegateAssignable test t d = true := by
  simp [DelegateAssignable, delegateAssignable, each_iff ok, ← ok, and_assoc]

/-- The decisions that `DelegateAssignable` needs: one of assignable-to for each two parameters, and
one for the return types. -/
abbrev SignatureDecision (p : Program) (rd : Reading) (t d : Signature) : Type :=
  EachDecision (fun x y => Holds p rd (.assign x y)) t.params d.params ×
    Decidable (Holds p rd (.assign d.result t.result))

/-- `DelegateAssignable` decided from them. -/
@[instance_reducible] def decideDelegateAssignable {p : Program} {rd : Reading} {t d : Signature}
    (h : SignatureDecision p rd t d) : Decidable (DelegateAssignable p rd t d) :=
  letI := decideEach _ _ h.1
  letI := h.2
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-! ## The method and the instructions before -/

/-- The type is a delegate type. -/
def DelegateType (t : Ty) : Prop := ∃ n a, t = .named .delegate n a

/-- The executable form of `DelegateType`. -/
def delegateType : Ty → Bool
  | .named .delegate _ _ => true
  | _ => false

theorem delegateType_iff (t : Ty) : DelegateType t ↔ delegateType t = true := by
  cases t with
  | named k n a => cases k <;> simp [DelegateType, delegateType]
  | _ => simp [DelegateType, delegateType]

/-- What a rule reads of the method that the token of `ldftn` or `ldvirtftn` names. All of it is
input. -/
structure Function where
  /-- The kind of the token. -/
  kind : TokenKind
  /-- The this signature, the type of argument 0; none for a static method. -/
  this : Option Ty
  isVirtual : Bool
  isFinal : Bool
  signature : Signature
  deriving DecidableEq

/-- The instructions before `newobj`. -/
inductive Sequence where
  /-- Neither of the two sequences. -/
  | other
  /-- `dup; ldvirtftn function; newobj`. `branchInside`: a branch instruction targets the
  `ldvirtftn` or the `newobj`. -/
  | dupLdvirtftn (function : Function) (branchInside : Bool)
  /-- `ldftn function; newobj`. `branchInside`: a branch instruction targets the `newobj`.
  `targetIsArgument0`: the target is the result of ldarg.s 0, ldarg 0 or ldarg.0, and the body of
  the method does not contain starg.s 0, starg 0, ldarga.s 0 or ldarga 0. -/
  | ldftn (function : Function) (branchInside targetIsArgument0 : Bool)

/-- The function of `dup; ldvirtftn; newobj`. -/
def Sequence.virtualFunction : Sequence → Option Function
  | .dupLdvirtftn f _ => some f
  | _ => none

/-- The function of `ldftn; newobj`. -/
def Sequence.directFunction : Sequence → Option Function
  | .ldftn f _ _ => some f
  | _ => none

/-- The function of either sequence. -/
def Sequence.function : Sequence → Option Function
  | .dupLdvirtftn f _ | .ldftn f _ _ => some f
  | .other => none

/-- A branch instruction targets an instruction of the sequence after its first. -/
def Sequence.branchInside : Sequence → Bool
  | .dupLdvirtftn _ b | .ldftn _ b _ => b
  | .other => false

/-- The target of `ldftn; newobj` is argument 0, which the method neither stores to nor takes the
address of. -/
def Sequence.targetIsArgument0 : Sequence → Bool
  | .ldftn _ _ a => a
  | _ => false

/-! ## The arguments -/

/-- An argument is correct for a parameter (finding F-164). -/
def ArgumentCorrect (p : Program) (rd : Reading) (a t : Ty) : Prop :=
  VerifierIn p rd a t ∨ (Numeric.kindOf a = some .nativeInt ∧ managed rd t = true)

/-- `t` is a method pointer. -/
def methodPointer : Ty → Bool
  | .method _ _ _ _ => true
  | _ => false

/-- "The instance constructor … shall take exactly two parameters, the first having type
System.Object, and the second having type System.IntPtr." (§II.14.6) -/
def delegateParams (p : Program) : List Ty := [.named .classType p.objectName .nil, Numeric.nativeInt]

/-- The parameters of the constructor. For a delegate they are fixed. -/
def parameters (p : Program) (c : Ctor) : List Ty :=
  if delegateType c.owner then delegateParams p else c.params

/-- The arguments are correct: for a delegate (`delegate`), the target for its parameter, and a
method pointer or a native int for the other (finding F-168); otherwise each for its parameter. -/
def ArgumentsCorrect (p : Program) (rd : Reading) (delegate : Bool) (args params : List Ty) :
    Prop :=
  match delegate, args with
  | true, [target, function] =>
    ArgumentCorrect p rd target (.named .classType p.objectName .nil) ∧
      (methodPointer function = true ∨ Numeric.kindOf function = some .nativeInt)
  | true, _ => False
  | false, _ => Each (ArgumentCorrect p rd) args params

/-- The parameters that an argument is compared with by verifier-assignable-to: for a delegate only
the first. -/
def compared (p : Program) (delegate : Bool) (params : List Ty) : List Ty :=
  if delegate then [.named .classType p.objectName .nil] else params

/-- `ArgumentCorrect` for each two items, decided from verifier-assignable-to. -/
def eachCorrect {p : Program} {rd : Reading} :
    (xs ys : List Ty) → EachDecision (VerifierIn p rd) xs ys →
      EachDecision (ArgumentCorrect p rd) xs ys
  | _ :: xs, _ :: ys, (d, ds) =>
    letI := d
    (inferInstanceAs (Decidable (_ ∨ _)), eachCorrect xs ys ds)
  | [], _, _ => ()
  | _ :: _, [], _ => ()

/-- `ArgumentsCorrect` decided from verifier-assignable-to. -/
@[instance_reducible] def decideArguments {p : Program} {rd : Reading} :
    (delegate : Bool) → (args params : List Ty) →
      EachDecision (VerifierIn p rd) args (compared p delegate params) →
      Decidable (ArgumentsCorrect p rd delegate args params)
  | true, [_, _], _, (d, _) =>
    letI := d
    inferInstanceAs (Decidable ((_ ∨ _) ∧ (_ ∨ _)))
  | true, [], _, _ => isFalse id
  | true, [_], _, _ => isFalse id
  | true, _ :: _ :: _ :: _, _, _ => isFalse id
  | false, args, params, d => decideEach args params (eachCorrect args params d)

/-- For an object that is not a delegate, each argument is verifier-assignable-to its parameter. -/
def ArgumentsVerifiable (p : Program) (rd : Reading) (delegate : Bool) (args params : List Ty) :
    Prop :=
  match delegate with
  | true => True
  | false => Each (VerifierIn p rd) args params

/-- `ArgumentsVerifiable` decided from verifier-assignable-to. -/
@[instance_reducible] def decideVerifiable {p : Program} {rd : Reading} :
    (delegate : Bool) → (args params : List Ty) →
      EachDecision (VerifierIn p rd) args (compared p delegate params) →
      Decidable (ArgumentsVerifiable p rd delegate args params)
  | true, _, _, _ => isTrue trivial
  | false, args, params, d => decideEach args params d

/-- The target suits the function: for an instance method it is verifier-assignable-to the this
signature, and for a static method it is of the null type. -/
def TargetSuits (p : Program) (rd : Reading) (this : Option Ty) (target : Ty) : Prop :=
  match this with
  | none => target = .null
  | some t => VerifierIn p rd target t

/-- `t` is a boxed value type. -/
def boxedValue : Ty → Bool
  | .boxed v => boxableValue v
  | _ => false

/-! ## Clauses -/

inductive Clause where
  | token | method | constructor | concrete | accessible | arrays | sequence | virtual | direct
  | signature | noBranch | stack | initialized | correct | verifiable | virtualTarget
  | directTarget | argument0 | result
  deriving DecidableEq, Repr

/-- The heading of the paragraph for `dup; ldvirtftn; newobj`. -/
private def virtualCase (item : String) : Place :=
  std .III [4, 21] ("Verifiability of virtual dispatch delegate creation, " ++ item)

/-- The heading of the paragraph for `ldftn; newobj`. -/
private def directCase (item : String) : Place :=
  std .III [4, 21]
    ("Verifiability of interface dispatch delegate creation for static and instance methods, " ++ item)

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo Cited
  | .token =>
    { kind := requires invalid
      text := "ctor is a methodref or methoddef token"
      sources :=
        [ .text (std .III [4, 21] "Correctness (\"Correct CIL ensures that ctor is a valid methodref or methoddef token\")")
        , .text (std .III [1, 9] "paragraph 1") ] }
  | .method =>
    { kind := requires invalid
      text := "ctor names a method"
      sources := [ .text (std .III [4, 21] "Correctness") ]
      leftOut := some (tokenLeftOut ++ " That the constructor of a delegate type has the two \
        parameters that §II.14.6 gives it is one of these conditions, and the rule takes them so.") }
  | .constructor =>
    { kind := requires invalid
      text := "the method is marked as an instance constructor"
      sources :=
        [ .text (std .III [4, 21] "Description, sentence 2 (\"that shall be marked as a constructor; see Partition II\")")
        , .text (std .II [10, 5, 1] "whole section") ] }
  | .concrete =>
    { kind := requires invalid
      text := "the type that declares it is not abstract"
      sources :=
        [ .text (std .II [10, 1, 4] "\"abstract specifies that this type shall not be instantiated.\"")
        , .text (std .II [11] "paragraph 1 (\"an abstract class (§II.10.1.4) shall not be instantiated\")")
        , .finding (.own .abstractClass) ] }
  | .accessible =>
    { kind := requires unverifiable
      text := "the constructor is accessible from the site of the instruction"
      sources :=
        [ .text (std .III [4, 21] "Verifiability of creation of non-delegate objects, item 2 (\"ctor is accessible from the newobj site\")")
        , .text (virtualCase "item 4")
        , .text (directCase "item 4")
        , .text (std .I [8, 5, 3] "whole section") ]
      leftOut := some "What makes a method accessible (§I.8.5.3) is input." }
  | .arrays =>
    { kind := allows
      text := "newobj may create a vector, as it may any other array"
      sources :=
        [ .text (.augment "Creating arrays using newobj" "Creating arrays using newobj" .III [4, 21])
        , .text (std .III [4, 21] "Description, paragraph 4, which the augments document replaces") ] }
  | .stack =>
    { kind := requires invalid
      text := "the stack holds an argument for each parameter: two for a delegate"
      sources :=
        [ .text (std .III [4, 21] "Stack Transition")
        , .text (std .II [14, 6] "the list of the delegate methods, item 1 (\"shall take exactly two parameters\")") ]
        ++ stackSources }
  | .initialized =>
    { kind := requires unverifiable
      text := "no argument is an uninitialized this"
      sources := initializedSources
      leftOut := some Numeric.marksLeftOut }
  | .correct =>
    { kind := requires invalid
      text := "each argument is verifier-assignable-to its parameter, or is a native int for a \
        parameter of managed pointer type; for a delegate the second argument is a method pointer or \
        a native int"
      sources :=
        [ .text (std .III [4, 21] "Correctness (\"and that the arguments on the stack are assignable-to (§I.8.7.3) the parameters of the constructor\")")
        , .text (std .III [1, 6] "paragraph 2 (\"Correct CIL also allows a native int to be passed as a byref (&)\")")
        , .text (std .III [1, 8, 1, 2, 3] "paragraph 2, rules 1-9 and the note after them")
        , .text (std .II [14, 6] "the list of the delegate methods, item 1 (\"the second argument shall be a method pointer to the method to be called\")")
        , .text LoadsStores.controlledUses
        , .finding (.own .constructorArguments)
        , .finding (.own .delegatePointer) ]
        ++ relationFindings.map .finding }
  | .verifiable =>
    { kind := requires unverifiable
      text := "for an object that is not a delegate, each argument is verifier-assignable-to its \
        parameter"
      sources :=
        [ .text (std .III [4, 21] "Verifiability of creation of non-delegate objects, item 3 (\"the types of the arguments; arg1, … argN; on the stack are verifier-assignable-to (§III.1.8.1.2.3) the parameter signatures of ctor’s signature.\")")
        , .text (std .III [1, 8, 1, 2, 3] "paragraph 2 and rules 1-9") ]
        ++ relationFindings.map .finding }
  | .sequence =>
    { kind := requires unverifiable
      text := "a delegate is made at the end of dup; ldvirtftn; newobj or of ldftn; newobj"
      sources :=
        [ .text (std .III [4, 21] "Verifiability, paragraph 1, its three cases, and the sentence after them (\"No other cases are verifiable.\")")
        , .text (std .III [1, 8, 1, 5] "paragraph 1") ] }
  | .virtual =>
    { kind := requires unverifiable
      text := "after dup; ldvirtftn, function is a methoddef, methodref or methodspec token for a \
        virtual instance method"
      sources :=
        [ .text (virtualCase "item 2 (\"function is a methoddef, methodref or methodspec metadata token for a virtual method on type T\")")
        , .finding (.own .virtualOnType) ] }
  | .virtualTarget =>
    { kind := requires unverifiable
      text := "after dup; ldvirtftn, the target is verifier-assignable-to the this signature of \
        function"
      sources :=
        [ .text (virtualCase "items 1 and 6 (\"the verification type of target is verifier-assignable-to (§III.1.8.1.2.3) the this signature of function\")")
        , .text (std .II [14, 6, 1] "the list of conditions for a binding, item 2")
        , .finding (.own .virtualOnType)
        , .finding (.own .nullTarget)
        , .finding (.own .valueTypeTarget) ]
        ++ targetFindings.map .finding
      leftOut := some "The target is the first argument: dup and ldvirtftn leave it beneath the \
        method pointer. That the pointer on top is the one that ldvirtftn or ldftn pushed follows \
        from the sequence, and is not tested. Nor is any further fact about the actual object." }
  | .direct =>
    { kind := requires unverifiable
      text := "after ldftn, function is a methoddef, methodref or methodspec token for a static or a \
        non-virtual instance method"
      sources :=
        [ .text (directCase "item 1 (\"function is a methoddef, methodref or methodspec metadata token for a static or non-virtual instance method\")")
        , .finding (.own .ldftnVirtual) ] }
  | .directTarget =>
    { kind := requires unverifiable
      text := "after ldftn, the target is verifier-assignable-to the this signature of function for \
        an instance method, and is of the null type for a static method"
      sources :=
        [ .text (directCase "item 2 (\"verifier-assignable-to (§III.1.8.1.2.3) the this signature of function, if function refers to an instance method\"; \"null (i.e. the result of ldnull), if function refers to a static method\")")
        , .text (std .II [14, 6, 1] "the list of conditions for a binding, item 2")
        , .finding (.own .nullTarget)
        , .finding (.own .valueTypeTarget) ]
        ++ targetFindings.map .finding }
  | .argument0 =>
    { kind := requires unverifiable
      text := "after ldftn of a virtual instance method that is not final, where the target is not a \
        boxed value type, the target is argument 0, which the method neither stores to nor takes \
        the address of"
      sources :=
        [ .text (directCase "item 6 (\"verification checks that target is the result of ldarg.s 0, ldarg 0 or ldarg.0 and the creator’s body does not contain starg.s 0, starg 0 or ldarga.s 0, ldarga 0.\"), and the note after it")
        , .text (std .III [3, 19] "Verifiability, the paragraph on a non-final virtual method (\"When using the call opcode to call a non-final virtual method on an instance other than a boxed value type\")")
        , .text (.augment "Static Interface Methods" "II.15.2 Static, Instance and Virtual Methods (page 177)" .II [15, 2])
        , .finding (.own .ldftnVirtual) ]
      leftOut := some "Where the target came from, and what the body of the method contains, are \
        input." }
  | .signature =>
    { kind := requires unverifiable
      text := "in either sequence, the signature of function is delegate-assignable-to that of the \
        Invoke method of the delegate type"
      sources :=
        [ .text (virtualCase "item 5")
        , .text (directCase "item 5 (\"the signature of function is delegate-assignable-to the signature of deltype (i.e. the signature of the Invoke method of deltype)\")")
        , .text (std .II [14, 6, 1] "the definition of delegate-assignable-to, rules 1-4")
        , .text (.augment "Function Pointer Type Identity" "I.8.7 Assignment compatibility" .I [8, 7])
        , .finding (.own .delegatePointer)
        , .finding (.types .delegateDirections) ]
        ++ assignFindings.map .finding }
  | .noBranch =>
    { kind := requires unverifiable
      text := "in either sequence, no branch instruction targets an instruction after the first"
      sources :=
        [ .text (virtualCase "item 7 (\"no branch instructions target the ldvirtftn or newobj instructions within the sequence\")")
        , .text (directCase "item 7 (\"no branch instructions target the newobj instruction within the sequence\")")
        , .text (std .III [1, 8, 1, 5] "paragraph 2")
        , .finding (.own .delegateBranch) ]
      leftOut := some "Where the branches of the method go is input." }
  | .result =>
    { kind := defines
      text := "the arguments are popped, the type that declares the constructor is pushed, and \
        control falls through"
      sources :=
        [ .text (std .III [4, 21] "Stack Transition")
        , .text (std .III [4, 21] "Verifiability of creation of non-delegate objects, last sentence (\"Verification tracks the type of obj as T.\")")
        , .text (virtualCase "last sentence (\"Verification tracks the type of obj as deltype.\")")
        , .text (directCase "last sentence")
        , .text LoadsStores.fallsThrough ]
      leftOut := some "The call of the constructor, for which the new object is argument 0, and its \
        exceptions. That the object is initialized afterwards is not in the state. For a built-in \
        value type the type pushed is the type itself and not its intermediate type (finding \
        F-171)." }

instance : Clauses Clause Cited where
  info := Clause.info
  all :=
    [ .token, .method, .constructor, .concrete, .accessible, .arrays, .sequence, .virtual
    , .direct, .signature, .noBranch, .stack, .initialized, .correct, .verifiable
    , .virtualTarget, .directTarget, .argument0, .result ]

/-! ## The rule -/

def shape : Shape Clause :=
  .test .token <|
  .bind .method <|
  .test .constructor <|
  .test .concrete <|
  .test .accessible <|
  .note .arrays <|
  .test .sequence <|
  .test .virtual <|
  .test .direct <|
  .test .signature <|
  .test .noBranch <|
  .bind .stack <|
  .test .initialized <|
  .test .correct <|
  .test .verifiable <|
  .test .virtualTarget <|
  .test .directTarget <|
  .test .argument0 <|
  .done .result

/-- The arguments that `newobj` takes from a stack, in the order they were pushed. -/
def taken (p : Program) (c : Ctor) (stack : List Ty) : List Ty :=
  (stack.take (parameters p c).length).reverse

theorem popN_taken {n : Nat} {stack items rest : List Ty} (h : (items, rest) ∈ popN n stack) :
    (stack.take n).reverse = items := by
  unfold popN at h
  split at h
  · cases h; rfl
  · cases h

/-- The decisions the rule needs, for a constructor, the instructions before it, the signature of
`Invoke` and a stack: verifier-assignable-to for each argument, and for the target and the this
signature of the function; and what delegate-assignable-to needs. -/
structure Decisions (p : Program) (rd : Reading) (c : Ctor) (seq : Sequence) (invoke : Signature)
    (stack : List Ty) where
  arguments : EachDecision (VerifierIn p rd) (taken p c stack)
    (compared p (delegateType c.owner) c.params)
  target : Decides p rd (verifies rd) (taken p c stack).head? (seq.function.bind Function.this)
  signature : ∀ f : {f // f ∈ seq.function}, SignatureDecision p rd f.val.signature invoke

/-- `TargetSuits` for the function and the target that two lookups find, decided. -/
@[instance_reducible] def decideTarget {p : Program} {rd : Reading} {o : Option Function}
    {args : List Ty} {q : Option Function} (sub : ∀ f ∈ q, f ∈ o)
    (d : Decides p rd (verifies rd) args.head? (o.bind Function.this)) :
    Decidable (∀ f ∈ q, ∀ t ∈ args.head?, TargetSuits p rd f.this t) :=
  onFound q fun ⟨f, hf⟩ => onFound args.head? fun ⟨t, ht⟩ =>
    match h : f.this with
    | none => inferInstanceAs (Decidable (t = .null))
    | some r => d ⟨t, ht⟩ ⟨r, found (sub f hf) h⟩

theorem virtual_function (seq : Sequence) : ∀ f ∈ seq.virtualFunction, f ∈ seq.function := by
  cases seq <;> intro f h <;> first | exact h | cases h

theorem direct_function (seq : Sequence) : ∀ f ∈ seq.directFunction, f ∈ seq.function := by
  cases seq <;> intro f h <;> first | exact h | cases h

/-- `p`: the program; `rd`: the reading of the shared definitions in force; `kind`: the kind of the
token; `ctor`: the method it names; `argumentIsUninitThis`: some argument is an uninitialized `this`;
`seq`: the instructions before; `invoke`: the signature of the `Invoke` method of the delegate type,
which is read for a delegate only; `s`: the state before the instruction; `d`: the decisions it
needs. -/
def rule (p : Program) (rd : Reading) (kind : TokenKind) (ctor : Option Ctor)
    (argumentIsUninitThis : Bool) (seq : Sequence) (invoke : Signature) (s : State Ty)
    (d : ∀ c : {c // c ∈ ctor}, Decisions p rd c.val seq invoke s.stack) :
    Rule Clause (Succ Ty) shape :=
  .test Clause.token (kind = .methodRef ∨ kind = .methodDef) <|
  .bind Clause.method ctor.attach fun ⟨c, hc⟩ =>
  .test Clause.constructor (c.isCtor = true) <|
  .test Clause.concrete (c.isAbstract = false) <|
  .test Clause.accessible (c.accessible = true) <|
  .note Clause.arrays <|
  let del := delegateType c.owner
  letI : Decidable (∀ f ∈ seq.function, DelegateAssignable p rd f.signature invoke) :=
    onFound seq.function fun f => decideDelegateAssignable ((d ⟨c, hc⟩).signature f)
  .test Clause.sequence (del = true → seq.function.isSome = true) <|
  .test Clause.virtual (del = true → ∀ f ∈ seq.virtualFunction,
    f.kind.isMethod = true ∧ f.isVirtual = true ∧ f.this.isSome = true) <|
  .test Clause.direct (del = true → ∀ f ∈ seq.directFunction,
    f.kind.isMethod = true ∧ (f.this = none ∨ f.isVirtual = false)) <|
  .test Clause.signature
    (del = true → ∀ f ∈ seq.function, DelegateAssignable p rd f.signature invoke) <|
  .test Clause.noBranch (del = true → seq.branchInside = false) <|
  .bind Clause.stack (popN (parameters p c).length s.stack).attach fun ⟨(args, rest), hs⟩ =>
  letI : Decidable (ArgumentsCorrect p rd del args c.params) :=
    decideArguments del args c.params (popN_taken hs ▸ (d ⟨c, hc⟩).arguments)
  letI : Decidable (ArgumentsVerifiable p rd del args c.params) :=
    decideVerifiable del args c.params (popN_taken hs ▸ (d ⟨c, hc⟩).arguments)
  letI : Decidable (∀ f ∈ seq.virtualFunction, ∀ t ∈ args.head?, TargetSuits p rd f.this t) :=
    decideTarget (virtual_function seq) (popN_taken hs ▸ (d ⟨c, hc⟩).target)
  letI : Decidable (∀ f ∈ seq.directFunction, ∀ t ∈ args.head?, TargetSuits p rd f.this t) :=
    decideTarget (direct_function seq) (popN_taken hs ▸ (d ⟨c, hc⟩).target)
  .test Clause.initialized (argumentIsUninitThis = false) <|
  .test Clause.correct (ArgumentsCorrect p rd del args c.params) <|
  .test Clause.verifiable (ArgumentsVerifiable p rd del args c.params) <|
  .test Clause.virtualTarget
    (del = true → ∀ f ∈ seq.virtualFunction, ∀ t ∈ args.head?, TargetSuits p rd f.this t) <|
  .test Clause.directTarget
    (del = true → ∀ f ∈ seq.directFunction, ∀ t ∈ args.head?, TargetSuits p rd f.this t) <|
  .test Clause.argument0 (del = true → ∀ f ∈ seq.directFunction, ∀ t ∈ args.head?,
    f.this = none ∨ f.isVirtual = false ∨ f.isFinal = true ∨ boxedValue t = true ∨
      seq.targetIsArgument0 = true) <|
  .done Clause.result (.fallThrough (s.withStack (c.owner :: rest)))

def family : Family Clause where
  name := "newobj"
  forms := ["newobj ctor"]
  parameters := "the method token ctor"
  describedIn := std .III [4, 21] "whole section"
  shape := shape
  authorship := .blind

/-! ## Checks on the form -/

theorem eachClauseOnce : family.eachClauseOnce = true := by decide
theorem noStrayClause : family.noStrayClause = true := by decide
theorem sourced : family.sourced = true := by decide
theorem wellKinded : shape.wellKinded = true := by decide
theorem findingsCited :
    family.findingsCited
      ([ .own .abstractClass, .own .uninitThis, .own .constructorArguments, .own .delegatePointer
       , .own .virtualOnType, .own .nullTarget, .own .valueTypeTarget, .own .ldftnVirtual
       , .own .delegateBranch
       , .types .delegateDirections ]
        ++ relationFindings ++ targetFindings ++ assignFindings) = true := by decide

/-- No validity clause of this rule needs a verifiability clause. -/
theorem crossVerdict : shape.crossVerdict = [] := by decide

/-- What the definitions of this module rest on. -/
def newobjStated : List (Stated Objects.FindingId) :=
  [ { declarations :=
        [ "Codicil.Newobj.Each", "Codicil.Newobj.each", "Codicil.Newobj.each_iff"
        , "Codicil.Newobj.Signature", "Codicil.Newobj.DelegateAssignable"
        , "Codicil.Newobj.delegateAssignable", "Codicil.Newobj.delegateAssignable_iff" ]
      defines := "delegate-assignable-to"
      cites :=
        [ std .II [14, 6, 1] "paragraphs 3 and 5, and the definition of delegate-assignable-to, rules 1-4"
        , .augment "Function Pointer Type Identity" "I.8.7 Assignment compatibility" .I [8, 7] ]
      elsewhere := [43, 44, 52] }
  , { declarations :=
        [ "Codicil.Newobj.DelegateType", "Codicil.Newobj.delegateType"
        , "Codicil.Newobj.delegateType_iff", "Codicil.Newobj.delegateParams"
        , "Codicil.Newobj.parameters", "Codicil.Newobj.ArgumentCorrect"
        , "Codicil.Newobj.ArgumentsCorrect", "Codicil.Newobj.ArgumentsVerifiable"
        , "Codicil.Newobj.TargetSuits", "Codicil.Newobj.methodPointer"
        , "Codicil.Newobj.boxedValue" ]
      defines := "which arguments of a constructor are correct and which verifiable, and which target \
        suits a method"
      cites :=
        [ std .III [4, 21] "Correctness and Verifiability"
        , std .III [1, 6] "paragraph 2"
        , std .II [14, 6] "paragraph 1, and the list of the delegate methods, item 1"
        , std .II [14, 6, 1] "the list of conditions for a binding, item 2" ]
      findings := [ .constructorArguments, .delegatePointer, .nullTarget, .valueTypeTarget ] } ]

/-! ## Examples

They run the checker on the program `Siblings.program` of `Codicil/Types/Laws.lean`, in which two
classes, `left` and `right`, extend System.Object, here `root`. Each decision of a relation is
built from a proof: `pair` takes one from the procedures of `Codicil/Types/Decide.lean`. Lean's
kernel checks each example by evaluation. A passing example shows only that the checker agrees
with what its author expected. A stack is written top first. -/

namespace Examples

open Siblings Objects.Examples
open Codicil.Numeric (int32 int64 nativeInt)
open Codicil.Numeric.Examples (ftn value)

/-! ### The decisions -/

/-- The procedures of `Codicil/Types/Decide.lean` settle the judgment for each two items. -/
def allSettled (p : Program) (rd : Reading) (judge : Ty → Ty → Fact) : List Ty → List Ty → Bool
  | x :: xs, y :: ys =>
    decide (Decide.decide p rd 40 (judge x y) ≠ .undecided) && allSettled p rd judge xs ys
  | _, _ => true

/-- The decisions for each two items, where the procedures settle them. -/
def settledEach {p : Program} {rd : Reading} {judge : Ty → Ty → Fact} :
    (xs ys : List Ty) → allSettled p rd judge xs ys = true →
      EachDecision (fun x y => Holds p rd (judge x y)) xs ys
  | _ :: xs, _ :: ys, h =>
    have h := Bool.and_eq_true_iff.1 h
    (settled (of_decide_eq_true h.1), settledEach xs ys h.2)
  | [], _, _ => ()
  | _ :: _, [], _ => ()

/-- Nothing to decide: no function comes before. -/
def noFunction {p : Program} {rd : Reading} {invoke : Signature} :
    ∀ f : {f // f ∈ (none : Option Function)}, SignatureDecision p rd f.val.signature invoke :=
  fun f => nomatch f.property

/-- The decision on signatures for a function that is there. -/
def forFunction {p : Program} {rd : Reading} {f : Function} {invoke : Signature}
    (d : SignatureDecision p rd f.signature invoke) :
    ∀ g : {g // g ∈ some f}, SignatureDecision p rd g.val.signature invoke := by
  rintro ⟨g, hg⟩
  change some f = some g at hg
  cases Option.some.inj hg
  exact d

/-- The decisions for a constructor that is there. -/
def forCtor {p : Program} {rd : Reading} {c : Ctor} {seq : Sequence} {invoke : Signature}
    {stack : List Ty} (d : Decisions p rd c seq invoke stack) :
    ∀ c' : {c' // c' ∈ some c}, Decisions p rd c'.val seq invoke stack := by
  rintro ⟨c', hc⟩
  change some c = some c' at hc
  cases Option.some.inj hc
  exact d

/-- An int32 is not related to the class `left`. -/
theorem int32_not_left : ¬ Verifier program int32 left := fun h => by
  rcases LoadsStores.Examples.numeric_closed h (.inr rfl) with e | e <;> cases e

/-- A native int is not related to System.Object. -/
theorem native_not_root : ¬ Verifier program nativeInt root := fun h => by
  rcases LoadsStores.Examples.numeric_closed h (.inl rfl) with e | e <;> cases e

/-! ### The constructors and the functions -/

/-- A constructor of `right` that takes the parameters given, with nothing against it. -/
def ctor (params : List Ty) : Ctor :=
  { owner := right, params := params, isCtor := true, isAbstract := false, accessible := true }

/-- A delegate type. -/
def del : Ty := .named .delegate 9 .nil

/-- The constructor of the delegate type. -/
def ctorDel : Ctor :=
  { owner := del, params := delegateParams program, isCtor := true, isAbstract := false
    accessible := true }

/-- The signature of a managed method that takes nothing and returns nothing. -/
def plain : Signature := { convention := ⟨true, 0, none⟩, params := [], result := .void }

/-- A static method. -/
def static : Function :=
  { kind := .methodDef, this := none, isVirtual := false, isFinal := false, signature := plain }

/-- An instance method of `left`, not virtual. -/
def instance' : Function := { static with this := some left }

/-- A virtual method of `left`, not final. -/
def virtual : Function := { static with this := some left, isVirtual := true }

/-- newobj of `c` after `seq`, for a delegate whose `Invoke` method has the signature `invoke`. The
decisions are found by the procedures where they settle them. -/
def runWith (invoke : Signature) (c : Ctor) (seq : Sequence) (stack : List Ty)
    (a : EachDecision (VerifierIn program .working) (taken program c stack)
      (compared program (delegateType c.owner) c.params) := by exact settledEach _ _ (by decide))
    (t : Decides program .working (verifies .working) (taken program c stack).head?
      (seq.function.bind Function.this) := by
        first | exact noSecond | exact noFirst | exact pair)
    (g : ∀ f : {f // f ∈ seq.function}, SignatureDecision program .working f.val.signature invoke := by
      first
        | exact noFunction
        | exact forFunction (settledEach _ _ (by decide), settled (by decide)))
    (uninit : Bool := false) : Result Clause (Succ Ty) :=
  (rule program .working .methodDef (some c) uninit seq invoke ⟨stack⟩ (forCtor ⟨a, t, g⟩)).run

/-- The same, for a delegate that takes nothing and returns nothing. -/
def run (c : Ctor) (seq : Sequence) (stack : List Ty)
    (a : EachDecision (VerifierIn program .working) (taken program c stack)
      (compared program (delegateType c.owner) c.params) := by exact settledEach _ _ (by decide))
    (t : Decides program .working (verifies .working) (taken program c stack).head?
      (seq.function.bind Function.this) := by
        first | exact noSecond | exact noFirst | exact pair)
    (g : ∀ f : {f // f ∈ seq.function}, SignatureDecision program .working f.val.signature plain := by
      first
        | exact noFunction
        | exact forFunction (settledEach _ _ (by decide), settled (by decide)))
    (uninit : Bool := false) : Result Clause (Succ Ty) :=
  runWith plain c seq stack a t g uninit

/-- An accepted newobj of a constructor of `right`, over a null. -/
def made : Result Clause (Succ Ty) := .ok (.fallThrough ⟨[right, .null]⟩)
/-- An accepted newobj of the delegate, over a null. -/
def madeDel : Result Clause (Succ Ty) := .ok (.fallThrough ⟨[del, .null]⟩)

/-! ### An object that is not a delegate -/

-- No argument; a class, its derived class and null for a class; two arguments, in the order they
-- were pushed.
example : run (ctor []) .other [.null] = made := by decide
example : run (ctor [left]) .other [left, .null] = made := by decide
example : run (ctor [root]) .other [left, .null] = made := by decide
example : run (ctor [left]) .other [.null, .null] = made := by decide
example : run (ctor [left, int32]) .other [int32, left, .null] = made := by decide
example : (run (ctor [left, int32]) .other [left, int32, .null] 
    (a := (isFalse int32_not_left, isFalse left_not, ()))).failed
    = [.correct, .verifiable] := by decide

-- A boxed int32 for a parameter of type object (F-164): accepted.
example : run (ctor [root]) .other [.boxed int32, .null] = made := by decide

-- A vector, by its own constructor.
example : run { ctor [int32] with owner := .array .vector left } .other [int32, .null]
    = .ok (.fallThrough ⟨[.array .vector left, .null]⟩) := by decide

-- A built-in value type is pushed as it is (F-171).
example : run { ctor [int32] with owner := uint32 } .other [int32, .null]
    = .ok (.fallThrough ⟨[uint32, .null]⟩) := by decide

-- A token of another kind, and one that names nothing.
example : (rule program .working .methodRef (some (ctor [])) false .other plain ⟨[]⟩
    (forCtor ⟨(), noFirst, noFunction⟩)).run = .ok (.fallThrough ⟨[right]⟩) := by
  decide
example : (rule program .working .methodSpec (some (ctor [])) false .other plain ⟨[]⟩
    (forCtor ⟨(), noFirst, noFunction⟩)).run.failed = [.token] := by decide
example : (rule program .working .methodDef none false .other plain ⟨[]⟩
    (fun c => nomatch c.property)).run.failed = [.method] := by decide

-- A method that is no constructor, and a constructor of an abstract class (F-165): invalid.
example : (run { ctor [] with isCtor := false } .other [.null]).failed = [.constructor] := by decide
example : (run { ctor [] with isCtor := false } .other [.null]).verdict? = some .invalid := by decide
example : (run { ctor [] with isAbstract := true } .other [.null]).failed = [.concrete] := by decide
example : (run { ctor [] with isAbstract := true } .other [.null]).verdict? = some .invalid := by
  decide
example : (run { ctor [] with isAbstract := true } .other [.null]).restsOn shape
    = [.own .abstractClass] := by decide

-- A constructor that is not accessible: unverifiable.
example : (run { ctor [] with accessible := false } .other [.null]).failed = [.accessible] := by
  decide
example : (run { ctor [] with accessible := false } .other [.null]).verdict?
    = some .unverifiable := by decide

-- The depth of the stack: one item is too few for two parameters, two are enough.
example : (run (ctor [left, int32]) .other [left] (a := (settled (by decide), ()))
    (uninit := true)).failed = [.stack] := by decide
example : (run (ctor [left]) .other []).failed = [.stack] := by decide
example : (run (ctor [left]) .other []).verdict? = some .invalid := by decide
example : run (ctor [left, int32]) .other [int32, left] = .ok (.fallThrough ⟨[right]⟩) := by decide

-- An uninitialized this as an argument (F-140).
example : (run (ctor [left]) .other [left, .null] (uninit := true)).failed = [.initialized] := by
  decide
example : (run (ctor [left]) .other [left, .null] (uninit := true)).verdict?
    = some .unverifiable := by decide

-- An argument that does not suit: invalid. A native int for a managed pointer: correct, and
-- unverifiable. A controlled-mutability managed pointer: invalid.
example : (run (ctor [right]) .other [left, .null]).failed = [.correct, .verifiable] := by decide
example : (run (ctor [right]) .other [left, .null]).verdict? = some .invalid := by decide
example : (run (ctor [.byref int32]) .other [nativeInt, .null]
    (a := (isFalse (LoadsStores.Examples.native_not_byref _), ()))).failed = [.verifiable] := by decide
example : (run (ctor [.byref int32]) .other [nativeInt, .null]
    (a := (isFalse (LoadsStores.Examples.native_not_byref _), ()))).verdict?
    = some .unverifiable := by decide
example : (run (ctor [left]) .other [nativeInt, .null]
    (a := (isFalse LoadsStores.Examples.native_not_left, ()))).failed
    = [.correct, .verifiable] := by decide
example : (run (ctor [.byref int32]) .other [.controlled int32, .null]
    (a := (isFalse (LoadsStores.Examples.controlled_not_byref _ _), ()))).verdict?
    = some .invalid := by decide

-- After ldftn, a constructor that is not a delegate's is judged as any other: what the function is
-- does not count.
example : run (ctor [left]) (.ldftn { virtual with kind := .typeDef } true false) [left, .null]
    = made := by decide

/-! ### A delegate -/

-- dup; ldvirtftn; newobj for a virtual method; ldftn; newobj for a static method with a null
-- target, and for an instance method that is not virtual.
example : run ctorDel (.dupLdvirtftn virtual false) [ftn, left, .null] = madeDel := by decide
example : run ctorDel (.ldftn static false false) [ftn, .null, .null] = madeDel := by decide
example : run ctorDel (.ldftn instance' false false) [ftn, left, .null] = madeDel := by decide

-- A null target for an instance method (F-166): accepted in both sequences.
example : run ctorDel (.ldftn instance' false false) [ftn, .null, .null] = madeDel := by decide
example : run ctorDel (.dupLdvirtftn virtual false) [ftn, .null, .null] = madeDel := by decide

-- The depth of the stack: a delegate takes two arguments.
example : (run ctorDel (.ldftn static false false) [.null]).failed = [.stack] := by decide
example : run ctorDel (.ldftn static false false) [ftn, .null] = .ok (.fallThrough ⟨[del]⟩) := by decide

-- What is asked of the sequence and of the function is reported with a stack that is too short.
example : (run ctorDel .other [.null]).failed = [.sequence, .stack] := by decide
example : (run ctorDel (.ldftn virtual true true) []).failed = [.direct, .noBranch, .stack] := by decide
example : (run ctorDel (.dupLdvirtftn static false) []).failed = [.virtual, .stack] := by decide
example : (runWith { plain with params := [int32] } ctorDel (.ldftn static false false) []).failed
    = [.signature, .stack] := by decide

-- Outside the sequences (F-168): unverifiable, from a method pointer and from a native int. An int32
-- is invalid, and so is a target that is no object.
example : (run ctorDel .other [ftn, left, .null]).failed = [.sequence] := by decide
example : (run ctorDel .other [ftn, left, .null]).verdict? = some .unverifiable := by decide
example : (run ctorDel .other [nativeInt, left, .null]).failed = [.sequence] := by decide
example : (run ctorDel .other [nativeInt, left, .null]).verdict? = some .unverifiable := by decide
example : (run ctorDel .other [int32, left, .null]).failed = [.sequence, .correct] := by decide
example : (run ctorDel .other [int32, left, .null]).verdict? = some .invalid := by decide
example : (run ctorDel (.ldftn static false false) [ftn, nativeInt, .null]
    (a := (isFalse native_not_root, ()))).failed = [.correct, .directTarget] := by decide

-- dup; ldvirtftn; newobj, where function is not virtual, is static, or is no method token.
example : (run ctorDel (.dupLdvirtftn instance' false) [ftn, left, .null]).failed = [.virtual] := by
  decide
example : (run ctorDel (.dupLdvirtftn instance' false) [ftn, left, .null]).verdict?
    = some .unverifiable := by decide
example : (run ctorDel (.dupLdvirtftn { static with isVirtual := true } false)
    [ftn, .null, .null]).failed = [.virtual] := by decide
example : (run ctorDel (.dupLdvirtftn { virtual with kind := .fieldRef } false)
    [ftn, left, .null]).failed = [.virtual] := by decide

-- A target of an unrelated class (F-169).
example : (run ctorDel (.dupLdvirtftn virtual false) [ftn, right, .null]).failed
    = [.virtualTarget] := by decide
example : (run ctorDel (.dupLdvirtftn virtual false) [ftn, right, .null]).verdict?
    = some .unverifiable := by decide
example : (run ctorDel (.ldftn instance' false false) [ftn, right, .null]).failed
    = [.directTarget] := by decide

-- A static method with a target that is not null: unverifiable.
example : (run ctorDel (.ldftn static false false) [ftn, left, .null]).failed = [.directTarget] := by
  decide
example : (run ctorDel (.ldftn static false false) [ftn, left, .null]).verdict?
    = some .unverifiable := by decide

-- ldftn of a virtual instance method (F-167): unverifiable, by item 1, whatever the target is. Item 6
-- fails as well where the method is not final and the target is not argument 0.
example : (run ctorDel (.ldftn virtual false true) [ftn, left, .null]).failed = [.direct] := by decide
example : (run ctorDel (.ldftn virtual false true) [ftn, left, .null]).verdict?
    = some .unverifiable := by decide
example : (run ctorDel (.ldftn virtual false false) [ftn, left, .null]).failed
    = [.direct, .argument0] := by decide
example : (run ctorDel (.ldftn { virtual with isFinal := true } false false) [ftn, left, .null]).failed
    = [.direct] := by decide
example : (run ctorDel (.ldftn { virtual with this := some root } false false)
    [ftn, .boxed int32, .null]).failed = [.direct] := by decide
example : (run ctorDel (.ldftn { instance' with kind := .typeRef } false false)
    [ftn, left, .null]).failed = [.direct] := by decide

-- A static virtual method takes a null target, and item 6 does not concern it.
example : run ctorDel (.ldftn { static with isVirtual := true } false false) [ftn, .null, .null]
    = madeDel := by decide

-- A branch into the sequence.
example : (run ctorDel (.dupLdvirtftn virtual true) [ftn, left, .null]).failed = [.noBranch] := by
  decide
example : (run ctorDel (.ldftn static true false) [ftn, .null, .null]).failed = [.noBranch] := by
  decide
example : (run ctorDel (.ldftn static true false) [ftn, .null, .null]).verdict?
    = some .unverifiable := by decide

/-! ### An instance method of a value type (F-176) -/

/-- Null is not related to a managed pointer. -/
theorem null_not_byref (t : Ty) : ¬ Verifier program .null (.byref t) := fun h => by
  obtain ⟨x, hx, _⟩ := LoadsStores.Examples.only_byref_to_byref h _ rfl
  cases hx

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

/-- An instance method of the value type `value`, not virtual, whose this signature is a managed
pointer to it. -/
def ofValue : Function := { static with this := some (.byref value) }

/-- A virtual method of the value type `value`, not final, with the this signature given. -/
def virtualOfValue (this : Ty) : Function := { static with this := some this, isVirtual := true }

-- After ldftn of a method that is not virtual: a boxed value and a null are unverifiable, and a
-- managed pointer to the value, which has the type of the this signature, is invalid.
example : (run ctorDel (.ldftn ofValue false false) [ftn, .boxed value, .null]
    (t := apart (LoadsStores.Examples.boxed_not_byref _ _))).failed = [.directTarget] := by decide
example : (run ctorDel (.ldftn ofValue false false) [ftn, .boxed value, .null]
    (t := apart (LoadsStores.Examples.boxed_not_byref _ _))).verdict? = some .unverifiable := by decide
example : (run ctorDel (.ldftn ofValue false false) [ftn, .boxed value, .null]
    (t := apart (LoadsStores.Examples.boxed_not_byref _ _))).restsOn shape
    |>.contains (.own .valueTypeTarget) := by decide
example : (run ctorDel (.ldftn ofValue false false) [ftn, .null, .null]
    (t := apart (null_not_byref _))).failed = [.directTarget] := by decide
example : (run ctorDel (.ldftn ofValue false false) [ftn, .byref value, .null]
    (a := (isFalse (byref_not_root _), ()))).failed = [.correct] := by decide
example : (run ctorDel (.ldftn ofValue false false) [ftn, .byref value, .null]
    (a := (isFalse (byref_not_root _), ()))).verdict? = some .invalid := by decide

-- After dup; ldvirtftn of a virtual method, with a boxed value as the target: unverifiable where the
-- this signature is a managed pointer, and accepted where it is the boxed type.
example : (run ctorDel (.dupLdvirtftn (virtualOfValue (.byref value)) false) [ftn, .boxed value, .null]
    (t := apart (LoadsStores.Examples.boxed_not_byref _ _))).failed = [.virtualTarget] := by decide
example : (run ctorDel (.dupLdvirtftn (virtualOfValue (.byref value)) false) [ftn, .boxed value, .null]
    (t := apart (LoadsStores.Examples.boxed_not_byref _ _))).verdict? = some .unverifiable := by decide
example : run ctorDel (.dupLdvirtftn (virtualOfValue (.boxed value)) false)
    [ftn, .boxed value, .null] = madeDel := by decide

-- The same methods named on System.Object: a boxed value is accepted.
example : run ctorDel (.dupLdvirtftn (virtualOfValue root) false) [ftn, .boxed value, .null]
    = madeDel := by decide

/-! ### Delegate-assignable-to -/

/-- ldftn of a static method of signature `t`, for a delegate whose `Invoke` has the signature `d`. -/
def bind (t d : Signature)
    (g : SignatureDecision program .working t d := by
      exact (settledEach _ _ (by decide), settled (by decide))) : Result Clause (Succ Ty) :=
  runWith d ctorDel (.ldftn { static with signature := t } false false) [ftn, .null, .null]
    (settled (by decide), ()) noSecond (forFunction g)

/-- A signature with one parameter and a result. -/
def one (param result : Ty) : Signature := { plain with params := [param], result := result }

-- The same signature.
example : bind (one left int32) (one left int32) = madeDel := by decide

-- The directions as printed: the parameter of the target is assignable-to that of the delegate, and
-- the result of the delegate to that of the target. So a target that takes a `left` may be bound to a
-- delegate that takes an object, and not the other way round (finding F-052).
example : bind (one left root) (one root left) = madeDel := by decide
example : (bind (one root int32) (one left int32)).failed = [.signature] := by decide
example : (bind (one int32 left) (one int32 root)).failed = [.signature] := by decide
example : (bind (one int32 left) (one int32 root)).verdict? = some .unverifiable := by decide

-- Another number of parameters, on either side, and another calling convention.
example : (bind plain { plain with params := [int32] }).failed = [.signature] := by decide
example : (bind { plain with params := [int32] } plain).failed = [.signature] := by decide
example : (bind { plain with convention := ⟨false, 0, none⟩ } plain).failed = [.signature] := by decide

-- The same condition after dup; ldvirtftn.
example : (runWith (one int32 .void) ctorDel (.dupLdvirtftn virtual false) [ftn, left, .null]).failed
    = [.signature] := by decide

end Examples

end Codicil.Newobj
