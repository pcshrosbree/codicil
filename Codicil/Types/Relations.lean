import Codicil.Types.Functions

/-!
# The relations on types

Where each relation is defined:

* *compatible-with* on signature types: §I.8.7.1, rules 1 to 9. It uses
  *array-element-compatible-with* and *method-signature compatible-with*, defined in
  the same section after the rules.
* *compatible-with* on location types: §I.8.7.2, rules 1 and 2, which extend the
  relation of §I.8.7.1 to managed pointers by *pointer-element-compatible-with*,
  defined there too.
* *assignable-to*: §I.8.7.3, rules 1 to 5. Under the working choice of finding F-031
  the bullet of §III.1.8.1.1 on boxed generic parameters adds no rule to it; the rule
  it would add is stated separately, as `BoxedConstraintRule`.
* *verifier-assignable-to*: §III.1.8.1.2.3, rules 1 to 9, on the verification types
  of the two types.

The relations are defined in terms of each other (method-signature compatible-with
uses assignable-to, which uses compatible-with, which uses method-signature
compatible-with), so they are one inductive family, `Holds`, indexed by a `Fact`. Its
constructors are the rules, in the standard's order. Each relation is the least one
closed under its rules (finding F-038). The family takes a `Reading`, for findings
F-030, F-032 and F-011; `Compatible`, `Location`, `Assignable` and `Verifier`
are the relations under the working choices.

The second form is a checker of certificates. A certificate is a finite derivation,
written out with every intermediate type; `Certificate.check` computes the judgment a
certificate proves, if it proves one. `certificate_iff` shows that a judgment holds
exactly when some certificate checks to it. This is not a procedure that decides the
relations: the rules of transitivity range over every type, and nothing here bounds
the search for the intermediate type. `Codicil/Types/Decide.lean` has two procedures
that search for it. Their answers are proved right, and they do not settle every
judgment.

The base draft is author 2's. Changed from it, for the working choices: rule 6 of
compatible-with relates general arrays only (finding F-030); assignable-to has no rule
for boxed generic parameters (finding F-031); a controlled-mutability pointer is not a
managed pointer type for §I.8.7.2 (finding F-032); rules 6 and 7 of
verifier-assignable-to apply only when the boxed content is a value type (finding
F-033).

The rules for method signatures are kept as printed: "P is assignable-to Q" for each
parameter P of T and corresponding Q of U, and "Q is assignable-to P" for the return
types. The direction is the standard's.

The augments document amends the sections cited here under three headings.
"Covariant Return Types" adds to §I.8.7.1 a relation, covariant-return-compatible-with,
that governs overriding (§II.10.3.2); it is not defined here, since none of the three
relations uses it. "Function Pointer Type Identity" amends item iv of §I.8.7: only
whether a calling convention is managed is part of a function pointer type; it bears on
rule 2 of method-signature compatible-with and is cited there (finding F-044). "Ref
Fields" changes where the byref constraint of §I.8.7, item i, is defined; it does not
bear on the relations.

The examples are checked by Lean's kernel. They show what the definitions compute, not
that they read the standard correctly.
-/

namespace Codicil.Types

open Codicil

/-- The rank of an array (§II.14.2): 1 for a vector. -/
def rank : ArrayShape → Nat
  | .vector => 1
  | .general n => n + 1

/-- The two array shapes that rule 6 of compatible-with relates: "T is an array with
rank r … and U is an array with the same rank r". Under the working choice of finding
F-030 rule 6 is about general arrays, and vectors are left to rules 5 and 7; under
`Reading.vectorsInRule6` it relates any two arrays of the same rank. -/
def Rule6Shapes (rd : Reading) (s z : ArrayShape) : Prop :=
  rank s = rank z ∧ (rd.rule6Vectors = true ∨ (s ≠ .vector ∧ z ≠ .vector))

instance (rd : Reading) (s z : ArrayShape) : Decidable (Rule6Shapes rd s z) := by
  unfold Rule6Shapes; infer_instance

/-- The executable form of `Rule6Shapes`. -/
def rule6Shapes (rd : Reading) (s z : ArrayShape) : Bool :=
  rank s == rank z && (rd.rule6Vectors || (s != .vector && z != .vector))

theorem rule6Shapes_iff (rd : Reading) (s z : ArrayShape) :
    Rule6Shapes rd s z ↔ rule6Shapes rd s z = true := by
  simp [Rule6Shapes, rule6Shapes]

/-- Is the type a managed pointer type, for §I.8.7.2? An ordinary managed pointer is.
Under the working choice of finding F-032 a controlled-mutability pointer is not; under
`Reading.controlledAsOrdinary` it is. -/
def Managed (rd : Reading) (t : Ty) : Prop :=
  (∃ v, t = .byref v) ∨ (rd.controlledAsManaged = true ∧ ∃ v, t = .controlled v)

/-- The executable form of `Managed`. -/
def managed (rd : Reading) : Ty → Bool
  | .byref _ => true
  | .controlled _ => rd.controlledAsManaged
  | _ => false

theorem managed_iff (rd : Reading) (t : Ty) : Managed rd t ↔ managed rd t = true := by
  cases t <;> simp [Managed, managed]

/-- The judgments the relations are made of. `ver t u` is a rule of
verifier-assignable-to applied to `t` and `u`, which are already verification types. -/
inductive Fact where
  /-- compatible-with on signature types, §I.8.7.1 -/
  | sig (t u : Ty)
  /-- rule 8 of compatible-with: the arguments `a` and `b` agree under the variances `ds` -/
  | args (ds : List Variance) (a b : Args)
  /-- array-element-compatible-with, §I.8.7.1 -/
  | elem (t u : Ty)
  /-- method-signature compatible-with, §I.8.7.1 -/
  | method (t u : Ty)
  /-- rule 3 of method-signature compatible-with: each parameter is assignable-to its
  counterpart -/
  | params (a b : Args)
  /-- compatible-with on location types, §I.8.7.2 -/
  | loc (t u : Ty)
  /-- pointer-element-compatible-with, §I.8.7.2 -/
  | pointer (t u : Ty)
  /-- assignable-to, §I.8.7.3 -/
  | assign (t u : Ty)
  /-- the rules of verifier-assignable-to, §III.1.8.1.2.3, on verification types -/
  | ver (t u : Ty)
  deriving DecidableEq

/-- The relations of §I.8.7 and §III.1.8.1.2.3, rule by rule. -/
inductive Holds (p : Program) (rd : Reading) : Fact → Prop where
  /- §I.8.7.1: "A signature type T is compatible-with a signature type U if and only
  if at least one of the following holds. [Formally, the compatible-with relation is
  the smallest relation that is closed under the following rules.]" -/
  /-- "1. T is identical to U." -/
  | same {t : Ty} : Holds p rd (.sig t t)
  /-- "2. There exists some V such that T is compatible-with V and V is
  compatible-with U." -/
  | through {t v u : Ty} : Holds p rd (.sig t v) → Holds p rd (.sig v u) → Holds p rd (.sig t u)
  /-- "3. T is a reference type, and U is the direct base class of T." -/
  | parent {t u : Ty} : reference t = true → directBase p t = some u → Holds p rd (.sig t u)
  /-- "4. T is a reference type, and U is an interface directly implemented by T." -/
  | implements {t u : Ty} : reference t = true → u ∈ interfaces p t → Holds p rd (.sig t u)
  /-- "5. T is a zero-based rank-1 array V[], and U is a zero-based rank-1 array W[],
  and V is array-element-compatible-with W." -/
  | vectors {v w : Ty} : Holds p rd (.elem v w) →
      Holds p rd (.sig (.array .vector v) (.array .vector w))
  /-- "6. T is an array with rank r and element type V, and U is an array with the
  same rank r and element type W, and V is array-element-compatible-with W."
  (finding F-030) -/
  | arrays {s z : ArrayShape} {v w : Ty} : Rule6Shapes rd s z → Holds p rd (.elem v w) →
      Holds p rd (.sig (.array s v) (.array z w))
  /-- "7. T is a zero-based rank-1 array V[], and U is IList<W>, and V is
  array-element-compatible-with W." -/
  | list {v w : Ty} : Holds p rd (.elem v w) →
      Holds p rd (.sig (.array .vector v) (.named .iface p.listName (.cons w .nil)))
  /-- "8. T is D<T1,…,Tn> and U is D<U1,…,Un> for some interface or delegate type D
  with variance declarations var_1 to var_n, and for each i from 1 to n, one of the
  following holds: …" -/
  | variant {k : TypeKind} {n : Nat} {a b : Args} : (k = .iface ∨ k = .delegate) →
      Holds p rd (.args (p.variance n) a b) → Holds p rd (.sig (.named k n a) (.named k n b))
  /-- Rule 8, when no parameter is left. -/
  | empty : Holds p rd (.args [] .nil .nil)
  /-- "a. var_i = none (no variance), and Ti is identical to Ui" -/
  | invariant {ds : List Variance} {t : Ty} {a b : Args} : Holds p rd (.args ds a b) →
      Holds p rd (.args (.invariant :: ds) (.cons t a) (.cons t b))
  /-- "b. var_i = + (covariance), and Ti is compatible-with Ui" -/
  | covariant {ds : List Variance} {t u : Ty} {a b : Args} : Holds p rd (.sig t u) →
      Holds p rd (.args ds a b) → Holds p rd (.args (.covariant :: ds) (.cons t a) (.cons u b))
  /-- "c. var_i = - (contravariance), and Ui is compatible-with Ti" -/
  | contravariant {ds : List Variance} {t u : Ty} {a b : Args} : Holds p rd (.sig u t) →
      Holds p rd (.args ds a b) → Holds p rd (.args (.contravariant :: ds) (.cons t a) (.cons u b))
  /-- "9. T and U are method signatures and T is method-signature compatible-with U." -/
  | methods {t u : Ty} : Holds p rd (.method t u) → Holds p rd (.sig t u)
  /- §I.8.7.1: "A signature type T is array-element-compatible-with a signature type U
  if and only if T has underlying type V and U has underlying type W and either:" -/
  /-- "1. V is compatible-with W; or" -/
  | elements {t u : Ty} : Holds p rd (.sig (underlying t) (underlying u)) → Holds p rd (.elem t u)
  /-- "2. V and W have the same reduced type." -/
  | bits {t u : Ty} : reduced (underlying t) = reduced (underlying u) → Holds p rd (.elem t u)
  /-- §I.8.7.1: "A method signature type T is method-signature compatible-with a method
  signature type U if and only if: 1. For each signature, independently, if the
  signature is for an instance method it carries the type of this. […] 2. The calling
  conventions of T and U shall match exactly, ignoring the distinction between static
  and instance methods … 3. For each parameter type of P of T, and corresponding type Q
  of U, P is assignable-to Q. 4. For the return type P of T, and return type Q of U, Q
  is assignable-to P."

  Rule 1: each receiver is static or carried as the first parameter (finding F-046).
  Rule 2: the two share one convention key (finding F-044). Rule 3: the parameter lists
  are paired off to the end of both, so they have the same length (finding F-043). The
  directions of rules 3 and 4 are the standard's, as printed. -/
  | signature {c : ConventionKey} {i j : Receiver} {a b : Args} {t u : Ty} :
      (i = .staticMethod ∨ i = .included) → (j = .staticMethod ∨ j = .included) →
      Holds p rd (.params a b) → Holds p rd (.assign u t) →
      Holds p rd (.method (.method c i a t) (.method c j b u))
  /-- Rule 3 of method-signature compatible-with, when no parameter is left. -/
  | noParams : Holds p rd (.params .nil .nil)
  /-- Rule 3, for one pair of corresponding parameters. -/
  | nextParam {t u : Ty} {a b : Args} : Holds p rd (.assign t u) → Holds p rd (.params a b) →
      Holds p rd (.params (.cons t a) (.cons u b))
  /- §I.8.7.2: "A location type T is compatible-with a location type U if and only if
  one of the following holds." -/
  /-- "1. T and U are not managed pointer types and T is compatible-with U according to
  the definition in §I.8.7.1." -/
  | ordinary {t u : Ty} : managed rd t = false → managed rd u = false → Holds p rd (.sig t u) →
      Holds p rd (.loc t u)
  /-- "2. T and U are both managed pointer types and T is pointer-element-compatible-with
  U." -/
  | pointers {v w : Ty} : Holds p rd (.pointer (.byref v) (.byref w)) →
      Holds p rd (.loc (.byref v) (.byref w))
  /-- "A managed pointer type T is pointer-element-compatible-with a managed pointer type
  U if and only if T has verification type V and U has verification type W and V is
  identical to W." (§I.8.7.2) -/
  | pointerEq {v w : Ty} : verificationIn rd (.byref v) = verificationIn rd (.byref w) →
      Holds p rd (.pointer (.byref v) (.byref w))
  /- §I.8.7.3: "A location type T is assignable-to a location type U if one of the
  following holds:" -/
  /-- "1. T is identical to U." -/
  | identity {t : Ty} : Holds p rd (.assign t t)
  /-- "2. There exists some V such that T is assignable-to V and V is assignable-to U." -/
  | chain {t v u : Ty} : Holds p rd (.assign t v) → Holds p rd (.assign v u) →
      Holds p rd (.assign t u)
  /-- "3. T has intermediate type V, U has intermediate type W, and V is identical to W." -/
  | representation {t u : Ty} : intermediateIn rd t = intermediateIn rd u → Holds p rd (.assign t u)
  /-- "4. T has intermediate type native int and U has intermediate type int32, or
  vice-versa." The first half. -/
  | native32 {t u : Ty} : intermediateIn rd t = .integer .native false →
      intermediateIn rd u = .integer .w32 false → Holds p rd (.assign t u)
  /-- Rule 4, "or vice-versa". -/
  | toNative {t u : Ty} : intermediateIn rd t = .integer .w32 false →
      intermediateIn rd u = .integer .native false → Holds p rd (.assign t u)
  /-- "5. T is compatible-with U." Compatible-with on location types (§I.8.7.2). -/
  | compatible {t u : Ty} : Holds p rd (.loc t u) → Holds p rd (.assign t u)
  /- §III.1.8.1.2.3: "A type Q is verifier-assignable-to R (sometimes written R := Q)
  if and only if T is the verification type of Q, and U is the verification type of R,
  and at least one of the following holds:" -/
  /-- "1. T is identical to U." -/
  | equal {t : Ty} : Holds p rd (.ver t t)
  /-- "2. There exists some V such that T is verifier-assignable-to V and V is
  verifier-assignable-to U." Verifier-assignable-to is the rules applied to
  verification types, so each of the three is taken to its verification type. -/
  | via {t v u : Ty} : Holds p rd (.ver (verificationIn rd t) (verificationIn rd v)) →
      Holds p rd (.ver (verificationIn rd v) (verificationIn rd u)) → Holds p rd (.ver t u)
  /-- "3. T is assignable-to U according to the rules in §I.8.7.3." -/
  | assignment {t u : Ty} : Holds p rd (.assign t u) → Holds p rd (.ver t u)
  /-- "4. T is a controlled-mutability managed pointer type to type V and U is a
  controlled-mutability managed pointer type to type W and V is
  pointer-element-assignable-to W." Pointer-element-assignable-to is read as
  pointer-element-compatible-with on V& and W& (finding F-039). -/
  | controlled {v w : Ty} : Holds p rd (.pointer (.byref v) (.byref w)) →
      Holds p rd (.ver (.controlled v) (.controlled w))
  /-- "5. T is a managed pointer type V& and U is a controlled-mutability managed
  pointer type to type W and V is pointer-element-assignable-to W." -/
  | restrict {v w : Ty} : Holds p rd (.pointer (.byref v) (.byref w)) →
      Holds p rd (.ver (.byref v) (.controlled w))
  /-- "6. T is boxed V and U is the immediate base class of V." The immediate base
  class of V is the base class of its boxed form (finding F-045), which exists only
  when V is a value type that can be boxed (finding F-033, ruled). -/
  | boxParent {v u : Ty} : directBase p (.boxed v) = some u → Holds p rd (.ver (.boxed v) u)
  /-- "7. T is boxed V and U is an interface directly implemented by V." Only when V is
  a value type that can be boxed (finding F-033, ruled). -/
  | boxInterface {v u : Ty} : boxableValue v = true → u ∈ interfaces p v →
      Holds p rd (.ver (.boxed v) u)
  /-- "8. T is boxed X for a generic parameter X and V is a generic constraint declared
  on parameter X." V is read as U (finding F-040). -/
  | constraintType {n : Nat} {u : Ty} : u ∈ p.constraints n → Holds p rd (.ver (.boxed (.param n)) u)
  /-- "9. T is the null type, and U is a reference type." -/
  | nullRef {u : Ty} : reference u = true → Holds p rd (.ver .null u)

/-- Compatible-with on signature types (§I.8.7.1), under the working choices. -/
abbrev Compatible (p : Program) (t u : Ty) : Prop := Holds p Reading.working (.sig t u)

/-- Compatible-with on location types (§I.8.7.2), under the working choices. -/
abbrev Location (p : Program) (t u : Ty) : Prop := Holds p Reading.working (.loc t u)

/-- Assignable-to (§I.8.7.3), under the working choices. -/
abbrev Assignable (p : Program) (t u : Ty) : Prop := Holds p Reading.working (.assign t u)

/-- Verifier-assignable-to under a reading: "Q is verifier-assignable-to R … if and
only if T is the verification type of Q, and U is the verification type of R, and" one
of the rules holds of T and U (§III.1.8.1.2.3). -/
abbrev VerifierIn (p : Program) (rd : Reading) (q r : Ty) : Prop :=
  Holds p rd (.ver (verificationIn rd q) (verificationIn rd r))

/-- Verifier-assignable-to under the working choices. "U := T" means that T is
verifier-assignable-to U. -/
abbrev Verifier (p : Program) (q r : Ty) : Prop := VerifierIn p Reading.working q r

/-- The rule that the bullet of §III.1.8.1.1 would add to assignable-to, under author
2's reading of finding F-031: "boxed generic parameters: a boxed generic parameter is
assignable-to (§I.8.7.3)the constraint types declared on the generic parameter". Under
the working choice it is not a rule of assignable-to: boxed X is related to its
constraints by rule 8 of verifier-assignable-to only. The rule is not wired into a
second copy of the relations. -/
def BoxedConstraintRule (p : Program) (t u : Ty) : Prop :=
  ∃ n, t = .boxed (.param n) ∧ u ∈ p.constraints n

/-! ## The executable form: certificates -/

/-- A derivation, written out: one constructor for each rule, with every type the rule
names. -/
inductive Certificate where
  | same (t : Ty)
  | through (t v u : Ty) (h0 h1 : Certificate)
  | parent (t u : Ty)
  | implements (t u : Ty)
  | vectors (v w : Ty) (h0 : Certificate)
  | arrays (s z : ArrayShape) (v w : Ty) (h0 : Certificate)
  | list (v w : Ty) (h0 : Certificate)
  | variant (k : TypeKind) (n : Nat) (a b : Args) (h0 : Certificate)
  | empty
  | invariant (ds : List Variance) (t : Ty) (a b : Args) (h0 : Certificate)
  | covariant (ds : List Variance) (t u : Ty) (a b : Args) (h0 h1 : Certificate)
  | contravariant (ds : List Variance) (t u : Ty) (a b : Args) (h0 h1 : Certificate)
  | methods (t u : Ty) (h0 : Certificate)
  | elements (t u : Ty) (h0 : Certificate)
  | bits (t u : Ty)
  | signature (c : ConventionKey) (i j : Receiver) (a b : Args) (t u : Ty) (h0 h1 : Certificate)
  | noParams
  | nextParam (t u : Ty) (a b : Args) (h0 h1 : Certificate)
  | ordinary (t u : Ty) (h0 : Certificate)
  | pointers (v w : Ty) (h0 : Certificate)
  | pointerEq (v w : Ty)
  | identity (t : Ty)
  | chain (t v u : Ty) (h0 h1 : Certificate)
  | representation (t u : Ty)
  | native32 (t u : Ty)
  | toNative (t u : Ty)
  | compatible (t u : Ty) (h0 : Certificate)
  | equal (t : Ty)
  | via (t v u : Ty) (h0 h1 : Certificate)
  | assignment (t u : Ty) (h0 : Certificate)
  | controlled (v w : Ty) (h0 : Certificate)
  | restrict (v w : Ty) (h0 : Certificate)
  | boxParent (v u : Ty)
  | boxInterface (v u : Ty)
  | constraintType (n : Nat) (u : Ty)
  | nullRef (u : Ty)

/-- The judgment a certificate proves, if it proves one: each case tests the
conditions of its rule, and the judgments of the certificates under it. -/
def Certificate.check (p : Program) (rd : Reading) : Certificate → Option Fact
  | .same t => some (.sig t t)
  | .through t v u h0 h1 =>
      if (check p rd h0 = some (.sig t v)) ∧ (check p rd h1 = some (.sig v u)) then some (.sig t u) else none
  | .parent t u =>
      if (reference t = true) ∧ (directBase p t = some u) then some (.sig t u) else none
  | .implements t u =>
      if (reference t = true) ∧ (u ∈ interfaces p t) then some (.sig t u) else none
  | .vectors v w h0 =>
      if (check p rd h0 = some (.elem v w)) then some (.sig (.array .vector v) (.array .vector w)) else none
  | .arrays s z v w h0 =>
      if (Rule6Shapes rd s z) ∧ (check p rd h0 = some (.elem v w)) then some (.sig (.array s v) (.array z w)) else none
  | .list v w h0 =>
      if (check p rd h0 = some (.elem v w)) then some (.sig (.array .vector v) (.named .iface p.listName (.cons w .nil))) else none
  | .variant k n a b h0 =>
      if (k = .iface ∨ k = .delegate) ∧ (check p rd h0 = some (.args (p.variance n) a b)) then some (.sig (.named k n a) (.named k n b)) else none
  | .empty => some (.args [] .nil .nil)
  | .invariant ds t a b h0 =>
      if (check p rd h0 = some (.args ds a b)) then some (.args (.invariant :: ds) (.cons t a) (.cons t b)) else none
  | .covariant ds t u a b h0 h1 =>
      if (check p rd h0 = some (.sig t u)) ∧ (check p rd h1 = some (.args ds a b)) then some (.args (.covariant :: ds) (.cons t a) (.cons u b)) else none
  | .contravariant ds t u a b h0 h1 =>
      if (check p rd h0 = some (.sig u t)) ∧ (check p rd h1 = some (.args ds a b)) then some (.args (.contravariant :: ds) (.cons t a) (.cons u b)) else none
  | .methods t u h0 =>
      if (check p rd h0 = some (.method t u)) then some (.sig t u) else none
  | .elements t u h0 =>
      if (check p rd h0 = some (.sig (underlying t) (underlying u))) then some (.elem t u) else none
  | .bits t u =>
      if (reduced (underlying t) = reduced (underlying u)) then some (.elem t u) else none
  | .signature c i j a b t u h0 h1 =>
      if (i = .staticMethod ∨ i = .included) ∧ (j = .staticMethod ∨ j = .included) ∧ (check p rd h0 = some (.params a b)) ∧ (check p rd h1 = some (.assign u t)) then some (.method (.method c i a t) (.method c j b u)) else none
  | .noParams => some (.params .nil .nil)
  | .nextParam t u a b h0 h1 =>
      if (check p rd h0 = some (.assign t u)) ∧ (check p rd h1 = some (.params a b)) then some (.params (.cons t a) (.cons u b)) else none
  | .ordinary t u h0 =>
      if (managed rd t = false) ∧ (managed rd u = false) ∧ (check p rd h0 = some (.sig t u)) then some (.loc t u) else none
  | .pointers v w h0 =>
      if (check p rd h0 = some (.pointer (.byref v) (.byref w))) then some (.loc (.byref v) (.byref w)) else none
  | .pointerEq v w =>
      if (verificationIn rd (.byref v) = verificationIn rd (.byref w)) then some (.pointer (.byref v) (.byref w)) else none
  | .identity t => some (.assign t t)
  | .chain t v u h0 h1 =>
      if (check p rd h0 = some (.assign t v)) ∧ (check p rd h1 = some (.assign v u)) then some (.assign t u) else none
  | .representation t u =>
      if (intermediateIn rd t = intermediateIn rd u) then some (.assign t u) else none
  | .native32 t u =>
      if (intermediateIn rd t = .integer .native false) ∧ (intermediateIn rd u = .integer .w32 false) then some (.assign t u) else none
  | .toNative t u =>
      if (intermediateIn rd t = .integer .w32 false) ∧ (intermediateIn rd u = .integer .native false) then some (.assign t u) else none
  | .compatible t u h0 =>
      if (check p rd h0 = some (.loc t u)) then some (.assign t u) else none
  | .equal t => some (.ver t t)
  | .via t v u h0 h1 =>
      if (check p rd h0 = some (.ver (verificationIn rd t) (verificationIn rd v))) ∧ (check p rd h1 = some (.ver (verificationIn rd v) (verificationIn rd u))) then some (.ver t u) else none
  | .assignment t u h0 =>
      if (check p rd h0 = some (.assign t u)) then some (.ver t u) else none
  | .controlled v w h0 =>
      if (check p rd h0 = some (.pointer (.byref v) (.byref w))) then some (.ver (.controlled v) (.controlled w)) else none
  | .restrict v w h0 =>
      if (check p rd h0 = some (.pointer (.byref v) (.byref w))) then some (.ver (.byref v) (.controlled w)) else none
  | .boxParent v u =>
      if (directBase p (.boxed v) = some u) then some (.ver (.boxed v) u) else none
  | .boxInterface v u =>
      if (boxableValue v = true) ∧ (u ∈ interfaces p v) then some (.ver (.boxed v) u) else none
  | .constraintType n u =>
      if (u ∈ p.constraints n) then some (.ver (.boxed (.param n)) u) else none
  | .nullRef u =>
      if (reference u = true) then some (.ver .null u) else none

/-- A certificate that checks proves its judgment. -/
theorem Certificate.sound {p : Program} {rd : Reading} {d : Certificate} {f : Fact}
    (h : d.check p rd = some f) : Holds p rd f := by
  induction d generalizing f with
  | same t => simp only [check] at h; cases h; exact .same
  | through t v u h0 h1 ih0 ih1 =>
    simp only [check] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst f; rename_i yes; exact .through (ih0 yes.1) (ih1 yes.2)
  | parent t u =>
    simp only [check] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst f; rename_i yes; exact .parent yes.1 yes.2
  | implements t u =>
    simp only [check] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst f; rename_i yes; exact .implements yes.1 yes.2
  | vectors v w h0 ih0 =>
    simp only [check] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst f; rename_i yes; exact .vectors (ih0 yes)
  | arrays s z v w h0 ih0 =>
    simp only [check] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst f; rename_i yes; exact .arrays yes.1 (ih0 yes.2)
  | list v w h0 ih0 =>
    simp only [check] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst f; rename_i yes; exact .list (ih0 yes)
  | variant k n a b h0 ih0 =>
    simp only [check] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst f; rename_i yes; exact .variant yes.1 (ih0 yes.2)
  | empty => simp only [check] at h; cases h; exact .empty
  | invariant ds t a b h0 ih0 =>
    simp only [check] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst f; rename_i yes; exact .invariant (ih0 yes)
  | covariant ds t u a b h0 h1 ih0 ih1 =>
    simp only [check] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst f; rename_i yes; exact .covariant (ih0 yes.1) (ih1 yes.2)
  | contravariant ds t u a b h0 h1 ih0 ih1 =>
    simp only [check] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst f; rename_i yes; exact .contravariant (ih0 yes.1) (ih1 yes.2)
  | methods t u h0 ih0 =>
    simp only [check] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst f; rename_i yes; exact .methods (ih0 yes)
  | elements t u h0 ih0 =>
    simp only [check] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst f; rename_i yes; exact .elements (ih0 yes)
  | bits t u =>
    simp only [check] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst f; rename_i yes; exact .bits yes
  | signature c i j a b t u h0 h1 ih0 ih1 =>
    simp only [check] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst f; rename_i yes
    obtain ⟨a0, a1, a2, a3⟩ := yes
    exact .signature a0 a1 (ih0 a2) (ih1 a3)
  | noParams => simp only [check] at h; cases h; exact .noParams
  | nextParam t u a b h0 h1 ih0 ih1 =>
    simp only [check] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst f; rename_i yes; exact .nextParam (ih0 yes.1) (ih1 yes.2)
  | ordinary t u h0 ih0 =>
    simp only [check] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst f; rename_i yes
    obtain ⟨a0, a1, a2⟩ := yes
    exact .ordinary a0 a1 (ih0 a2)
  | pointers v w h0 ih0 =>
    simp only [check] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst f; rename_i yes; exact .pointers (ih0 yes)
  | pointerEq v w =>
    simp only [check] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst f; rename_i yes; exact .pointerEq yes
  | identity t => simp only [check] at h; cases h; exact .identity
  | chain t v u h0 h1 ih0 ih1 =>
    simp only [check] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst f; rename_i yes; exact .chain (ih0 yes.1) (ih1 yes.2)
  | representation t u =>
    simp only [check] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst f; rename_i yes; exact .representation yes
  | native32 t u =>
    simp only [check] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst f; rename_i yes; exact .native32 yes.1 yes.2
  | toNative t u =>
    simp only [check] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst f; rename_i yes; exact .toNative yes.1 yes.2
  | compatible t u h0 ih0 =>
    simp only [check] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst f; rename_i yes; exact .compatible (ih0 yes)
  | equal t => simp only [check] at h; cases h; exact .equal
  | via t v u h0 h1 ih0 ih1 =>
    simp only [check] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst f; rename_i yes; exact .via (ih0 yes.1) (ih1 yes.2)
  | assignment t u h0 ih0 =>
    simp only [check] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst f; rename_i yes; exact .assignment (ih0 yes)
  | controlled v w h0 ih0 =>
    simp only [check] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst f; rename_i yes; exact .controlled (ih0 yes)
  | restrict v w h0 ih0 =>
    simp only [check] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst f; rename_i yes; exact .restrict (ih0 yes)
  | boxParent v u =>
    simp only [check] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst f; rename_i yes; exact .boxParent yes
  | boxInterface v u =>
    simp only [check] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst f; rename_i yes; exact .boxInterface yes.1 yes.2
  | constraintType n u =>
    simp only [check] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst f; rename_i yes; exact .constraintType yes
  | nullRef u =>
    simp only [check] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst f; rename_i yes; exact .nullRef yes

/-- The two forms agree: a judgment holds exactly when some certificate checks to it. -/
theorem certificate_iff (p : Program) (rd : Reading) (f : Fact) :
    Holds p rd f ↔ ∃ d : Certificate, d.check p rd = some f := by
  refine ⟨fun h => ?_, fun ⟨_, h⟩ => Certificate.sound h⟩
  induction h with
  | @same t => exact ⟨.same t, rfl⟩
  | @through t v u _ _ ih0 ih1 =>
    obtain ⟨h0, e0⟩ := ih0; obtain ⟨h1, e1⟩ := ih1
    exact ⟨.through t v u h0 h1, by rw [Certificate.check, ite_eq_left ⟨e0, e1⟩]⟩
  | @parent t u s0 s1 => exact ⟨.parent t u, by rw [Certificate.check, ite_eq_left ⟨s0, s1⟩]⟩
  | @implements t u s0 s1 => exact ⟨.implements t u, by rw [Certificate.check, ite_eq_left ⟨s0, s1⟩]⟩
  | @vectors v w _ ih0 =>
    obtain ⟨h0, e0⟩ := ih0
    exact ⟨.vectors v w h0, by rw [Certificate.check, ite_eq_left e0]⟩
  | @arrays s z v w s0 _ ih0 =>
    obtain ⟨h0, e0⟩ := ih0
    exact ⟨.arrays s z v w h0, by rw [Certificate.check, ite_eq_left ⟨s0, e0⟩]⟩
  | @list v w _ ih0 =>
    obtain ⟨h0, e0⟩ := ih0
    exact ⟨.list v w h0, by rw [Certificate.check, ite_eq_left e0]⟩
  | @variant k n a b s0 _ ih0 =>
    obtain ⟨h0, e0⟩ := ih0
    exact ⟨.variant k n a b h0, by rw [Certificate.check, ite_eq_left ⟨s0, e0⟩]⟩
  | @empty => exact ⟨.empty, rfl⟩
  | @invariant ds t a b _ ih0 =>
    obtain ⟨h0, e0⟩ := ih0
    exact ⟨.invariant ds t a b h0, by rw [Certificate.check, ite_eq_left e0]⟩
  | @covariant ds t u a b _ _ ih0 ih1 =>
    obtain ⟨h0, e0⟩ := ih0; obtain ⟨h1, e1⟩ := ih1
    exact ⟨.covariant ds t u a b h0 h1, by rw [Certificate.check, ite_eq_left ⟨e0, e1⟩]⟩
  | @contravariant ds t u a b _ _ ih0 ih1 =>
    obtain ⟨h0, e0⟩ := ih0; obtain ⟨h1, e1⟩ := ih1
    exact ⟨.contravariant ds t u a b h0 h1, by rw [Certificate.check, ite_eq_left ⟨e0, e1⟩]⟩
  | @methods t u _ ih0 =>
    obtain ⟨h0, e0⟩ := ih0
    exact ⟨.methods t u h0, by rw [Certificate.check, ite_eq_left e0]⟩
  | @elements t u _ ih0 =>
    obtain ⟨h0, e0⟩ := ih0
    exact ⟨.elements t u h0, by rw [Certificate.check, ite_eq_left e0]⟩
  | @bits t u s0 => exact ⟨.bits t u, by rw [Certificate.check, ite_eq_left s0]⟩
  | @signature c i j a b t u s0 s1 _ _ ih0 ih1 =>
    obtain ⟨h0, e0⟩ := ih0; obtain ⟨h1, e1⟩ := ih1
    exact ⟨.signature c i j a b t u h0 h1, by rw [Certificate.check, ite_eq_left ⟨s0, s1, e0, e1⟩]⟩
  | @noParams => exact ⟨.noParams, rfl⟩
  | @nextParam t u a b _ _ ih0 ih1 =>
    obtain ⟨h0, e0⟩ := ih0; obtain ⟨h1, e1⟩ := ih1
    exact ⟨.nextParam t u a b h0 h1, by rw [Certificate.check, ite_eq_left ⟨e0, e1⟩]⟩
  | @ordinary t u s0 s1 _ ih0 =>
    obtain ⟨h0, e0⟩ := ih0
    exact ⟨.ordinary t u h0, by rw [Certificate.check, ite_eq_left ⟨s0, s1, e0⟩]⟩
  | @pointers v w _ ih0 =>
    obtain ⟨h0, e0⟩ := ih0
    exact ⟨.pointers v w h0, by rw [Certificate.check, ite_eq_left e0]⟩
  | @pointerEq v w s0 => exact ⟨.pointerEq v w, by rw [Certificate.check, ite_eq_left s0]⟩
  | @identity t => exact ⟨.identity t, rfl⟩
  | @chain t v u _ _ ih0 ih1 =>
    obtain ⟨h0, e0⟩ := ih0; obtain ⟨h1, e1⟩ := ih1
    exact ⟨.chain t v u h0 h1, by rw [Certificate.check, ite_eq_left ⟨e0, e1⟩]⟩
  | @representation t u s0 => exact ⟨.representation t u, by rw [Certificate.check, ite_eq_left s0]⟩
  | @native32 t u s0 s1 => exact ⟨.native32 t u, by rw [Certificate.check, ite_eq_left ⟨s0, s1⟩]⟩
  | @toNative t u s0 s1 => exact ⟨.toNative t u, by rw [Certificate.check, ite_eq_left ⟨s0, s1⟩]⟩
  | @compatible t u _ ih0 =>
    obtain ⟨h0, e0⟩ := ih0
    exact ⟨.compatible t u h0, by rw [Certificate.check, ite_eq_left e0]⟩
  | @equal t => exact ⟨.equal t, rfl⟩
  | @via t v u _ _ ih0 ih1 =>
    obtain ⟨h0, e0⟩ := ih0; obtain ⟨h1, e1⟩ := ih1
    exact ⟨.via t v u h0 h1, by rw [Certificate.check, ite_eq_left ⟨e0, e1⟩]⟩
  | @assignment t u _ ih0 =>
    obtain ⟨h0, e0⟩ := ih0
    exact ⟨.assignment t u h0, by rw [Certificate.check, ite_eq_left e0]⟩
  | @controlled v w _ ih0 =>
    obtain ⟨h0, e0⟩ := ih0
    exact ⟨.controlled v w h0, by rw [Certificate.check, ite_eq_left e0]⟩
  | @restrict v w _ ih0 =>
    obtain ⟨h0, e0⟩ := ih0
    exact ⟨.restrict v w h0, by rw [Certificate.check, ite_eq_left e0]⟩
  | @boxParent v u s0 => exact ⟨.boxParent v u, by rw [Certificate.check, ite_eq_left s0]⟩
  | @boxInterface v u s0 s1 => exact ⟨.boxInterface v u, by rw [Certificate.check, ite_eq_left ⟨s0, s1⟩]⟩
  | @constraintType n u s0 => exact ⟨.constraintType n u, by rw [Certificate.check, ite_eq_left s0]⟩
  | @nullRef u s0 => exact ⟨.nullRef u, by rw [Certificate.check, ite_eq_left s0]⟩

/-! ## Examples -/

section Examples

/-- A program with only the names the definitions use, for the examples. -/
def bare : Program where
  objectName := 0
  arrayName := 1
  valueName := 2
  enumName := 3
  listName := 4
  extendsAt n _ := if n = 0 then none else some (.named .classType 0 .nil)
  implementsAt _ := []
  variance n := if n = 4 then [.invariant] else []
  constraints n := if n = 0 then [.named .classType 5 .nil] else []

private def i32 : Ty := .integer .w32 false

-- Finding F-030: rule 6, applied once, relates `int32[]` to a general array of rank 1
-- under author 2's reading only.
example : Certificate.check bare Reading.working
    (.arrays .vector (.general 0) i32 i32 (.bits i32 i32)) = none := by decide
example : Certificate.check bare Reading.vectorsInRule6
    (.arrays .vector (.general 0) i32 i32 (.bits i32 i32))
    = some (.sig (.array .vector i32) (.array (.general 0) i32)) := by decide
-- Two general arrays of the same rank are related by rule 6 under both readings.
example : Compatible bare (.array (.general 2) i32) (.array (.general 2) (.integer .w32 true)) :=
  .arrays (by decide) (.bits rfl)

-- Finding F-031: a boxed generic parameter is verifier-assignable-to its constraint by
-- rule 8; the rule author 2 adds to assignable-to would relate them as well.
-- (`Laws.lean` proves that under the working choice they are not assignable-to.)
example : Verifier bare (.boxed (.param 0)) (.named .classType 5 .nil) :=
  .constraintType (by decide)
example : BoxedConstraintRule bare (.boxed (.param 0)) (.named .classType 5 .nil) :=
  ⟨0, rfl, by decide⟩

-- Finding F-033: rule 6 of verifier-assignable-to does not relate a boxed class to
-- its base class; it relates a boxed value type to System.ValueType.
example : directBase bare (.boxed (.named .classType 5 .nil)) = none := by decide
example : Certificate.check bare Reading.working
    (.boxParent (.named .classType 5 .nil) (.named .classType 0 .nil)) = none := by decide
example : Verifier bare (.boxed i32) (.named .classType 2 .nil) := .boxParent rfl

-- Rule 5 of verifier-assignable-to: a managed pointer to unsigned int32 is
-- verifier-assignable-to a controlled-mutability pointer to int32.
example : Verifier bare (.byref (.integer .w32 true)) (.controlled i32) := .restrict (.pointerEq rfl)

-- Finding F-011: under the working choice an unmanaged pointer is assignable-to native
-- int, both having the intermediate type native int.
example : Assignable bare (.unmanaged i32) (.integer .native true) := .representation rfl
example : Certificate.check bare Reading.unmanagedAsOwnType
    (.representation (.unmanaged i32) (.integer .native true)) = none := by decide

-- Finding F-032: under author 2's reading a controlled-mutability pointer to unsigned
-- int32 is assignable-to one to int32 by rule 3; under the working choice the
-- certificate does not check (`Laws.lean` proves that no derivation exists).
example : Holds bare Reading.controlledAsOrdinary
    (.assign (.controlled (.integer .w32 true)) (.controlled i32)) := .representation rfl
example : Certificate.check bare Reading.working
    (.representation (.controlled (.integer .w32 true)) (.controlled i32)) = none := by decide

end Examples

/-! ## Sources -/

/-- What the relations rest on. The augments document amends §I.8.7 and §I.8.7.1: under
"Function Pointer Type Identity" (cited for method-signature compatible-with), "Covariant
Return Types" (cited; the relation it adds is not defined here) and "Ref Fields" (where
the byref constraint is defined, which does not bear on the relations; cited with the
model of types). -/
def relationsStated : List (Stated FindingId) :=
  [ { declarations := [ "Codicil.Types.Compatible", "Codicil.Types.Holds", "Codicil.Types.Fact", "Codicil.Types.rank", "Codicil.Types.Rule6Shapes", "Codicil.Types.rule6Shapes", "Codicil.Types.rule6Shapes_iff" ]
      defines := "compatible-with on signature types, array-element-compatible-with and method-signature compatible-with"
      cites :=
        [ .standard .I [8, 7] "paragraph 3, the list of relations"
        , .standard .I [8, 7, 1] "paragraph 1 and rules 1-9"
        , .standard .I [8, 7, 1] "\"A signature type T is array-element-compatible-with\", rules 1-2, and the notes after them"
        , .standard .I [8, 7, 1] "\"A method signature type T is method-signature compatible-with\", rules 1-4, and the note to rule 1"
        , .standard .I [8, 7] "\"For the purpose of type compatibility\", item iv"
        , .augment "Function Pointer Type Identity" "I.8.7 Assignment compatibility" .I [8, 7]
        , .augment "Covariant Return Types" "I.8.7.1 Assignment compatibility for signature types" .I [8, 7, 1]
        , .standard .I [8, 9, 1] "the paragraph after CLS Rule 16 (vectors)"
        , .standard .II [9, 5] "paragraphs 1-2 (variance)" ]
      findings := [ .vectorsInRule6, .leastRelation, .referenceTypes, .parameterCount
                  , .callingConvention, .explicitReceiver, .voidResult
                  , .signatureDirections ]
      leftOut := some "Covariant-return-compatible-with, which the augments document adds under §I.8.7.1, is not defined: it governs overriding, and none of the three relations uses it (finding F-053 is about its rule 3). Delegate-assignable-to (§II.14.6.1) is not defined among these relations (finding F-052)." }
  , { declarations := [ "Codicil.Types.Location", "Codicil.Types.Managed", "Codicil.Types.managed", "Codicil.Types.managed_iff" ]
      defines := "compatible-with on location types, and pointer-element-compatible-with"
      cites :=
        [ .standard .I [8, 7, 2] "paragraphs 1-3, rules 1-2"
        , .standard .III [1, 8, 1, 2, 2] "paragraph 1 (\"Unlike ordinary managed pointer types\")" ]
      findings := [ .controlledPointers, .methodPointerLocations ] }
  , { declarations := [ "Codicil.Types.Assignable" ]
      defines := "assignable-to"
      cites :=
        [ .standard .I [8, 7] "paragraph 3, the list of relations"
        , .standard .I [8, 7, 3] "paragraph 2 and rules 1-5" ]
      findings := [ .leastRelation, .boxedParamAssignable, .transientDomains ] }
  , { declarations := [ "Codicil.Types.BoxedConstraintRule" ]
      defines := "the rule of assignable-to that the other reading of finding F-031 adds"
      cites :=
        [ .standard .III [1, 8, 1, 1] "\"To accommodate generics\", the bullet on boxed generic parameters" ]
      findings := [ .boxedParamAssignable ] }
  , { declarations := [ "Codicil.Types.Verifier", "Codicil.Types.VerifierIn" ]
      defines := "verifier-assignable-to"
      cites :=
        [ .standard .I [8, 7] "paragraph 2 (\"extended in Partition III, Verification type compatibility, with the verifier-assignable-to relation\")"
        , .standard .III [1, 8, 1, 2, 3] "paragraph 2, rules 1-9, the note after them and the last paragraph"
        , .standard .III [1, 8, 1, 2, 2] "paragraph 1"
        , .standard .I [8, 2, 4] "paragraph 1, sentence 1"
        , .standard .I [8, 9, 10] "paragraph 1" ]
      findings := [ .leastRelation, .pointerElementAssignable, .immediateBaseClass
                  , .constraintVariable, .unconstrainedBoxedParam, .referenceTypes, .boxedForm ] }
  , { declarations := [ "Codicil.Types.certificate_iff", "Codicil.Types.Certificate", "Codicil.Types.Certificate.check", "Codicil.Types.Certificate.sound" ]
      defines := "the checker of derivations of the relations, and its agreement with them"
      cites :=
        [ .standard .I [8, 7, 1] "rules 1-9 and the definitions after them"
        , .standard .I [8, 7, 2] "rules 1-2"
        , .standard .I [8, 7, 3] "rules 1-5"
        , .standard .III [1, 8, 1, 2, 3] "rules 1-9" ]
      leftOut := some "No procedure that decides the relations: the rules of transitivity range over every type, and nothing here bounds the search for the intermediate type. Codicil/Types/Decide.lean has two procedures that search for it; they do not settle every judgment." } ]

end Codicil.Types
