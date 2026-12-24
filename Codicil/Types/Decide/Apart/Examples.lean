import Codicil.Types.Decide.Apart

/-!
# Examples of the tests that say "no"

For each of the three tests that `verifier` asks: pairs that it settles and that the two searches leave
`undecided` by themselves (`decideWithout`). For each of the three that only `verifierMore` asks: pairs that it
settles and that `verifier` leaves `undecided`. Then pairs that stay `undecided` after all six. The programs are
small and made for the purpose.

Lean's kernel checks each example by evaluation. What each says of an answer at every fuel is proved from the
evaluation. An example shows what the procedures compute, not that the relations read the
standard correctly.
-/

namespace Codicil.Types.Decide.Apart.Examples

private def cls (n : Nat) : Ty := .named .classType n .nil
private def iface (n : Nat) (a : Args) : Ty := .named .iface n a
private def one (t : Ty) : Args := .cons t .nil
private def i32 : Ty := .integer .w32 false
private def u32 : Ty := .integer .w32 true
private def i64 : Ty := .integer .w64 false
private def vec (t : Ty) : Ty := .array .vector t
private def grid (t : Ty) : Ty := .array (.general 1) t

/-- Class 5 extends class 6. Every other class extends System.Object (0). Class 7 implements the interface
`20<int32>`, whose parameter is invariant, and class 8 the interface `21<class 7>`, whose parameter is
covariant. The generic parameter 0 is constrained to class 7. -/
def small : Program where
  objectName := 0
  arrayName := 1
  valueName := 2
  enumName := 3
  listName := 4
  extendsAt n _ := if n = 0 then none else if n = 5 then some (cls 6) else some (cls 0)
  implementsAt t :=
    if t = cls 7 then [iface 20 (one i32)] else if t = cls 8 then [iface 21 (one (cls 7))] else []
  variance n := if n = 4 ∨ n = 20 then [.invariant] else if n = 21 then [.covariant] else []
  constraints n := if n = 0 then [cls 7] else []

/-- The program meets the conditions. -/
theorem small_rows : Rows small where
  named :=
    { base := by
        intro n a u h
        simp only [small] at h
        repeat' split at h
        all_goals cases h <;> rfl
      iface := by
        intro t u h
        simp only [small] at h
        repeat' split at h
        all_goals simp_all [iface, refNamed]
      constr := by
        intro n u h
        simp only [small] at h
        split at h <;> simp_all [cls, isArray] }
  ifaces := by
    intro t u h
    simp only [small] at h
    repeat' split at h
    all_goals simp_all [iface, isIface]

/-! ## What an example says -/

section
variable {p : Program} {test : Ty → Ty → Bool} {fuel : Nat} {t u : Ty}

/-- Where the search from the goal does not know and the test does not refute, a pair that is not related is
left `undecided`: the search of a universe has no way to say "no" for this relation. -/
theorem left_undecided
    (h : Local.answer p .working (.ver (verificationIn .working t) (verificationIn .working u)) = none)
    (ht : test (verificationIn .working t) (verificationIn .working u) = false)
    (no : ¬ Verifier p t u) : verifierWith test p fuel t u = .undecided := by
  unfold verifierWith
  simp only [h, ht, Bool.false_eq_true, ite_false]
  split
  · exact absurd (Universe.judge_sound (by assumption)) no
  · simp [flatChecked]
  · rfl
  · rfl

/-- The answer of the two searches without a test: that of `verifier` before it asked the tests. -/
def searches (p : Program) (fuel : Nat) (t u : Ty) : Outcome :=
  decideWithout p .working fuel (.ver (verificationIn .working t) (verificationIn .working u))

/-- It is the procedure with a test that never refutes. -/
theorem searches_eq : searches p fuel t u = verifierWith (fun _ _ => false) p fuel t u := by
  unfold searches decideWithout verifierWith
  simp only [Bool.false_eq_true, ite_false]
  rfl

end

/-- The two searches leave the pair `undecided` at every fuel, and `verifier` says that it is not related: a
test shows it. -/
def Settled (t u : Ty) : Prop :=
  (∀ fuel, searches small fuel t u = .undecided) ∧ verifier small 8 t u = .doesNotHold

/-- The pair is left `undecided` by `verifier` at every fuel, and by `verifierApart`, and `verifierMore` says
that it is not related. -/
def SettledMore (t u : Ty) : Prop :=
  (∀ fuel, verifier small fuel t u = .undecided) ∧ verifierApart small 8 t u = .undecided ∧
    verifierMore small 8 t u = .doesNotHold

/-- The search from the goal does not know. -/
def unknown (t u : Ty) : Bool :=
  Local.answer small .working (.ver (verificationIn .working t) (verificationIn .working u)) == none

theorem settled {t u : Ty} (h : unknown t u = true) (a : verifier small 8 t u = .doesNotHold) :
    Settled t u :=
  ⟨fun _ => searches_eq.trans (left_undecided (beq_iff_eq.1 h) rfl (verifier_doesNotHold a)), a⟩

/-- A check that none of the three tests that `verifier` asks refutes the pair, at any fuel. The first type, or
one `above` it, may not stand in a list of `list_not`; and the other two tests, which use no fuel, do not
refute the pair. -/
def noTest (t u : Ty) : Bool :=
  !(t :: above small t).all (fixed small) && !(inert t && Universe.key .working t != Universe.key .working u) &&
    !(isPointer t && !pointerRelated t u)

theorem refutes_never {t u : Ty} (h : noTest t u = true) (fuel : Nat) : refutes small fuel t u = false := by
  simp only [noTest, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact refutesIn_of_not_fixed h.1.1 h.1.2 (by simpa using h.2) fuel

theorem settledMore {t u : Ty} (h : unknown t u = true)
    (n : noTest (verificationIn .working t) (verificationIn .working u) = true)
    (a : verifierMore small 8 t u = .doesNotHold) : SettledMore t u :=
  have no := verifierMore_doesNotHold small_rows a
  have left := fun fuel => (verifierApart_eq (fuel := fuel)).symm.trans
    (left_undecided (test := refutes small fuel) (beq_iff_eq.1 h) (refutes_never n fuel) no)
  ⟨left, verifierApart_eq.trans (left 8), a⟩

/-! ## The tests that need nothing of the program -/

-- `inert_not`: a numeric type to another, and to a class; a value type to a numeric type; a generic
-- parameter to System.Object.
example : Settled i32 i64 := settled (by decide) (by decide)
example : Settled i32 (cls 6) := settled (by decide) (by decide)
example : Settled (.named .value 30 .nil) i32 := settled (by decide) (by decide)
example : Settled (.param 0) (cls 0) := settled (by decide) (by decide)

-- `list_not`: a class to the null type; a class to one that is not among its base classes, where its
-- chain has more than one step; a class that implements a generic interface whose parameter is invariant;
-- and a boxed type.
example : Settled (cls 6) .null := settled (by decide) (by decide)
example : Settled (cls 5) (cls 7) := settled (by decide) (by decide)
example : Settled (cls 7) (cls 6) := settled (by decide) (by decide)
example : Settled (cls 7) (iface 20 (one i64)) := settled (by decide) (by decide)
example : Settled (.boxed i32) (cls 6) := settled (by decide) (by decide)
example : Settled (.boxed (.param 0)) (cls 6) := settled (by decide) (by decide)

-- `pointer_not`: a managed pointer to one that points to another type, of either kind; to a class; and a
-- controlled-mutability pointer to an ordinary one, and to one that points to another type.
example : Settled (.byref i32) (.byref i64) := settled (by decide) (by decide)
example : Settled (.byref i32) (.controlled i64) := settled (by decide) (by decide)
example : Settled (.byref i32) (cls 6) := settled (by decide) (by decide)
example : Settled (.controlled i32) (.byref i32) := settled (by decide) (by decide)
example : Settled (.controlled i32) (.controlled i64) := settled (by decide) (by decide)

/-- So an int32 is not verifier-assignable-to an int64, by the theorem and the evaluation. -/
example : ¬ Verifier small i32 i64 := verifier_doesNotHold (fuel := 8) (by decide)

/-! ## The tests that need the conditions on the program -/

-- `chain_not`: a class that implements an interface with variance to another class; an array to a class
-- and to the null type.
example : SettledMore (cls 8) (cls 6) := settledMore (by decide) (by decide) (by decide)
example : SettledMore (cls 8) .null := settledMore (by decide) (by decide) (by decide)
example : SettledMore (vec i32) (cls 6) := settledMore (by decide) (by decide) (by decide)
example : SettledMore (grid i32) .null := settledMore (by decide) (by decide) (by decide)

-- `null_not`: the null type to an int32, to a managed pointer and to a boxed type.
example : SettledMore .null i32 := settledMore (by decide) (by decide) (by decide)
example : SettledMore .null (.byref i32) := settledMore (by decide) (by decide) (by decide)
example : SettledMore .null (.boxed i32) := settledMore (by decide) (by decide) (by decide)

-- `array_iff`: arrays whose element types are not compatible, down through arrays of arrays; arrays of
-- different shapes; and a class that implements an interface with variance to an array.
example : SettledMore (vec (cls 6)) (vec (cls 7)) := settledMore (by decide) (by decide) (by decide)
example : SettledMore (vec i32) (vec i64) := settledMore (by decide) (by decide) (by decide)
example : SettledMore (vec (vec i32)) (vec (vec i64)) := settledMore (by decide) (by decide) (by decide)
example : SettledMore (grid i32) (grid i64) := settledMore (by decide) (by decide) (by decide)
example : SettledMore (grid i32) (.array (.general 2) i32) := settledMore (by decide) (by decide) (by decide)
example : SettledMore (cls 8) (vec i32) := settledMore (by decide) (by decide) (by decide)

/-- So a vector of int32 is not verifier-assignable-to a vector of int64, in this program, which meets the
conditions. -/
example : ¬ Verifier small (vec i32) (vec i64) :=
  verifierMore_doesNotHold small_rows (fuel := 8) (by decide)

-- What holds is still found: vectors of int32 and of unsigned int32, a class and its base class, a managed
-- pointer and a controlled-mutability one, a boxed parameter and its constraint.
example : verifierMore small 8 (vec i32) (vec u32) = .holds := by decide
example : verifierMore small 8 (cls 5) (cls 0) = .holds := by decide
example : verifierMore small 8 (.byref i32) (.controlled i32) = .holds := by decide
example : verifierMore small 8 (.boxed (.param 0)) (cls 7) = .holds := by decide

/-! ## Pairs that stay undecided

No search finds that any of these is related, and nothing here proves that none is. The program has fewer
types, since the search of a universe is evaluated too. -/

/-- Class 8 implements the interface `21<System.Object>`, whose parameter is covariant. -/
def smaller : Program :=
  { bare with
    implementsAt := fun t => if t = cls 8 then [iface 21 (one (cls 0))] else []
    variance := fun n => if n = 4 then [.invariant] else if n = 21 then [.covariant] else [] }

/-- The pair is left `undecided` by `verifier`, by `verifierApart`, which is the same, and by `verifierMore`. -/
def Left (t u : Ty) : Prop :=
  verifier smaller 6 t u = .undecided ∧ verifierApart smaller 6 t u = .undecided ∧
    verifierMore smaller 6 t u = .undecided

instance (t u : Ty) : Decidable (Left t u) := by unfold Left; infer_instance

-- Two instances of an interface whose parameter is covariant, where the argument of the one is not
-- compatible with that of the other.
example : Left (iface 21 (one (cls 0))) (iface 21 (one i32)) := by decide +kernel
-- A class that implements such an interface, and an interface that it does not implement.
example : Left (cls 8) (iface 22 .nil) := by decide +kernel
-- An array and an interface. The array is a general one: the search of the universe of a vector, which has
-- the instances of `IList`, takes too long to evaluate here.
example : Left (grid i32) (iface 22 .nil) := by decide +kernel

/-! ## Why `verifierMore` needs the conditions

Where class 5 extends an int32 (`Needed.null_not_needs_base`), the null type is verifier-assignable-to an
int32. `verifier`, which is `verifierApart`, does not deny it. The answer of `verifierMore` is `doesNotHold`, and it is wrong. -/

example : Verifier (Needed.extending i32) .null i32 ∧
    verifierApart (Needed.extending i32) 8 .null i32 = .undecided ∧
    verifierMore (Needed.extending i32) 8 .null i32 = .doesNotHold :=
  ⟨Needed.null_not_needs_base.2, by decide, by decide⟩

end Codicil.Types.Decide.Apart.Examples
