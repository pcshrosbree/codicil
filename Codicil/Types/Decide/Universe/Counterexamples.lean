import Codicil.Types.Decide.Universe.Agreement

/-!
# The counterexamples to completeness of the search of a universe

Drafted by author 1.

Completeness of `judge` fails for some programs. Three programs show it, each with a
judgment that holds and that the procedure does not answer `holds` at any fuel.

* `Endless`: every class from 10 on extends the next. The universe never closes, and the
  procedure answers `noUniverse` at every fuel. The program breaks §I.8.9.9 ("all object
  types eventually inherit from the type System.Object").
* `Exotic`: a covariant delegate type whose base class depends on its argument in a way
  that no substitution into one declared base class gives. The universe closes, and the
  procedure answers `noDerivation`. The program breaks rule 3 of the direct base class
  (§I.8.7, Definitions).
* `Invalid`: a covariant interface `I<+T>` that inherits `J<T>`, where `J` is invariant.
  The interfaces are obtained by substitution, as §I.8.7 asks, but the declaration is
  not valid by §II.9.7. The universe closes, and the procedure answers `noDerivation`.

In the last two, the derivation goes through an instantiation that the judgment does
not mention and that no rule of the closure produces (`D<X>`, `I<X>`). In `Endless` the
judgment holds by one rule, and the procedure fails because the universe never closes.
-/

namespace Codicil.Types.Decide.Universe

open Codicil Codicil.Types

theorem mem_addNew_right {α : Type} [DecidableEq α] :
    ∀ {acc xs : List α} {x : α}, x ∈ xs → x ∈ addNew acc xs
  | _, [], _, h => by simp at h
  | acc, y :: ys, x, h => by
    simp only [List.mem_cons] at h
    simp only [addNew]
    rcases h with rfl | h
    · split
      · exact mem_addNew_left (by assumption)
      · exact mem_addNew_left (by simp)
    · split
      · exact mem_addNew_right h
      · exact mem_addNew_right h

/-- The name of a named type, and 0 for any other. -/
def nameOf : Ty → Nat
  | .named _ n _ => n
  | _ => 0

theorem nameOf_le_sum : ∀ {U : List Ty} {x : Ty}, x ∈ U → nameOf x ≤ (U.map nameOf).sum
  | [], _, h => by simp at h
  | y :: ys, x, h => by
    simp only [List.mem_cons] at h
    simp only [List.map_cons, List.sum_cons]
    rcases h with rfl | h
    · omega
    · have := nameOf_le_sum h; omega

namespace Endless

def cls (n : Nat) : Ty := .named .classType n .nil

/-- Classes 10, 11, 12, …, each extending the next. -/
def program : Program where
  objectName := 0
  arrayName := 1
  valueName := 2
  enumName := 3
  listName := 4
  extendsAt n _ := if n < 10 then none else some (cls (n + 1))
  implementsAt _ := []
  variance _ := []
  constraints _ := []

def judgment : Fact := .sig (cls 10) (cls 11)

theorem holds (rd : Reading) : Holds program rd judgment :=
  .parent rfl (by simp [directBase, program, cls])

/-- A list closed under `neighbors` that holds class 10 holds every class after it. -/
theorem all_in {rd : Reading} {U : List Ty} (closed : ∀ x ∈ U, ∀ y ∈ neighbors program rd x, y ∈ U)
    (h10 : cls 10 ∈ U) : ∀ k, cls (10 + k) ∈ U
  | 0 => h10
  | k + 1 => by
    have hk := all_in closed h10 k
    have hlt : ¬ (10 + k < 10) := by omega
    have hup : cls (10 + (k + 1)) ∈ ups program (cls (10 + k)) := by
      simp [ups, reference, directBase, program, cls, hlt]; omega
    refine closed _ hk _ ?_
    simp only [neighbors, List.mem_append]
    exact Or.inl (Or.inl (Or.inr hup))

/-- The universe never closes. -/
theorem universe_none (rd : Reading) (n : Nat) : universeOf program rd n judgment = none := by
  simp only [universeOf]
  split
  · rfl
  · rename_i B hB
    exfalso
    have ⟨h1, h2⟩ := closeBy_spec hB
    have h10 : cls 10 ∈ B := h1 _ (mem_addNew_right (by simp [factTypes, judgment]))
    have := all_in h2 h10 ((B.map nameOf).sum)
    have := nameOf_le_sum this
    simp only [nameOf, cls] at this
    omega

/-- **Counterexample to completeness.** The judgment holds, and the procedure answers
`noUniverse` at every fuel, under every reading. -/
theorem judge_never_holds (rd : Reading) :
    Holds program rd judgment ∧ ∀ n, judge program rd n judgment = .noUniverse :=
  ⟨holds rd, fun n => by simp [judge, universe_none rd n]⟩

end Endless

/-- If the universe of a judgment is `U0` at some fuel, and the search in `U0` refutes the
judgment, then `judge` never answers `holds`. -/
theorem never_holds_of {p : Program} {rd : Reading} {f : Fact} {U0 : List Ty} {n0 n1 : Nat}
    (hu : universeOf p rd n0 f = some U0) (hn : judgeIn p rd U0 n1 f = .noDerivation) :
    ∀ n, judge p rd n f ≠ .holds := by
  intro n h
  obtain ⟨U, hU, hj⟩ := judge_eq h (by simp)
  have := universeOf_unique hU hu
  subst this
  exact judgeIn_noDerivation hn (holdsIn_iff_judgeIn.2 ⟨n, hj⟩)

namespace Exotic

def object : Ty := .named .classType 0 .nil
def x : Ty := .named .classType 5 .nil
def c : Ty := .named .classType 6 .nil
def k : Ty := .named .classType 7 .nil
/-- A covariant delegate type `D<+T>`. -/
def d (a : Ty) : Ty := .named .delegate 8 (.cons a .nil)

/-- `C` extends `X`; `D<X>` extends `K`, and every other `D<T>` extends System.Object. -/
def program : Program where
  objectName := 0
  arrayName := 1
  valueName := 2
  enumName := 3
  listName := 4
  extendsAt n a := match n with
    | 0 => none
    | 6 => some x
    | 8 => if a = .cons x .nil then some k else some object
    | _ => some object
  implementsAt _ := []
  variance n := if n = 8 then [.covariant] else if n = 4 then [.invariant] else []
  constraints _ := []

def judgment : Fact := .sig (d c) k

/-- `D<C>` is compatible-with `D<X>` by rule 8, and `D<X>` with `K` by rule 3. -/
theorem holds : Holds program Reading.working judgment :=
  .through (v := d x) (.variant (.inr rfl) (.covariant (.parent rfl rfl) .empty)) (.parent rfl rfl)

theorem universe_is :
    universeOf program Reading.working 10 judgment = some [d c, k, c, object, x] := by
  decide

theorem search_refutes :
    judgeIn program Reading.working [d c, k, c, object, x] 30 judgment = .noDerivation := by
  decide

/-- **Counterexample to completeness.** The judgment holds, and the procedure never
answers `holds`: its universe leaves out `D<X>`. -/
theorem judge_never_holds :
    Holds program Reading.working judgment ∧ ∀ n, judge program Reading.working n judgment ≠ .holds :=
  ⟨holds, never_holds_of universe_is search_refutes⟩

end Exotic

namespace Invalid

def object : Ty := .named .classType 0 .nil
def x : Ty := .named .classType 5 .nil
def c : Ty := .named .classType 6 .nil
/-- A covariant interface `I<+T>`. -/
def i (a : Ty) : Ty := .named .iface 8 (.cons a .nil)
/-- An invariant interface `J<T>`. -/
def j (a : Ty) : Ty := .named .iface 9 (.cons a .nil)

/-- `C` extends `X`; `I<T>` requires `J<T>`, for every `T`: the interfaces are obtained by
substitution. -/
def program : Program where
  objectName := 0
  arrayName := 1
  valueName := 2
  enumName := 3
  listName := 4
  extendsAt n _ := match n with
    | 0 => none
    | 6 => some x
    | _ => some object
  implementsAt t := match t with
    | .named .iface 8 (.cons a .nil) => [j a]
    | _ => []
  variance n := if n = 8 then [.covariant] else if n = 9 || n = 4 then [.invariant] else []
  constraints _ := []

def judgment : Fact := .sig (i c) (j x)

/-- `I<C>` is compatible-with `I<X>` by rule 8, and `I<X>` with `J<X>` by rule 4. -/
theorem holds : Holds program Reading.working judgment :=
  .through (v := i x) (.variant (.inl rfl) (.covariant (.parent rfl rfl) .empty))
    (.implements rfl (by simp [interfaces, program, i, j]))

theorem universe_is :
    universeOf program Reading.working 10 judgment = some [i c, j x, c, object, j c, x] := by
  decide

theorem search_refutes :
    judgeIn program Reading.working [i c, j x, c, object, j c, x] 30 judgment = .noDerivation := by
  decide

/-- **Counterexample to completeness**, in a program whose interfaces are obtained by
substitution but whose variance is not valid by §II.9.7. -/
theorem judge_never_holds :
    Holds program Reading.working judgment ∧ ∀ n, judge program Reading.working n judgment ≠ .holds :=
  ⟨holds, never_holds_of universe_is search_refutes⟩

end Invalid

/-- **Completeness fails**: there are a program, a reading and a
judgment that holds for which the procedure never answers `holds`. -/
theorem judge_not_complete :
    ¬ ∀ (p : Program) (rd : Reading) (f : Fact), Holds p rd f → ∃ n, judge p rd n f = .holds := by
  intro h
  obtain ⟨n, hn⟩ := h _ _ _ Exotic.holds
  exact Exotic.judge_never_holds.2 n hn

end Codicil.Types.Decide.Universe
