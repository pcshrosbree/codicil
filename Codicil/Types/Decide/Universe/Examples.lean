import Codicil.Types.Decide.Universe.Counterexamples

/-!
# Examples of the search of a universe

Drafted by author 1.

The procedure's answers on small cases, each checked by Lean's kernel by evaluation
(`decide`). They show that the procedure computes and what its answers look like. They
are not evidence that it agrees with the relations: for that see
`Universe/Agreement.lean`.

The fuel is 20 throughout unless an example is about the fuel.

1. The cases that `Codicil/Types/Relations.lean` gives as examples.
2. The cases that `Codicil/Types/Laws.lean` proves.
3. One case for each rule of each relation, in the order of `Holds`.
4. Each of the four answers.
-/

namespace Codicil.Types.Decide.Universe.Examples

open Codicil Codicil.Types Codicil.Types.Decide.Universe

private def i32 : Ty := .integer .w32 false
private def u32 : Ty := .integer .w32 true
private def nat : Ty := .integer .native false
private def unat : Ty := .integer .native true

/-! ## 1. The examples of `Relations.lean` (program `bare`) -/

-- Finding F-030: under the working choice no derivation relates `int32[]` to a general
-- array of rank 1; under author 2's reading rule 6 does.
example : judge bare Reading.working 20 (.sig (.array .vector i32) (.array (.general 0) i32))
    = .noDerivation := by decide
example : judge bare Reading.vectorsInRule6 20 (.sig (.array .vector i32) (.array (.general 0) i32))
    = .holds := by decide
-- Two general arrays of the same rank, by rule 6 and rule 2 of array-element-compatible-with.
example : compatibleQ bare 20 (.array (.general 2) i32) (.array (.general 2) u32) = .holds := by decide

-- Finding F-031: a boxed generic parameter is verifier-assignable-to its constraint.
example : verifierQ bare 20 (.boxed (.param 0)) (.named .classType 5 .nil) = .holds := by decide

-- Finding F-033: a boxed class has no base class; a boxed int32 has System.ValueType.
example : judge bare Reading.working 20
    (.ver (.boxed (.named .classType 5 .nil)) (.named .classType 0 .nil)) = .noDerivation := by decide
example : verifierQ bare 20 (.boxed i32) (.named .classType 2 .nil) = .holds := by decide

-- Rule 5 of verifier-assignable-to.
example : verifierQ bare 20 (.byref u32) (.controlled i32) = .holds := by decide

-- Finding F-011: an unmanaged pointer is assignable-to native unsigned int under the
-- working choice, and not under the reading that keeps it apart.
example : assignableQ bare 20 (.unmanaged i32) unat = .holds := by decide
example : judge bare Reading.unmanagedAsOwnType 20 (.assign (.unmanaged i32) unat)
    = .noDerivation := by decide

-- Finding F-032: controlled-mutability pointers to unsigned int32 and to int32.
example : judge bare Reading.controlledAsOrdinary 20 (.assign (.controlled u32) (.controlled i32))
    = .holds := by decide
example : assignableQ bare 20 (.controlled u32) (.controlled i32) = .noDerivation := by decide

/-! ## 2. The results of `Laws.lean` -/

-- `location_refl` and `location_not_refl_controlledAsOrdinary`.
example : locationQ bare 20 (.byref u32) (.byref u32) = .holds := by decide
example : locationQ bare 20 (.controlled i32) (.controlled i32) = .holds := by decide
example : locationQ bare 20 (.named .classType 5 .nil) (.named .classType 5 .nil) = .holds := by decide
example : judge bare Reading.controlledAsOrdinary 20 (.loc (.controlled i32) (.controlled i32))
    = .noDerivation := by decide

-- `int32_native_both`.
example : verifierQ bare 20 i32 nat = .holds := by decide
example : verifierQ bare 20 nat i32 = .holds := by decide

-- `unmanaged_native_both`, under the working choice and the second other reading of F-011.
example : verifierQ bare 20 (.unmanaged i32) nat = .holds := by decide
example : verifierQ bare 20 nat (.unmanaged i32) = .holds := by decide
example : verifierQ bare 20 (.unmanaged i32) (.unmanaged .f64) = .holds := by decide
example : verifierInQ bare Reading.unmanagedNativeAtIntermediate 20 (.unmanaged i32) nat = .holds := by
  decide
example : verifierInQ bare Reading.unmanagedNativeAtIntermediate 20 nat (.unmanaged i32) = .holds := by
  decide
example : verifierInQ bare Reading.unmanagedNativeAtIntermediate 20 (.unmanaged i32)
    (.unmanaged .f64) = .holds := by decide

-- `typedref_no_boxed_form`: a boxed typed reference has no base class.
example : verifierQ bare 20 (.boxed .typedref) (.named .classType 2 .nil) = .noDerivation := by decide

-- `vector_not_compatible_general`.
example : compatibleQ bare 20 (.array .vector i32) (.array (.general 1) i32) = .noDerivation := by
  decide

-- `boxed_param_not_assignable`.
example : assignableQ bare 20 (.boxed (.param 0)) (.named .classType 5 .nil) = .noDerivation := by
  decide

-- `controlled_not_verifier_byref` and `byref_verifier_controlled`.
example : verifierQ bare 20 (.controlled i32) (.byref i32) = .noDerivation := by decide
example : verifierQ bare 20 (.byref i32) (.controlled i32) = .holds := by decide

-- `Siblings`: `incomparable`, `common` and `upper`.
example : verifierQ Siblings.program 20 Siblings.left Siblings.right = .noDerivation := by decide
example : verifierQ Siblings.program 20 Siblings.right Siblings.left = .noDerivation := by decide
example : verifierQ Siblings.program 20 Siblings.root Siblings.shared = .noDerivation := by decide
example : verifierQ Siblings.program 20 Siblings.left Siblings.shared = .holds := by decide
example : verifierQ Siblings.program 20 Siblings.right Siblings.shared = .holds := by decide
example : verifierQ Siblings.program 20 Siblings.left Siblings.root = .holds := by decide
example : verifierQ Siblings.program 20 Siblings.right Siblings.root = .holds := by decide

-- `Interfaces`: `i0_least` (the upper bounds) and `incomparable`.
example : verifierQ Interfaces.program 20 Interfaces.i1 Interfaces.i0 = .holds := by decide
example : verifierQ Interfaces.program 20 Interfaces.i2 Interfaces.i0 = .holds := by decide
example : verifierQ Interfaces.program 20 Interfaces.i0 Interfaces.root = .holds := by decide
example : verifierQ Interfaces.program 20 Interfaces.i2 Interfaces.i1 = .noDerivation := by decide
example : verifierQ Interfaces.program 20 Interfaces.i1 Interfaces.i2 = .noDerivation := by decide

-- `Vectors`: `bUpper` and `arrUpper`.
example : verifierQ Vectors.program 20 (.array .vector Vectors.c1) (.array .vector Vectors.b)
    = .holds := by decide
example : verifierQ Vectors.program 20 (.array .vector Vectors.c2) (.array .vector Vectors.b)
    = .holds := by decide
example : verifierQ Vectors.program 20 (.array .vector Vectors.c1) Vectors.arr = .holds := by decide
example : verifierQ Vectors.program 20 (.array .vector Vectors.c2) Vectors.arr = .holds := by decide

/-! ## 3. One case for each rule -/

namespace Demo

def object : Ty := .named .classType 0 .nil
def valueType : Ty := .named .classType 2 .nil
def b : Ty := .named .classType 5 .nil
def c : Ty := .named .classType 6 .nil
def i : Ty := .named .iface 7 .nil
/-- A covariant interface `E<+T>`. -/
def e (t : Ty) : Ty := .named .iface 8 (.cons t .nil)
/-- A contravariant delegate type `A<-T>`. -/
def a (t : Ty) : Ty := .named .delegate 9 (.cons t .nil)
def s : Ty := .named .value 10 .nil
/-- An interface `F<T, +U>`, invariant in its first parameter. -/
def ff (t u : Ty) : Ty := .named .iface 12 (.cons t (.cons u .nil))

/-- System.Object (0), System.Array (1), System.ValueType (2), System.Enum (3), IList (4,
invariant); `B` (5) extends System.Object and implements `I` (7); `C` (6) extends `B`;
`E<+T>` (8); `A<-T>` (9) extends a class 11; a value type `S` (10) that implements `I`;
`F<T, +U>` (12); the generic parameter 0 is constrained to `I`. -/
def program : Program where
  objectName := 0
  arrayName := 1
  valueName := 2
  enumName := 3
  listName := 4
  extendsAt n _ := match n with
    | 0 => none
    | 3 => some valueType
    | 6 => some b
    | 9 => some (.named .classType 11 .nil)
    | _ => some object
  implementsAt t := match t with
    | .named .classType 5 _ => [i]
    | .named .value 10 _ => [i]
    | _ => []
  variance n := match n with
    | 4 => [.invariant]
    | 8 => [.covariant]
    | 9 => [.contravariant]
    | 12 => [.invariant, .covariant]
    | _ => []
  constraints n := if n = 0 then [i] else []

def key : ConventionKey := { managed := true, genericArity := 0, varargAfter := none }
/-- A static method taking one parameter. -/
def m (t r : Ty) : Ty := .method key .staticMethod (.cons t .nil) r

end Demo

open Demo

-- Compatible-with (§I.8.7.1).
-- Rule 1.
example : compatibleQ program 20 c c = .holds := by decide
-- Rule 2: `C` to System.Object, through `B`.
example : compatibleQ program 20 c object = .holds := by decide
-- Rule 3.
example : compatibleQ program 20 c b = .holds := by decide
example : compatibleQ program 20 b c = .noDerivation := by decide
-- Rule 4.
example : compatibleQ program 20 b i = .holds := by decide
example : compatibleQ program 20 object i = .noDerivation := by decide
-- Rule 5.
example : compatibleQ bare 20 (.array .vector i32) (.array .vector u32) = .holds := by decide
-- Rule 6.
example : compatibleQ bare 20 (.array (.general 1) i32) (.array (.general 1) u32) = .holds := by decide
example : compatibleQ bare 20 (.array (.general 1) i32) (.array (.general 2) i32) = .noDerivation := by
  decide
-- Rule 7: `int32[]` to `IList<unsigned int32>`.
example : compatibleQ bare 20 (.array .vector i32) (.named .iface 4 (.cons u32 .nil)) = .holds := by
  decide
-- Rule 8, when no parameter is left: two empty lists of arguments.
example : judge program Reading.working 20 (.args [] .nil .nil) = .holds := by decide
-- Rule 8 a.: an invariant parameter must be identical.
example : compatibleQ program 20 (ff c c) (ff c b) = .holds := by decide
example : compatibleQ program 20 (ff c c) (ff b c) = .noDerivation := by decide
-- Rule 8 b.: covariance.
example : compatibleQ program 20 (e c) (e b) = .holds := by decide
example : compatibleQ program 20 (e b) (e c) = .noDerivation := by decide
-- Rule 8 c.: contravariance.
example : compatibleQ program 20 (a b) (a c) = .holds := by decide
example : compatibleQ program 20 (a c) (a b) = .noDerivation := by decide
-- Rule 9: method signatures (rules 3 and 4 as printed, finding F-051).
example : compatibleQ program 20 (m c b) (m b c) = .holds := by decide
example : compatibleQ program 20 (m b c) (m c b) = .noDerivation := by decide

-- Array-element-compatible-with (§I.8.7.1).
-- Rule 1.
example : judge program Reading.working 20 (.elem c b) = .holds := by decide
-- Rule 2: the same reduced type.
example : judge program Reading.working 20 (.elem i32 (.enumeration 13 .w32 true)) = .holds := by
  decide
example : judge program Reading.working 20 (.elem i32 nat) = .noDerivation := by decide

-- Method-signature compatible-with (§I.8.7.1), and its rule 3 on the parameters.
example : judge program Reading.working 20 (.method (m c b) (m b c)) = .holds := by decide
example : judge program Reading.working 20 (.params (.cons c .nil) (.cons b .nil)) = .holds := by
  decide
example : judge program Reading.working 20 (.params (.cons c .nil) .nil) = .noDerivation := by
  decide

-- Compatible-with on location types (§I.8.7.2).
-- Rule 1.
example : locationQ program 20 c b = .holds := by decide
-- Rule 2, and pointer-element-compatible-with.
example : locationQ program 20 (.byref u32) (.byref i32) = .holds := by decide
example : locationQ program 20 (.byref c) (.byref b) = .noDerivation := by decide
example : judge program Reading.working 20 (.pointer (.byref .boolean) (.byref (.integer .w8 true)))
    = .holds := by decide

-- Assignable-to (§I.8.7.3).
-- Rule 1.
example : assignableQ program 20 s s = .holds := by decide
-- Rule 2: a class to unsigned int32 through int32, in a program in which every class extends
-- int32. The step to int32 is by rule 5 and the step from it by rule 3, and no one rule makes
-- both. `Program` allows such a base class; no declaration gives one.
def oddBase : Program := { bare with extendsAt := fun _ _ => some i32 }
example : assignableQ oddBase 20 b u32 = .holds := by decide
-- Rule 3: the same intermediate type.
example : assignableQ program 20 (.integer .w8 false) u32 = .holds := by decide
example : assignableQ program 20 .f32 .f64 = .holds := by decide
-- Rule 4, both ways.
example : assignableQ program 20 nat u32 = .holds := by decide
example : assignableQ program 20 (.integer .w16 true) unat = .holds := by decide
example : assignableQ program 20 (.integer .w64 false) nat = .noDerivation := by decide
-- Rule 5.
example : assignableQ program 20 (e c) (e b) = .holds := by decide

-- Verifier-assignable-to (§III.1.8.1.2.3).
-- Rule 1.
example : verifierQ program 20 .null .null = .holds := by decide
-- Rule 2: a boxed `S` to System.Object, through System.ValueType.
example : verifierQ program 20 (.boxed s) object = .holds := by decide
-- Rule 3.
example : verifierQ program 20 c b = .holds := by decide
-- Rule 4.
example : verifierQ program 20 (.controlled .boolean) (.controlled (.integer .w8 false)) = .holds := by
  decide
-- Rule 5.
example : verifierQ program 20 (.byref .character) (.controlled (.integer .w16 false)) = .holds := by
  decide
-- Rule 6.
example : verifierQ program 20 (.boxed s) Demo.valueType = .holds := by decide
example : verifierQ program 20 (.boxed (.enumeration 13 .w32 false)) (.named .classType 3 .nil)
    = .holds := by decide
-- Rule 7.
example : verifierQ program 20 (.boxed s) i = .holds := by decide
-- Rule 8.
example : verifierQ program 20 (.boxed (.param 0)) i = .holds := by decide
example : verifierQ program 20 (.boxed (.param 1)) i = .noDerivation := by decide
-- Rule 9.
example : verifierQ program 20 .null (a c) = .holds := by decide
example : verifierQ program 20 .null (.boxed s) = .noDerivation := by decide

/-! ## 4. The four answers -/

-- `outOfFuel`: the derivation of `C` to System.Object is deeper than the fuel allows.
example : judge program Reading.working 3 (.ver c object) = .outOfFuel := by decide
-- `noUniverse`: the endless chain of base classes (`Universe/Counterexamples.lean`).
example : judge Endless.program Reading.working 20 Endless.judgment = .noUniverse := by decide
-- `holds` and `noDerivation`, above.

end Codicil.Types.Decide.Universe.Examples
