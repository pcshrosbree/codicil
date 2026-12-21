import Codicil.Types.Relations

/-!
# The merge of stack states

§III.1.8.1.3, "Merging stack states": "As the verification algorithm simulates all
control flow paths it shall merge the simulated stack state with any existing stack
state at the next CIL instruction in the flow. If there is no existing stack state,
the simulated stack state is stored for future use. Otherwise the merge shall be
computed as follows and stored to replace the existing stack state for the CIL
instruction. If the merge fails, the verification algorithm shall fail."

The merge of two types is written as a relation, `MergeBy`, over two choices the text
leaves open: which types are object types for rule 3 (finding F-029), and what the
closest common supertype is (finding F-028). `Merge` makes the working choices: object
types do not include boxed generic parameters, and the closest common supertype is the
nearest common class on the two chains of base classes. `MergeLeast` takes author 1's
reading of the closest common supertype, a least upper bound under
verifier-assignable-to. "S := T" in the merge is read as verifier-assignable-to,
although the text says it is "the compatibility function defined in §III.1.8.1.2.2";
the library's finding F-008 (`Codicil/Unowned.lean`) records that.

A stack state is a list of slot types, top first, as `Codicil.State` holds it; the
merge of two stack states is slot by slot (`StackMergeBy`). `Store` adds the case of
no stored state.

The base draft is author 2's. The executable merge (`merge`, `stackMerge`, `store`)
takes a test for verifier-assignable-to, because the relations have no procedure that
decides them, and a measure that bounds the chains of base classes. It is written for
the working choices only: finding a least upper bound would need a search that nothing
here bounds.
-/

namespace Codicil.Types

open Codicil

/-! ## Object types -/

/-- An object type, for rule 3 of the merge: "Array types, explicitly defined object
types, and boxed types are object types" (§I.8.9, note); "object types (including
delegates)" (§I.8.9). Interface types and the null type are not. Under the working
choice of finding F-029 a boxed generic parameter is not either, although a generic
parameter has a boxed form (§III.1.8.1.1). A typed reference has no boxed form (finding
F-033, ruled), so its `boxed` is not an object type under either reading of F-029. -/
def ObjectType : Ty → Prop
  | .named k _ _ => k = .classType ∨ k = .delegate
  | .array .. => True
  | .boxed v => BoxableValue v
  | _ => False

def objectType : Ty → Bool
  | .named .classType .. | .named .delegate .. | .array .. => true
  | .boxed v => boxableValue v
  | _ => false

theorem objectType_iff (t : Ty) : ObjectType t ↔ objectType t = true := by
  cases t with
  | named k n a => cases k <;> simp [ObjectType, objectType]
  | boxed v => exact boxableValue_iff v
  | _ => simp [ObjectType, objectType]

/-- Author 1's reading of finding F-029: every boxed type is an object type, the boxed
form of a generic parameter included. §I.8.2.4 says of the boxed form of a value type
that "A boxed type is an object type and a boxed value is an object". -/
def ObjectTypeWithBoxedParams : Ty → Prop
  | .boxed v => HasBoxedForm v
  | t => ObjectType t

def objectTypeWithBoxedParams : Ty → Bool
  | .boxed v => hasBoxedForm v
  | t => objectType t

theorem objectTypeWithBoxedParams_iff (t : Ty) :
    ObjectTypeWithBoxedParams t ↔ objectTypeWithBoxedParams t = true := by
  cases t <;> simp only [ObjectTypeWithBoxedParams, objectTypeWithBoxedParams] <;>
    first | exact hasBoxedForm_iff _ | exact objectType_iff _

/-! ## The closest common supertype -/

/-- `Line p t ts`: `ts` is the chain of base classes from `t` up: `t`, its direct base
class, that one's, and so on, to a type that has none. -/
inductive Line (p : Program) : Ty → List Ty → Prop
  | root {t} : directBase p t = none → Line p t [t]
  | step {t b bs} : directBase p t = some b → Line p b bs → Line p t (t :: bs)

/-- A measure that decreases along every base-class edge: what the executable chain
needs to terminate. In a valid program "The graph of the inherits-relation shall form
a singly rooted tree with System.Object at the base" (§I.8.9.9); the input supplies
the measure. -/
structure Height (p : Program) where
  depth : Ty → Nat
  decreases : ∀ t b, directBase p t = some b → depth b < depth t

variable {p : Program}

/-- The executable chain of base classes. -/
def lineage (h : Height p) (t : Ty) : List Ty :=
  match _e : directBase p t with
  | none => [t]
  | some b => t :: lineage h b
termination_by h.depth t
decreasing_by apply h.decreases; assumption

theorem lineage_ok (h : Height p) (t : Ty) : Line p t (lineage h t) := by
  rw [lineage]
  split
  · exact .root (by assumption)
  · rename_i b e
    exact .step e (lineage_ok h b)
termination_by h.depth t
decreasing_by apply h.decreases; assumption

theorem lineage_iff (h : Height p) (t : Ty) (ts : List Ty) :
    Line p t ts ↔ lineage h t = ts := by
  constructor
  · intro l
    induction l with
    | root e => rw [lineage]; split <;> grind
    | step e _ ih => rw [lineage]; split <;> grind
  · rintro rfl
    exact lineage_ok h t

/-- `FirstCommon ys xs u`: `u` is the first element of `xs` that is in `ys`. -/
inductive FirstCommon (ys : List Ty) : List Ty → Ty → Prop
  | hit {x xs} : x ∈ ys → FirstCommon ys (x :: xs) x
  | skip {x xs u} : x ∉ ys → FirstCommon ys xs u → FirstCommon ys (x :: xs) u

def firstCommon (ys xs : List Ty) : Option Ty := xs.find? (· ∈ ys)

theorem firstCommon_iff (ys xs : List Ty) (u : Ty) :
    FirstCommon ys xs u ↔ firstCommon ys xs = some u := by
  constructor
  · intro f
    induction f with
    | hit e => simp [firstCommon, e]
    | skip e _ ih => simpa [firstCommon, e] using ih
  · induction xs with
    | nil => simp [firstCommon]
    | cons x xs ih =>
      by_cases e : x ∈ ys
      · simp [firstCommon, e]
        rintro rfl
        exact .hit e
      · intro he
        exact .skip e (ih (by simpa [firstCommon, e] using he))

/-- The closest common supertype of `s` and `t`, under the working choice of finding
F-028: the first type on the chain of base classes of `s` that is also on the chain of
`t`. Object types form "a singly rooted tree with System.Object at the base"
(§I.8.9.9), and "Object types form a single inheritance tree; interface types do not"
(§I.8.9.11), so among object types this is the nearest common base class, it exists,
and it is unique. An interface is never the result. -/
def Closest (p : Program) (s t u : Ty) : Prop :=
  ∃ xs ys, Line p s xs ∧ Line p t ys ∧ FirstCommon ys xs u

def closest (h : Height p) (s t : Ty) : Option Ty :=
  firstCommon (lineage h t) (lineage h s)

theorem closest_iff (h : Height p) (s t u : Ty) :
    Closest p s t u ↔ closest h s t = some u := by
  simp [Closest, lineage_iff h, firstCommon_iff, closest]

/-- Author 1's reading of finding F-028: the closest common supertype of `s` and `t` is
a type `u` to which both are verifier-assignable-to, and which is verifier-assignable-to
every other such type. Where there is none, rule 3 gives nothing and the merge fails. -/
def LeastClosest (p : Program) (s t u : Ty) : Prop :=
  Verifier p s u ∧ Verifier p t u ∧ ∀ w, Verifier p s w → Verifier p t w → Verifier p u w

/-! ## The merge of two types -/

/-- "Let T be the type from the slot on the newly computed state and S be the type from
the corresponding slot on the previously stored state. The merged type, U, shall be
computed as follows (recall that S := T is the compatibility function defined in
§III.1.8.1.2.2):
1. if S := T then U=S
2. Otherwise, if T := S then U=T
3. Otherwise, if S and T are both object types, then let V be the closest common
   supertype of S and T then U=V.
4. Otherwise, the merge shall fail." (§III.1.8.1.3, paragraph 2)

`MergeBy p obj closest s t u`: the merge of the stored `s` and the new `t` is `u`, with
`obj` for "object types" and `closest` for "the closest common supertype". Where no
case holds, the merge fails (rule 4). "S := T" is read as: T is verifier-assignable-to S (the
library's finding F-008). -/
def MergeBy (p : Program) (obj : Ty → Prop) (closest : Ty → Ty → Ty → Prop) (s t u : Ty) : Prop :=
  (Verifier p t s ∧ u = s) ∨
  (¬ Verifier p t s ∧ Verifier p s t ∧ u = t) ∨
  (¬ Verifier p t s ∧ ¬ Verifier p s t ∧ obj s ∧ obj t ∧ closest s t u)

/-- The merge of two types under the working choices of findings F-028 and F-029. -/
abbrev Merge (p : Program) : Ty → Ty → Ty → Prop := MergeBy p ObjectType (Closest p)

/-- The merge of two types under author 1's reading of finding F-028. -/
abbrev MergeLeast (p : Program) : Ty → Ty → Ty → Prop := MergeBy p ObjectType (LeastClosest p)

section Executable

variable (h : Height p) (test : Ty → Ty → Bool)

/-- The executable merge of two types, under the working choices, given a test for
verifier-assignable-to. -/
def merge (s t : Ty) : Option Ty :=
  if test t s then some s
  else if test s t then some t
  else if objectType s && objectType t then closest h s t
  else none

variable (ok : ∀ x y, Verifier p x y ↔ test x y = true)

include ok in
theorem merge_iff (s t u : Ty) : Merge p s t u ↔ merge h test s t = some u := by
  simp only [MergeBy, ok, objectType_iff, closest_iff h, merge]
  split <;> simp_all only [Bool.and_eq_true, Option.some.injEq] <;> grind

end Executable

/-! ## The merge of two stack states -/

/-- A stack state: "The stack state specifies the number of slots on the CIL stack at
that point in the code and for each slot a required type that shall be present in that
slot" (§III.1.8.1.1). Top first. -/
abbrev StackState := List Ty

/-- "The merge shall be computed by comparing the number of slots in each stack state.
If they differ, the merge shall fail. If they match, then the overall merge shall be
computed by merging the states slot-by-slot" (§III.1.8.1.3, paragraph 2). -/
inductive StackMergeBy (merge : Ty → Ty → Ty → Prop) : StackState → StackState → StackState → Prop
  | empty : StackMergeBy merge [] [] []
  | slot {s t u ss ts us} : merge s t u → StackMergeBy merge ss ts us →
      StackMergeBy merge (s :: ss) (t :: ts) (u :: us)

/-- The merge of two stack states under the working choices. -/
abbrev StackMerge (p : Program) := StackMergeBy (Merge p)

/-- The merge of two stack states under author 1's reading of finding F-028. -/
abbrev StackMergeLeast (p : Program) := StackMergeBy (MergeLeast p)

section Executable

variable (h : Height p) (test : Ty → Ty → Bool)

def stackMerge : StackState → StackState → Option StackState
  | [], [] => some []
  | s :: ss, t :: ts => do
    let u ← merge h test s t
    let us ← stackMerge ss ts
    return u :: us
  | _, _ => none

variable (ok : ∀ x y, Verifier p x y ↔ test x y = true)

include ok in
theorem stackMerge_iff (ss ts us : StackState) :
    StackMerge p ss ts us ↔ stackMerge h test ss ts = some us := by
  constructor
  · intro m
    induction m with
    | empty => rfl
    | slot e _ ih => simp [stackMerge, (merge_iff h test ok ..).mp e, ih]
  · induction ss generalizing ts us with
    | nil =>
      cases ts <;> simp [stackMerge]
      rintro rfl
      exact .empty
    | cons s ss ih =>
      cases ts with
      | nil => simp [stackMerge]
      | cons t ts =>
        cases e : merge h test s t <;> cases f : stackMerge h test ss ts <;>
          simp [stackMerge, e, f]
        rintro rfl
        exact .slot ((merge_iff h test ok ..).mpr e) (ih _ _ f)

/-- What is stored at an instruction: the new stack state, if none was stored before
("If there is no existing stack state, the simulated stack state is stored for future
use"); otherwise the merge of the stored state and the new one. -/
def Store (p : Program) (old : Option StackState) (new result : StackState) : Prop :=
  match old with
  | none => result = new
  | some ss => StackMerge p ss new result

def store (old : Option StackState) (new : StackState) : Option StackState :=
  match old with
  | none => some new
  | some ss => stackMerge h test ss new

include ok in
theorem store_iff (old : Option StackState) (new result : StackState) :
    Store p old new result ↔ store h test old new = some result := by
  cases old <;> simp [Store, store, stackMerge_iff h test ok, eq_comm]

include ok in
/-- A failed slot, a difference in the number of slots, and the lack of a common base
class all come to the same thing: nothing is stored, and "the verification algorithm
shall fail". -/
theorem failure_iff (old : Option StackState) (new : StackState) :
    (¬ ∃ result, Store p old new result) ↔ store h test old new = none := by
  simp only [store_iff h test ok]
  cases store h test old new <;> simp

end Executable

/-! ## Examples

Checked by Lean's kernel. They show what the definitions compute, not that they read
the standard correctly. -/

section Examples

-- Finding F-029: a boxed generic parameter is an object type under author 1's reading
-- only; a boxed value type is under both; an interface under neither.
example : objectType (.boxed (.param 0)) = false := by decide
example : objectTypeWithBoxedParams (.boxed (.param 0)) = true := by decide
example : objectType (.boxed (.integer .w32 false)) = true := by decide
example : objectTypeWithBoxedParams (.named .iface 7 .nil) = false := by decide
-- Finding F-033: the boxed form of a class is not an object type for the merge.
example : objectType (.boxed (.named .classType 5 .nil)) = false := by decide

end Examples

/-! ## Sources -/

/-- What the merge rests on. Of the sections cited here, the augments document amends
only §I.8.7, under "Function Pointer Type Identity" and "Ref Fields"; neither bears on
the direct base class, which is what the merge reads of that section. -/
def mergeStated : List (Stated FindingId) :=
  [ { declarations := [ "Codicil.Types.ObjectType", "Codicil.Types.objectType", "Codicil.Types.objectType_iff", "Codicil.Types.ObjectTypeWithBoxedParams", "Codicil.Types.objectTypeWithBoxedParams", "Codicil.Types.objectTypeWithBoxedParams_iff" ]
      defines := "whether a type is an object type, for rule 3 of the merge, under each reading"
      cites :=
        [ .standard .III [1, 8, 1, 3] "rule 3"
        , .standard .I [8, 2, 3] "paragraph 6 (\"Exact types of objects are also called object types\")"
        , .standard .I [8, 2, 4] "paragraph 1, sentence 4 (\"A boxed type is an object type and a boxed value is an object\")"
        , .standard .I [8, 9] "the list of explicit type definers, and the note after it"
        , .standard .I [8, 9, 9] "last paragraph (\"Arrays are object types\")"
        , .standard .III [1, 8, 1, 1] "the paragraph \"In the verification semantics\" (boxed generic parameters)" ]
      findings := [ .boxedParamObjectType, .boxedForm ] }
  , { declarations := [ "Codicil.Types.Closest", "Codicil.Types.closest", "Codicil.Types.closest_iff", "Codicil.Types.Line", "Codicil.Types.FirstCommon", "Codicil.Types.firstCommon", "Codicil.Types.firstCommon_iff", "Codicil.Types.Height", "Codicil.Types.lineage", "Codicil.Types.lineage_ok", "Codicil.Types.lineage_iff", "Codicil.Types.LeastClosest" ]
      defines := "the closest common supertype of two types, under each reading"
      cites :=
        [ .standard .III [1, 8, 1, 3] "rule 3 (\"the closest common supertype of S and T\")"
        , .standard .I [8, 9, 9] "paragraph 1 (\"The graph of the inherits-relation shall form a singly rooted tree with System.Object at the base\")"
        , .standard .I [8, 9, 11] "paragraph 1 (\"Object types form a single inheritance tree; interface types do not\")"
        , .standard .I [8, 7] "Definitions, \"The direct base class of a type T\"" ]
      findings := [ .closestSupertype ] }
  , { declarations := [ "Codicil.Types.Merge", "Codicil.Types.MergeBy", "Codicil.Types.MergeLeast", "Codicil.Types.merge", "Codicil.Types.merge_iff" ]
      defines := "the merge of two types, under each reading"
      cites :=
        [ .standard .III [1, 8, 1, 3] "paragraph 2, sentences 4-5 and rules 1-4"
        , .standard .III [1, 8, 1, 2, 3] "last paragraph (\"U := T\" is \"sometimes used to mean T is verifier-assignable-to U\")"
        , .standard .III [1, 8, 1, 2] "paragraph 1, sentence 2" ]
      findings := [ .closestSupertype, .boxedParamObjectType ]
      elsewhere := [8] }
  , { declarations := [ "Codicil.Types.StackMerge", "Codicil.Types.StackState", "Codicil.Types.StackMergeBy", "Codicil.Types.StackMergeLeast", "Codicil.Types.stackMerge", "Codicil.Types.stackMerge_iff", "Codicil.Types.Store", "Codicil.Types.store", "Codicil.Types.store_iff", "Codicil.Types.failure_iff" ]
      defines := "the merge of two stack states, and what is stored where paths meet"
      cites :=
        [ .standard .III [1, 8, 1, 3] "paragraphs 1-2"
        , .standard .III [1, 8, 1, 1] "paragraph 1 (what a stack state specifies), and the paragraph beginning \"Verification simulates\"" ]
      findings := [ .closestSupertype ] } ]

end Codicil.Types
