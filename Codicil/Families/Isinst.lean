import Codicil.Families.Objects

/-!
# isinst — test if an object is an instance of a class or interface (§III.4.6)

The rule asks that `typeTok` name a type that an object can be an instance of, and that the value
on the stack be an object reference or null. It pushes the boxed form of the type, which for a
reference type is the type itself. The type of the value is not compared with that of the token:
the test is made when the program runs.

The conditions on the operand alone stand above the lookup of the token, and are stated for the
item on the stack, if there is one: they are reported even where the token names nothing.
-/

namespace Codicil.Isinst

open Codicil Codicil.Types Codicil.Objects

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## Clauses -/

inductive Clause where
  | token | initialized | object | type | target | stack | result
  deriving DecidableEq, Repr

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo Cited
  | .token =>
    { kind := requires invalid
      text := "typeTok is a typeref, typedef or typespec token"
      sources :=
        .text (std .III [4, 6] "Correctness (\"Correct CIL ensures that typeTok is a valid typeref or typedef or typespec token\")")
          :: typeTokenSources }
  | .type =>
    { kind := requires invalid
      text := "typeTok names a type"
      sources := [ .text (std .III [4, 6] "Correctness") ]
      leftOut := some tokenLeftOut }
  | .target =>
    { kind := requires invalid
      text := "the type is one that an object can be an instance of: a value type that has a boxed \
        form, a reference type, or a generic parameter"
      sources :=
        [ .text (std .III [4, 6] "Description, paragraph 1, sentences 2-3")
        , .text (std .I [8, 2, 4] "the list of boxable types, and the sentence after it")
        , .finding (.own .isinstTarget)
        , .finding (.types .referenceTypes)
        , .finding (.types .boxedForm) ] }
  | .stack =>
    { kind := requires invalid
      text := "the stack holds a value, obj"
      sources := .text (std .III [4, 6] "Stack Transition") :: stackSources }
  | .initialized =>
    { kind := requires unverifiable
      text := "obj is not an uninitialized this"
      sources := initializedSources
      leftOut := some Numeric.marksLeftOut }
  | .object =>
    { kind := requires invalid
      text := "obj is an object reference or null"
      sources :=
        [ .text (std .III [4, 6] "Correctness (\"and that obj is always either null or an object reference\")")
        , .text (std .III [4, 6] "Description, paragraph 2, sentence 1 (\"obj (type O)\")") ]
        ++ referenceSources }
  | .result =>
    { kind := defines
      text := "obj is popped, and control falls through. Pushed is boxed typeTok for a value type or \
        a generic parameter, boxed T for Nullable<T>, and typeTok itself for a reference type"
      sources :=
        [ .text (std .III [4, 6] "Stack Transition")
        , .text (std .III [4, 6] "Description, paragraph 1, sentences 2-3")
        , .text (std .III [4, 6] "Verifiability (\"Verification tracks the type of result as typeTok.\")")
        , .text LoadsStores.fallsThrough
        , .finding (.own .isinstResult) ]
      leftOut := some "The test itself, which compares \"the actual type (not the verifier tracked \
        type) of obj\" with typeTok, and that the result is null where it fails. The section states \
        that test with verifier-assignable-to, and §I.8.7 names isinst among the uses of \
        compatible-with; neither changes what verification tracks." }

instance : Clauses Clause Cited where
  info := Clause.info
  all := [.token, .initialized, .object, .type, .target, .stack, .result]

/-! ## The rule -/

def shape : Shape Clause :=
  .test .token <|
  .test .initialized <|
  .test .object <|
  .bind .type <|
  .test .target <|
  .bind .stack <|
  .done .result

/-- `nullable t`: `some a` where `t` is `System.Nullable<a>`; `kind`: the kind of the token;
`typeTok`: the type it names; `topIsUninitThis`: the value is an uninitialized `this`; `s`: the
state before the instruction. -/
def rule (nullable : Ty → Option Ty) (kind : TokenKind) (typeTok : Option Ty)
    (topIsUninitThis : Bool) (s : State Ty) : Rule Clause (Succ Ty) shape :=
  .test Clause.token (kind.isType = true) <|
  .test Clause.initialized (s.stack.head?.isSome = true → topIsUninitThis = false) <|
  .test Clause.object (∀ obj ∈ s.stack.head?, Numeric.kindOf obj = some .object) <|
  .bind Clause.type typeTok fun t =>
  .test Clause.target (boxable t = true) <|
  .bind Clause.stack (top1 s.stack) fun (_, rest) =>
  .done Clause.result (.fallThrough (s.withStack (boxedForm nullable t :: rest)))

def family : Family Clause where
  name := "isinst"
  forms := ["isinst typeTok"]
  parameters := "the type token typeTok"
  describedIn := std .III [4, 6] "whole section"
  shape := shape
  authorship := .blind

/-! ## Checks on the form -/

theorem eachClauseOnce : family.eachClauseOnce = true := by decide
theorem noStrayClause : family.noStrayClause = true := by decide
theorem sourced : family.sourced = true := by decide
theorem wellKinded : shape.wellKinded = true := by decide
theorem findingsCited :
    family.findingsCited
      ([ .own .isinstTarget, .own .isinstResult, .own .uninitThis, .types .referenceTypes
       , .types .boxedForm, .numeric .genericOperand ]) = true := by decide

/-- No validity clause of this rule needs a verifiability clause. -/
theorem crossVerdict : shape.crossVerdict = [] := by decide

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

/-- isinst `t` of the value `v`, over a null. -/
def run (t v : Ty) (topIsUninitThis : Bool := false) : Result Clause (Succ Ty) :=
  (rule nullable .typeRef (some t) topIsUninitThis ⟨[v, .null]⟩).run

-- A class, whatever the type of the object; a value type and a generic parameter, whose boxed form
-- is pushed (F-148); a nullable type; null.
example : run left root = .ok (.fallThrough ⟨[left, .null]⟩) := by decide
example : run left right = .ok (.fallThrough ⟨[left, .null]⟩) := by decide
example : run int32 root = .ok (.fallThrough ⟨[.boxed int32, .null]⟩) := by decide
example : run (.param 0) root = .ok (.fallThrough ⟨[.boxed (.param 0), .null]⟩) := by decide
example : run (.named .value 8 (.cons int32 .nil)) root
    = .ok (.fallThrough ⟨[.boxed int32, .null]⟩) := by decide
example : run left .null = .ok (.fallThrough ⟨[left, .null]⟩) := by decide
example : run left (.boxed int32) = .ok (.fallThrough ⟨[left, .null]⟩) := by decide

-- A token of another kind, and one that names nothing.
example : (rule nullable .methodDef (some left) false ⟨[root]⟩).run.failed = [.token] := by decide
example : (rule nullable .typeDef none false ⟨[root]⟩).run.failed = [.type] := by decide

-- A bad token and a bad operand are both reported.
example : (rule nullable .typeDef none true ⟨[int32]⟩).run.failed
    = [.initialized, .object, .type] := by decide

-- An accepted isinst rests on the type that it pushes (F-148).
example : (run int32 root).restsOn shape |>.contains (.own .isinstResult) := by decide

-- Types that no object is an instance of (F-147): invalid.
example : (run (.byref int32) root).failed = [.target] := by decide
example : (run .typedref root).failed = [.target] := by decide
example : (run .typedref root).restsOn shape
    = [.own .isinstTarget, .types .referenceTypes, .types .boxedForm] := by decide
-- F-033 is ruled on, by the text (R-002).
example : (Findings.info (Cited.types .boxedForm)).basis = .ruling .text := by decide
example : (run .void root).failed = [.target] := by decide
example : (run ftn root).failed = [.target] := by decide
example : (run ftn root).verdict? = some .invalid := by decide

-- The depth of the stack: none is too few, one is enough.
example : (rule nullable .typeDef (some left) true ⟨[]⟩).run.failed = [.stack] := by decide
example : (rule nullable .typeDef (some left) false ⟨[root]⟩).run = .ok (.fallThrough ⟨[left]⟩) := by
  decide

-- An uninitialized this (F-140).
example : (run left root (topIsUninitThis := true)).failed = [.initialized] := by decide
example : (run left root (topIsUninitThis := true)).verdict? = some .unverifiable := by decide

-- A value that is no object reference: an int32, a managed pointer, a value of a generic parameter
-- (F-129), and the boxed form of a class, which does not exist (R-002).
example : (run left int32).failed = [.object] := by decide
example : (run left int32).verdict? = some .invalid := by decide
example : (run left (.byref left)).failed = [.object] := by decide
example : (run left (.param 0)).failed = [.object] := by decide
example : (run left (.boxed right)).failed = [.object] := by decide

end Examples

end Codicil.Isinst
