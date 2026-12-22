import Codicil.Families.Objects

/-!
# ldsfld — load static field of a class (§III.4.14)

The rule asks that the token name a static field that is not literal, and, for verification, that
the field be accessible. It pushes the intermediate type of the field, and reads nothing from the
stack.
-/

namespace Codicil.Ldsfld

open Codicil Codicil.Types Codicil.Objects

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## Clauses -/

inductive Clause where
  | token | field | static | notLiteral | accessible | result
  deriving DecidableEq, Repr

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo Cited
  | .token =>
    { kind := requires invalid
      text := "field is a fieldref or fielddef token"
      sources :=
        [ .text (std .III [4, 14] "Description, sentence 2 (\"field is a metadata token (a fieldref or fielddef; see Partition II) referring to a static field member.\")")
        , .text (std .III [4, 14] "Correctness") ] }
  | .field =>
    { kind := requires invalid
      text := "field names a field"
      sources :=
        [ .text (std .III [4, 14] "Correctness (\"Correct CIL ensures that field is a valid metadata token referring to a static field member.\")") ]
      leftOut := some tokenLeftOut }
  | .static =>
    { kind := requires invalid
      text := "the field is static"
      sources :=
        [ .text (std .III [4, 14] "Correctness (\"referring to a static field member\")") ] }
  | .notLiteral =>
    { kind := requires invalid
      text := "the field is not literal"
      sources :=
        [ .text (std .II [16, 1, 2] "the paragraph on literal (\"literal fields become part of the metadata, but cannot be accessed by the code.\")")
        , .text (std .I [8, 7] "Definitions, the note after item iv (\"fields so marked cannot be referenced from CIL\")") ] }
  | .accessible =>
    { kind := requires unverifiable
      text := "the field is accessible"
      sources := accessSources
      leftOut := some "What makes a field accessible (§I.8.5.3) is input. The sentence on fields \
        that overlap one another, which ldflda and stfld have, is not in this section." }
  | .result =>
    { kind := defines
      text := "the intermediate type of the field is pushed, and control falls through"
      sources :=
        [ .text (std .III [4, 14] "Stack Transition")
        , .text (std .III [4, 14] "Verifiability (\"Verification tracks the type of the value on the stack as the intermediate type (§I.8.7) of the field type.\")")
        , .text LoadsStores.fallsThrough ]
        ++ pushedFindings.map .finding
      leftOut := some "That reading a static field may run the type initializer of its class." }

instance : Clauses Clause Cited where
  info := Clause.info
  all := [.token, .field, .static, .notLiteral, .accessible, .result]

/-! ## The rule -/

def shape : Shape Clause :=
  .test .token <|
  .bind .field <|
  .test .static <|
  .test .notLiteral <|
  .test .accessible <|
  .done .result

/-- `rd`: the reading of the shared definitions in force; `kind`: the kind of the token; `field`:
the field it names; `s`: the state before the instruction. -/
def rule (rd : Reading) (kind : TokenKind) (field : Option Field) (s : State Ty) :
    Rule Clause (Succ Ty) shape :=
  .test Clause.token (kind.isField = true) <|
  .bind Clause.field field fun f =>
  .test Clause.static (f.isStatic = true) <|
  .test Clause.notLiteral (f.literal = false) <|
  .test Clause.accessible (f.accessible = true) <|
  .done Clause.result (.fallThrough (s.push (intermediateIn rd f.type)))

def family : Family Clause where
  name := "ldsfld"
  forms := ["ldsfld field"]
  parameters := "the field token field"
  describedIn := std .III [4, 14] "whole section"
  shape := shape
  authorship := .blind

/-! ## Checks on the form -/

theorem eachClauseOnce : family.eachClauseOnce = true := by decide
theorem noStrayClause : family.noStrayClause = true := by decide
theorem sourced : family.sourced = true := by decide
theorem wellKinded : shape.wellKinded = true := by decide
theorem findingsCited :
    family.findingsCited
      ([.own .fieldAccess] ++ pushedFindings) = true := by decide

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

/-- A static field of the class `left`, of type int32, with nothing against it. -/
def plain : Field :=
  { owner := left, type := int32, isStatic := true, literal := false, initOnly := false
    overlappedObjectRef := false, accessible := true, overlapsAccessible := true }

/-- ldsfld of the field `f`, on a stack that holds a null. -/
def run (f : Field) : Result Clause (Succ Ty) :=
  (rule .working .fieldRef (some f) ⟨[.null]⟩).run

-- A class, a bool, an int32* and a float32, each by its intermediate type; an init-only field.
example : run { plain with type := left } = .ok (.fallThrough ⟨[left, .null]⟩) := by decide
example : run { plain with type := .boolean } = .ok (.fallThrough ⟨[int32, .null]⟩) := by decide
example : run { plain with type := .unmanaged int32 }
    = .ok (.fallThrough ⟨[nativeInt, .null]⟩) := by decide
example : run { plain with type := .f32 } = .ok (.fallThrough ⟨[.floating, .null]⟩) := by decide
example : run { plain with initOnly := true } = .ok (.fallThrough ⟨[int32, .null]⟩) := by decide

-- The stack may be empty.
example : (rule .working .fieldDef (some plain) ⟨[]⟩).run = .ok (.fallThrough ⟨[int32]⟩) := by decide

-- A token of another kind, and one that names nothing.
example : (rule .working .methodRef (some plain) ⟨[]⟩).run.failed = [.token] := by decide
example : (rule .working .fieldRef none ⟨[]⟩).run.failed = [.field] := by decide

-- An instance field, and a literal field: invalid.
example : (run { plain with isStatic := false }).failed = [.static] := by decide
example : (run { plain with isStatic := false }).verdict? = some .invalid := by decide
example : (run { plain with literal := true }).failed = [.notLiteral] := by decide
example : (run { plain with literal := true }).verdict? = some .invalid := by decide

-- A field that is not accessible (F-155): unverifiable.
example : (run { plain with accessible := false }).failed = [.accessible] := by decide
example : (run { plain with accessible := false }).verdict? = some .unverifiable := by decide
example : (run { plain with accessible := false }).restsOn shape = [.own .fieldAccess] := by decide

end Examples

end Codicil.Ldsfld
