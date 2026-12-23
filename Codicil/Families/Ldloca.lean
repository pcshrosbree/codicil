import Codicil.Families.LoadsStores

/-!
# ldloca — load local variable address (§III.3.44)

The rule asks that the operand be at most 65534 and the index of a local variable, that the
method have its `localsinit` flag set, and that the variable's type not be a managed pointer
type. It pushes a managed pointer to the verification type of the variable's type.

The clause on `localsinit` raises the questions of findings F-006 and F-301 in the same way
as that of `ldloc`, and cites both.

The augments document, under "Transient pointers", deletes what §I.12.3.2.1 says of
transient pointers, among them that `ldloca` produces one, and adds a note to this section.
The result is the managed pointer of the Verifiability paragraph.

The type pointed to is `verificationIn` of `Codicil/Types/Functions.lean`, under the reading
the rule is given. The clause on the result cites the two findings that the type depends
on, F-011 and F-037.

What is left out: the state has no record of which local variables have been assigned.
-/

namespace Codicil.Ldloca

open Codicil Codicil.Types

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## Clauses -/

inductive Clause where
  | range | init | method | typed | index | notPointer | result
  deriving DecidableEq, Repr

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo LoadsStores.Cited
  | .range =>
    { kind := requires invalid
      text := "indx is at most 65534"
      sources := [ .text (std .III [3, 44] "Correctness, sentence 2") ] }
  | .init =>
    { kind := requires unverifiable
      text := "the method's localsinit flag is set"
      sources :=
        [ .text (std .III [3, 44] "Verifiability, sentence 2")
        , .text (std .III [3, 44] "Exceptions")
        , .text (std .III [1, 8, 1, 1]
            "paragraph 2 (\"verifiable methods shall have the localsinit bit set\")")
        , .finding (.ldloc .definiteAssignment)
        , .finding (.own .valueTypeInit)
        , .finding (.own .objectInit) ]
      leftOut := some "The Verifiability paragraph also accepts an initialization \"by previous \
        instructions (where the CLI performs definite-assignment analysis)\". The rule makes no \
        such analysis, and the state does not record which local variables have been assigned." }
  | .method =>
    { kind := allows
      text := "the address of a local variable of method pointer type may be loaded"
      sources :=
        [ .text (std .III [3, 44] "Verifiability, sentence 1")
        , .finding (.own .methodPointerSlot) ] }
  | .typed =>
    { kind := allows
      text := "the address of a local variable of type typedref may be loaded"
      sources :=
        [ .text (.augment "Ref Fields" "I.8.2.1.1 Managed pointers and related types" .I [8, 2, 1, 1])
        , .text (std .I [8, 6, 1, 2] "the list of location constraints, to which the augments document adds the byref constraint")
        , .text (.augment "Ref Fields" "I.8.6.1.2" .I [8, 6, 1, 2])
        , .finding (.own .typedrefSlot) ] }
  | .index =>
    { kind := requires invalid
      text := "indx is the index of a local variable of the method"
      sources :=
        [ .text (std .III [3, 44] "Correctness, sentence 1")
        , .text (std .III [3, 44] "Description, paragraph 1, sentence 1")
        , .text (std .I [12, 3, 2, 2] "paragraph 1 (\"Both arrays start at 0\")") ] }
  | .notPointer =>
    { kind := requires invalid
      text := "the local variable's type is not a managed pointer type"
      sources :=
        [ .text (std .III [1, 1, 5, 2] "the item \"A managed pointer cannot point to another managed pointer, but it can point to an object reference or a value type.\"")
        , .text (std .I [8, 6, 1, 2] "the list of location constraints, to which the augments document adds the byref constraint")
        , .text (.augment "Ref Fields" "I.8.6.1.2" .I [8, 6, 1, 2])
        , .text (std .I [12, 1, 6, 1] "Table I.8, row Local Variable, informative")
        , .finding (.own .pointerToPointer) ] }
  | .result =>
    { kind := defines
      text := "a managed pointer to the verification type of the local variable's type is \
        pushed, and control falls through"
      sources :=
        [ .text (std .III [3, 44] "Stack Transition")
        , .text (std .III [3, 44] "Description, paragraph 1, sentence 3 (\"The result is a managed pointer (type &).\")")
        , .text (std .III [3, 44] "Verifiability, sentence 1")
        , .text (std .I [8, 7] "Definitions, \"The verification type\"")
        , .text (.augment "Transient pointers" "Transient pointers" .III [3, 44])
        , .text (.augment "Transient pointers" "Transient pointers" .I [12, 3, 2, 1])
        , .text LoadsStores.fallsThrough ]
        ++ LoadsStores.pushedFindings.map .finding
      leftOut := some "The state does not record which slot the address points to, or that it \
        is not to be used after the method returns. That the address is aligned, and can be \
        converted without pinning, concerns execution." }

instance : Clauses Clause LoadsStores.Cited where
  info := Clause.info
  all := [.range, .init, .method, .typed, .index, .notPointer, .result]

/-! ## The rule -/

def shape : Shape Clause :=
  .test .range <|
  .test .init <|
  .note .method <|
  .note .typed <|
  .bind .index <|
  .test .notPointer <|
  .done .result

/-- `rd`: the reading of the shared definitions in force; `locals`: the types of the method's
local variables; `localsInit`: its `localsinit` flag; `indx`: the operand; `s`: the state
before the instruction. -/
def rule (rd : Reading) (locals : List Ty) (localsInit : Bool) (indx : Nat) (s : State Ty) :
    Rule Clause (Succ Ty) shape :=
  .test Clause.range (indx ≤ 65534) <|
  .test Clause.init (localsInit = true) <|
  .note Clause.method <|
  .note Clause.typed <|
  .bind Clause.index locals[indx]? fun t =>
  .test Clause.notPointer (managed rd t = false) <|
  .done Clause.result (.fallThrough (s.push (.byref (verificationIn rd t))))

def family : Family Clause where
  name := "ldloca"
  forms := ["ldloca indx", "ldloca.s indx"]
  parameters := "the index of the local variable"
  describedIn := std .III [3, 44] "whole section"
  shape := shape
  authorship := .blind

/-! ## Checks on the form -/

theorem eachClauseOnce : family.eachClauseOnce = true := by decide
theorem noStrayClause : family.noStrayClause = true := by decide
theorem sourced : family.sourced = true := by decide
theorem wellKinded : shape.wellKinded = true := by decide
theorem findingsCited :
    family.findingsCited
      ([ .ldloc .definiteAssignment, .own .valueTypeInit, .own .objectInit, .own .pointerToPointer
       , .own .methodPointerSlot, .own .typedrefSlot ] ++ LoadsStores.pushedFindings)
      = true := by decide

/-- No validity clause of this rule needs a verifiability clause. -/
theorem crossVerdict : shape.crossVerdict = [] := by decide

/-! ## Examples

They run the checker, and Lean's kernel checks each by evaluation. A passing example shows
only that the checker agrees with what its author expected. -/

namespace Examples

/-- Local variables: bool, a value type (name 9), object&, typedref, a method pointer. -/
def locals : List Ty :=
  [ .boolean, .named .value 9 .nil, .byref (.named .classType 0 .nil), .typedref
  , .method ⟨true, 0, none⟩ .staticMethod .nil .void ]

def run (localsInit : Bool) (indx : Nat) : Result Clause (Succ Ty) :=
  (rule .working locals localsInit indx ⟨[.null]⟩).run

-- The address of a bool is an int8&. A local variable of value type (F-114).
example : run true 0 = .ok (.fallThrough ⟨[.byref (.integer .w8 false), .null]⟩) := by decide
example : run true 1 = .ok (.fallThrough ⟨[.byref (.named .value 9 .nil), .null]⟩) := by decide

-- A local variable of type typedref (F-107), and one of method pointer type (F-106).
example : run true 3 = .ok (.fallThrough ⟨[.byref .typedref, .null]⟩) := by decide
example : (run true 4).failed = [] := by decide

-- A local variable that is itself a managed pointer: invalid, by a working choice (F-105).
example : (run true 2).failed = [.notPointer] := by decide
example : (run true 2).verdict? = some .invalid := by decide
example : (run true 2).restsOn shape = [.own .pointerToPointer] := by decide

-- Without localsinit: unverifiable. The rejection rests on finding F-006, and on the findings
-- on value types (F-114) and on object types (F-301).
example : (run false 1).failed = [.init] := by decide
example : (run false 1).verdict? = some .unverifiable := by decide
example : (run false 1).restsOn shape
    = [.ldloc .definiteAssignment, .own .valueTypeInit, .own .objectInit] := by decide

-- An accepted load rests on the findings that have a reading which rejects more: two on the
-- type of the slot (F-106 and F-107), the one on value types (F-114), and the two that the
-- type pushed depends on (F-011 and F-037).
example : (run true 1).restsOn shape
    = [ .own .valueTypeInit, .own .methodPointerSlot, .own .typedrefSlot
      , .ldind .unmanagedPointer, .types .reducedItself ] := by decide

-- The address of a local variable of type int32*, under the three readings of finding F-011.
-- The examples of `Stloc.lean` store each of these addresses.
example : (rule .working [.unmanaged (.integer .w32 false)] true 0 ⟨[]⟩).run
    = .ok (.fallThrough ⟨[.byref (.integer .native false)]⟩) := by decide
example : (rule .unmanagedNativeAtIntermediate [.unmanaged (.integer .w32 false)] true 0 ⟨[]⟩).run
    = .ok (.fallThrough ⟨[.byref (.unmanaged (.integer .w32 false))]⟩) := by decide
example : (rule .unmanagedAsOwnType [.unmanaged (.integer .w32 false)] true 0 ⟨[]⟩).run
    = .ok (.fallThrough ⟨[.byref (.unmanaged (.integer .w32 false))]⟩) := by decide

-- Finding F-037: the address of a local variable whose type is an enumeration over bool.
example : (rule .working [.boolEnum 9] true 0 ⟨[]⟩).run
    = .ok (.fallThrough ⟨[.byref (.integer .w8 false)]⟩) := by decide

-- The limit on the index, on both sides: 65534 is in range, 65535 and 65536 are not.
example : (run true 65534).failed = [.index] := by decide
example : (run true 65535).failed = [.range, .index] := by decide
example : (run true 65536).failed = [.range, .index] := by decide
example : (run true 65534).verdict? = some .invalid := by decide

end Examples

end Codicil.Ldloca
