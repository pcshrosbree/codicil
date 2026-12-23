import Codicil.Families.LoadsStores

/-!
# ldloc — load local variable onto the stack (§III.3.43)

The rule asks that the operand be at most 65534 and the index of a local variable, and that the
method have its `localsinit` flag set. It pushes the intermediate type of the variable's type.
It takes the types of the local variables as input, and does not check how many there are: how
many a method can have is finding F-303, about that input.

The clause on `localsinit` cites finding F-006, which stands in
`Codicil/Families/LdlocFindings.lean`. Whether a proof that the variable has been assigned may
take the place of the flag is the question on which the two authors of this rule differ
(question S of `docs/differences/ldloc.md`).

The rule takes the index and not the form of the instruction. There is no clause on the size of
the operand of `ldloc.s`: it is an unsigned int8, so a decoded one is at most 255.

The type pushed is `intermediateIn` of `Codicil/Types/Functions.lean`, under the reading the
rule is given. The clause on the result cites the two findings that the type depends on, F-011
and F-037, as the one of `ldarg` does.

What is left out: the state has no record of which local variables have been assigned.

The rule was reconciled from the drafts of two authors, and compared with the lead's earlier
rule, which neither of them was shown.
-/

namespace Codicil.Ldloc

open Codicil Codicil.Types

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## Clauses -/

inductive Clause where
  | range | init | index | result
  deriving DecidableEq, Repr

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo LoadsStores.Cited
  | .range =>
    { kind := requires invalid
      text := "indx is at most 65534"
      sources := [ .text (std .III [3, 43] "Correctness, sentence 2") ]
      leftOut := some "The sentence states the range for the form ldloc indx. The rule takes the \
        index alone, and states the range for every form. Each other form names an index of at \
        most 255, so this changes no verdict." }
  | .init =>
    { kind := requires unverifiable
      text := "the method's localsinit flag is set"
      sources :=
        [ .text (std .III [3, 43] "Verifiability, sentence 1")
        , .text (std .III [3, 43] "Description, paragraph 1, sentence 2 (\"Local variables are initialized to 0 before entering the method only if the localsinit on the method is true\")")
        , .text (std .III [3, 43] "Exceptions")
        , .text (std .III [1, 8, 1, 1]
            "paragraph 2 (\"verifiable methods shall have the localsinit bit set\")")
        , .text (std .III [1, 8, 1] "paragraph 2 (\"creates a minimum level for all compliant implementations of the CLI\")")
        , .text (std .II [15, 4, 1, 3] "the note after the paragraph beginning \"If init is specified\" (\"Verifiable methods shall include the init keyword.\")")
        , .text (std .II [25, 4, 4] "the table of flags, row CorILMethod_InitLocals, printed page 286")
        , .text (std .I [12, 3, 2] "the item \"A local variable array\", sentence 4 (\"Local variables are initialized to 0 before entry if the localsinit flag for the method is set\")")
        , .finding (.ldloc .definiteAssignment)
        , .finding (.own .valueTypeInit)
        , .finding (.own .objectInit) ]
      leftOut := some "The Verifiability paragraph also accepts an initialization \"by previous \
        instructions (where the CLI performs definite-assignment analysis)\". The rule makes no \
        such analysis, and the state does not record which local variables have been assigned. \
        The exception that the Exceptions paragraph names is a matter of execution, not of \
        verification." }
  | .index =>
    { kind := requires invalid
      text := "indx is the index of a local variable of the method"
      sources :=
        [ .text (std .III [3, 43] "Correctness, sentence 1")
        , .text (std .III [3, 43] "Description, paragraph 1, sentence 1")
        , .text (std .I [12, 3, 2, 2] "paragraph 1 (\"Both arrays start at 0\"), and the item \"the type of each local variable and the length of the local variable array\"")
        , .text (std .II [23, 2, 6] "paragraph 1, sentence 2 (\"It captures the type of all the local variables in a method.\")")
        , .text (std .II [25, 4, 3] "the table of the fat header, row LocalVarSigTok (\"0 means there are no local variables present\")")
        , .finding (.own .shortFormLow) ]
      leftOut := some "The types of the local variables are an input, as the locals signature \
        gives them, without custom modifiers or the pinned constraint. The rule does not check \
        how many there are (finding F-303)." }
  | .result =>
    { kind := defines
      text := "the intermediate type of the local variable's type is pushed, and control falls \
        through"
      sources :=
        [ .text (std .III [3, 43] "Stack Transition")
        , .text (std .III [3, 43] "Description, paragraph 2")
        , .text (std .III [3, 43] "Verifiability, sentence 2")
        , .text (std .I [8, 7] "Definitions, \"The intermediate type of a type T\"")
        , .text LoadsStores.fallsThrough ]
        ++ LoadsStores.pushedFindings.map .finding
      leftOut := some "The state does not record where the value came from. The conversion of the \
        value to its intermediate type (Description, paragraph 3, and the note after it) is a \
        matter of execution, not of types." }

instance : Clauses Clause LoadsStores.Cited where
  info := Clause.info
  all := [.range, .init, .index, .result]

/-! ## The rule -/

def shape : Shape Clause :=
  .test .range <|
  .test .init <|
  .bind .index <|
  .done .result

/-- `rd`: the reading of the shared definitions in force; `locals`: the types of the method's
local variables; `localsInit`: its `localsinit` flag; `indx`: the index of the local variable;
`s`: the state before the instruction. -/
def rule (rd : Reading) (locals : List Ty) (localsInit : Bool) (indx : Nat) (s : State Ty) :
    Rule Clause (Succ Ty) shape :=
  .test Clause.range (indx ≤ 65534) <|
  .test Clause.init (localsInit = true) <|
  .bind Clause.index locals[indx]? fun t =>
  .done Clause.result (.fallThrough (s.push (intermediateIn rd t)))

def family : Family Clause where
  name := "ldloc"
  forms := ["ldloc indx", "ldloc.s indx", "ldloc.0", "ldloc.1", "ldloc.2", "ldloc.3"]
  parameters := "the index of the local variable"
  describedIn := std .III [3, 43] "whole section"
  shape := shape
  authorship := .blind

/-! ## Checks on the form -/

theorem eachClauseOnce : family.eachClauseOnce = true := by decide
theorem noStrayClause : family.noStrayClause = true := by decide
theorem sourced : family.sourced = true := by decide
theorem wellKinded : shape.wellKinded = true := by decide
theorem findingsCited :
    family.findingsCited
      ([ .ldloc .definiteAssignment, .own .valueTypeInit, .own .objectInit
       , .own .shortFormLow ] ++ LoadsStores.pushedFindings) = true := by decide

/-- No validity clause of this rule needs a verifiability clause. -/
theorem crossVerdict : shape.crossVerdict = [] := by decide

/-! ## Examples

They run the checker, and Lean's kernel checks each by evaluation, except the two on lists of more
than 65534 local variables, which are proved for every such list. A passing example shows only that the checker agrees with what its
author expected. -/

namespace Examples

/-- Local variables: int8, float32, a class (name 5), an enumeration over bool (name 9), a
managed pointer to unsigned int16, and a value type (name 7). -/
def locals : List Ty :=
  [ .integer .w8 false, .f32, .named .classType 5 .nil, .boolEnum 9
  , .byref (.integer .w16 true), .named .value 7 .nil ]

def run (localsInit : Bool) (indx : Nat) : Result Clause (Succ Ty) :=
  (rule .working locals localsInit indx ⟨[.null]⟩).run

-- Index 0 is what ldloc.0, ldloc.s 0 and ldloc 0 name. That ldloc.s may name it is the working
-- choice of finding F-302. An int8 is pushed as int32.
example : run true 0 = .ok (.fallThrough ⟨[.integer .w32 false, .null]⟩) := by decide

-- Indices 1 to 3 are those of ldloc.1, ldloc.2 and ldloc.3, or of the two other forms. A float32
-- is pushed as F, a class as itself, and an enumeration over bool as int32 (finding F-037).
example : run true 1 = .ok (.fallThrough ⟨[.floating, .null]⟩) := by decide
example : run true 2 = .ok (.fallThrough ⟨[.named .classType 5 .nil, .null]⟩) := by decide
example : run true 3 = .ok (.fallThrough ⟨[.integer .w32 false, .null]⟩) := by decide

-- From index 4 on only ldloc.s and ldloc can name the variable, and from 256 on only ldloc. A
-- managed pointer is pushed as the managed pointer to the verification type of its element.
example : run true 4 = .ok (.fallThrough ⟨[.byref (.integer .w16 false), .null]⟩) := by decide

-- A local variable of value type is loaded with the flag alone (finding F-114).
example : run true 5 = .ok (.fallThrough ⟨[.named .value 7 .nil, .null]⟩) := by decide

-- An index past the last local variable is invalid. So is every index in a method without any.
example : (run true 6).failed = [.index] := by decide
example : (run true 6).verdict? = some .invalid := by decide
example : (rule .working [] true 0 ⟨[]⟩).run.failed = [.index] := by decide

-- The limit on the index, on both sides: 65534 is in range, 65535 and 65536 are not.
example : (run true 65534).failed = [.index] := by decide
example : (run true 65535).failed = [.range, .index] := by decide
example : (run true 65536).failed = [.range, .index] := by decide

-- The rule does not check how many local variables it is given. In any list that has a bool at
-- index 65534, and so has at least 65535 entries, one more than §II.23.2.6 allows, it accepts
-- that index (finding F-303).
example (many : List Ty) (h : many[65534]? = some .boolean) :
    (rule .working many true 65534 ⟨[]⟩).Accepts (.fallThrough ⟨[.integer .w32 false]⟩) := by
  exact ⟨by decide, rfl, _, h, rfl⟩

-- An index above the limit is invalid by the limit alone, whatever the list holds there.
example (many : List Ty) (h : many[65535]? = some .boolean) :
    (rule .working many true 65535 ⟨[]⟩).run.failed = [.range]
      ∧ (rule .working many true 65535 ⟨[]⟩).run.verdict? = some .invalid := by
  have e : (rule .working many true 65535 ⟨[]⟩).run = .fail [.range] := by
    simp only [rule, Rule.run, h]
    decide
  rw [e]
  decide

-- Without localsinit the load is unverifiable, not invalid, whatever the type of the variable:
-- an int8, a class (finding F-301), a value type.
example : (run false 0).failed = [.init] := by decide
example : (run false 0).verdict? = some .unverifiable := by decide
example : (run false 2).failed = [.init] := by decide
example : (run false 5).failed = [.init] := by decide

-- Both at once: every failed clause is reported, and invalid wins.
example : (run false 6).failed = [.init, .index] := by decide
example : (run false 6).verdict? = some .invalid := by decide

-- What each outcome rests on. The rejection for want of localsinit rests on the three findings
-- about initialization.
example : (run false 0).restsOn shape
    = [.ldloc .definiteAssignment, .own .valueTypeInit, .own .objectInit] := by decide
example : (run false 0).basis shape = .workingChoice := by decide

-- The rejection for a bad index rests on the finding about the short form, which its clause
-- cites.
example : (run true 6).restsOn shape = [.own .shortFormLow] := by decide

-- An accepted load rests on the findings that have a reading which rejects more: those on value
-- types (F-114) and on the short form (F-302), and the two that the type pushed depends on
-- (F-011 and F-037).
example : (run true 0).restsOn shape
    = [ .own .valueTypeInit, .own .shortFormLow, .ldind .unmanagedPointer
      , .types .reducedItself ] := by decide

-- A local variable of type int32*, under the three readings of finding F-011.
example : (rule .working [.unmanaged (.integer .w32 false)] true 0 ⟨[]⟩).run
    = .ok (.fallThrough ⟨[.integer .native false]⟩) := by decide
example : (rule .unmanagedNativeAtIntermediate [.unmanaged (.integer .w32 false)] true 0 ⟨[]⟩).run
    = .ok (.fallThrough ⟨[.integer .native false]⟩) := by decide
example : (rule .unmanagedAsOwnType [.unmanaged (.integer .w32 false)] true 0 ⟨[]⟩).run
    = .ok (.fallThrough ⟨[.unmanaged (.integer .w32 false)]⟩) := by decide

-- A local variable of type int32*&, under the same readings. Under the working choice a native
-- int& is pushed, by the maintainer's decision of 2026-12-21 on finding F-011.
example : (rule .working [.byref (.unmanaged (.integer .w32 false))] true 0 ⟨[]⟩).run
    = .ok (.fallThrough ⟨[.byref (.integer .native false)]⟩) := by decide
example : (rule .unmanagedNativeAtIntermediate [.byref (.unmanaged (.integer .w32 false))] true 0
      ⟨[]⟩).run
    = .ok (.fallThrough ⟨[.byref (.unmanaged (.integer .w32 false))]⟩) := by decide
example : (rule .unmanagedAsOwnType [.byref (.unmanaged (.integer .w32 false))] true 0 ⟨[]⟩).run
    = .ok (.fallThrough ⟨[.byref (.unmanaged (.integer .w32 false))]⟩) := by decide

end Examples

end Codicil.Ldloc
