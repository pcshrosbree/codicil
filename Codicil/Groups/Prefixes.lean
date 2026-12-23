import Codicil.Family
import Codicil.Slice
import Codicil.Types.Types

/-!
# The rule on the list of prefixes (§III.2)

An instruction and its prefixes are one instruction (§III.1.7.1). This module says what the standard
asks of the list of prefixes that stand on an instruction of the slice, whatever the instruction asks
of the stack. The names of the prefixes and of the instructions are those of `Codicil/Slice.lean`.

**What is asked.** Each prefix stands on an instruction that it may precede. No prefix is repeated.
Two different prefixes stand together only where the standard says that they can be combined, which it
says of `unaligned.` and `volatile.` only, "in either order". The operand of `constrained.` names a
type; the flags of `no.` are the ones defined; the alignment of `unaligned.` is 1, 2 or 4. An
instruction with `no.` is not verifiable. Every line is a test, so every condition that fails is
reported.

**What it gives.** A record (`Prefixed`) of what the rules for `call` and `callvirt` read: whether
`tail.` and `readonly.` stand there, whether `constrained.` does, and the type that its operand names.
That the prefix is there is kept apart from what its operand names: if the operand names no type, a
condition that asks only for the prefix is still tested. What `tail.`, `constrained.` and `readonly.` then ask of a call is
stated in those rules, and so is the condition that the method called with `readonly.` is the `Address`
method of an array, since that is a fact about the method named.

**The lines stand in front of any rule.** `lines` puts them in front of a rule given to it. Its shape
(`linesShape`) is the same whatever the prefixes: each line is always there, and holds where its prefix
is absent. `rule` is the same lines in front of a last line that gives the record.

The rule was reconciled from the drafts of two authors, and compared with a third draft, written
before theirs and not shown to them, whose place it takes. The third draft covered `volatile.` and
`constrained.` only.
-/

namespace Codicil.Prefixes

open Codicil Codicil.Slice
open Codicil.Types (Ty)

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-- The kind of a prefix, without its operand. -/
inductive Kind where
  | constrained | no | readonly | tail | unaligned | volatile
  deriving DecidableEq, Repr

def Kind.name : Kind → String
  | .constrained => "constrained."
  | .no => "no."
  | .readonly => "readonly."
  | .tail => "tail."
  | .unaligned => "unaligned."
  | .volatile => "volatile."

def kind : Prefix → Kind
  | .constrained _ => .constrained
  | .no _ => .no
  | .readonly => .readonly
  | .tail => .tail
  | .unaligned _ => .unaligned
  | .volatile => .volatile

/-! ## Findings -/

inductive FindingId where
  | shallOrShould | repeated | together | diagram
  | noFlags | undefinedFlags | checkLists | typecheckStelem | readonlyCallvirt | alignmentDuty
  | unmanagedGloss | implementorToken
  deriving DecidableEq, Repr

/-- The heading of the augments document that amends §III.2.1. -/
def constrainedAmended : Place :=
  .augment "Static Interface Methods"
    "III.2.1, constrained. - (prefix) invoke a member on a value of a variable type (page 316)"
    .III [2, 1]

def FindingId.info : FindingId → Finding
  | .shallOrShould =>
    { number := 2
      kind := .conflict
      about :=
        [ std .III [2, 6] "Description, paragraph 2"
        , std .III [2, 6] "Correctness and Verifiability"
        , std .III [2, 5] "Correctness and Verifiability"
        , std .III [2] "paragraph 1" ]
      summary := "For volatile., the Description says the prefix \"shall immediately precede\" \
        one of the listed instructions, while the Correctness and Verifiability paragraph \
        says it \"should be followed immediately by one of the instructions listed above\". \
        The same paragraph for unaligned. says \"shall\"."
      workingChoice := "Read \"should\" as \"shall\": volatile. before an instruction that is \
        not in the list is invalid, as §III.2, paragraph 1, says of every prefix."
      alternatives :=
        [ { reading := "\"Should\" is a recommendation: volatile. before an instruction that \
              is not in the list is not rejected on this ground. Against this reading, the \
              Description's \"shall immediately precede\" and §III.2, paragraph 1, still \
              stand: the reading has to give the Correctness and Verifiability paragraph \
              priority over both."
            effect := .acceptsMore } ] }
  | .repeated =>
    { number := 3
      kind := .ambiguous
      about :=
        [ std .III [2] "paragraph 1"
        , std .III [2, 6] "Description, paragraph 2"
        , std .III [1, 7, 1] "paragraph 4" ]
      summary := "The standard never says whether the same prefix may appear twice on one \
        instruction (volatile. volatile. ldind.i4). Two places lean towards forbidding it: \
        §III.2 says a prefix must be immediately followed \"by one of the instructions it is \
        permitted to precede\", and §III.2.6 names only unaligned. as a prefix that volatile. \
        may be combined with. One place leaves room for it: §III.1.7.1 treats an instruction \
        and its prefixes as one instruction."
      workingChoice := "A repeated prefix is invalid."
      convention := some .C2
      alternatives :=
        [ { reading := "A repeated prefix is accepted: the instruction with its prefixes is \
              still one instruction, and repeating volatile. changes nothing. This reading \
              does not say what two constrained. prefixes with different type tokens would \
              mean; that part of it is left open."
            effect := .acceptsMore } ] }
  | .together =>
    { number := 26
      kind := .silent
      about :=
        [ std .III [2, 6] "Description, paragraph 2, sentence 1"
        , std .III [2] "paragraph 1"
        , std .III [2, 1] "Correctness, sentence 1 (\"The constrained prefix will be immediately followed by a callvirt instruction.\")"
        , std .III [2, 4] "Description, sentence 1 (\"The tail. prefix shall immediately precede a call, calli, or callvirt instruction.\")" ]
      summary := "The standard says of one pair of prefixes that they may stand together: \
        \"The unaligned. and volatile. prefixes can be combined in either order.\" It does \
        not say whether any other two prefixes may stand on one instruction, or in which \
        order. Author 1 doubts that this is a case for the convention on silence: each prefix is \
        said to stand \"immediately\" before its instruction, and read literally that word forbids \
        every pair but the one the text allows, with no convention. The answer is the same."
      workingChoice := "Two different prefixes on one instruction are invalid unless the \
        standard says that they can be combined."
      convention := some .C2
      alternatives :=
        [ { reading := "Two different prefixes may stand together, in any order, wherever \
              each alone is permitted on the instruction. tail. constrained. call, of a static \
              virtual method of an interface, is then accepted where its other conditions hold."
            effect := .acceptsMore } ] }
  | .diagram =>
    { number := 12
      kind := .conflict
      about :=
        [ std .III [2, 6] "Stack Transition"
        , std .III [2, 6] "Description, paragraph 2, last sentence" ]
      summary := "The stack transition of volatile. shows an addr on the stack before and \
        after. The Description also allows the prefix on ldsfld and stsfld, which take no \
        address from the stack."
      workingChoice := "The diagram is read as saying that the prefix itself leaves the stack \
        unchanged, whatever the instruction that follows takes from it."
      alternatives :=
        [ { reading := "The diagram is a condition: the instruction that follows must take \
              an address from the stack. volatile. on ldsfld or stsfld then fails that \
              condition."
            effect := .rejectsMore } ] }
  | .noFlags =>
    { number := 260
      kind := .ambiguous
      about :=
        [ std .III [2, 2] "Description, paragraph 1, sentence 2 (\"The byte that follows the instruction code indicates which checks can optionally be skipped.\")"
        , std .III [2, 2] "Description, paragraph 2 (\"The prefix can be used in the following circumstances:\") and the three values after it"
        , std .III [2, 2] "Correctness (\"Correct IL permits the prefix only on the instructions specified above.\")" ]
      summary := "May the flags of no. be 0, which names no check? The two authors differ."
      workingChoice := "No, on any instruction. The section lists the circumstances in which the \
        prefix can be used, each a check with its instructions, and says that the values can be \
        OR-ed. With 0 no circumstance is named, and so no instruction is \"specified above\". This \
        is author 2's verdict. It rests on the text and on no convention."
      alternatives :=
        [ { reading := "The byte 0 has a plain meaning, that no check is skipped, and is allowed. \
              The instruction is then only unverifiable, as every instruction with no. is. This is \
              author 1's reading."
            effect := .verdictOnly } ] }
  | .undefinedFlags =>
    { number := 261
      kind := .silent
      about :=
        [ std .III [2, 2] "the format table, which names typecheck, rangecheck and nullcheck"
        , std .III [2, 2] "Description, the paragraph after the three checks (\"The byte values can be OR-ed\")" ]
      summary := "The flags byte of no. names three checks, 0x01, 0x02 and 0x04. What does a byte \
        with another bit set mean? Both authors raised this and answered alike."
      workingChoice := "Nothing is defined for it, and it is invalid."
      convention := some .C2
      alternatives :=
        [ { reading := "Bits other than the three are ignored. The instruction is then only \
              unverifiable."
            effect := .verdictOnly } ] }
  | .checkLists =>
    { number := 262
      kind := .ambiguous
      about :=
        [ std .III [2, 2] "Description, the three checks, each with its list of instructions"
        , std .III [2, 2] "Correctness (\"Correct IL permits the prefix only on the instructions specified above.\")" ]
      summary := "The section gives a list of instructions for each check that no. can name. May it \
        name a check on an instruction that is on the list of another check only, as in no. \
        typecheck callvirt? Both authors raised this and answered alike."
      workingChoice := "No. Each check that the flags name is permitted on the instructions listed \
        with that check."
      alternatives :=
        [ { reading := "The three lists together name the instructions that the prefix may stand \
              on, and any check may be named on any of them. The instruction is then only \
              unverifiable."
            effect := .verdictOnly } ] }
  | .typecheckStelem =>
    { number := 263
      kind := .ambiguous
      about :=
        [ std .III [2, 2] "Description, the item 0x01 (\"typecheck (castclass, unbox, ldelema, stelem, stelem)\")"
        , std .III [2, 2] "Description, the items 0x02 and 0x04 (\"stelem.*\")" ]
      summary := "The list for typecheck names stelem twice, where the other two lists have \
        \"stelem.*\". Is stelem.ref, the one stelem of the slice, on it? Both authors raised this \
        and answered alike."
      workingChoice := "No. The list names stelem, the instruction of §III.4.26 with a type token."
      alternatives :=
        [ { reading := "The second stelem stands for stelem.*, as in the other two lists, and no. \
              typecheck is permitted on stelem.ref. The instruction is then only unverifiable."
            effect := .verdictOnly } ] }
  | .readonlyCallvirt =>
    { number := 264
      kind := .ambiguous
      about :=
        [ std .III [2, 3] "Description, sentence 1 (\"This prefix can only appear only immediately preceding the ldelema instruction and calls to the special Address method on arrays.\")" ]
      summary := "Is a callvirt that names the Address method of an array one of the \"calls\" that \
        readonly. may precede? Both authors raised this and answered alike."
      workingChoice := "Yes. A callvirt that names the method is a call to it."
      alternatives :=
        [ { reading := "Only the call instruction is meant, and readonly. callvirt is invalid. While \
              a call of the Address method is unverifiable with or without the prefix (the working \
              choice of finding F-023), this changes the verdict only."
            effect := .verdictOnly } ] }
  | .alignmentDuty =>
    { number := 265
      kind := .ambiguous
      about :=
        [ std .III [2, 5] "Description, paragraph 1, last sentence (\"Code generators that do not restrict their output to a 32-bit word size (see Partition I and Partition II) shall use unaligned. if the alignment is not known at compile time to be 8-byte.\")" ]
      summary := "The sentence follows two on initblk and cpblk. Does the duty it states bind the \
        other instructions that unaligned. may precede? Author 2 raised this. Author 1's draft \
        answers alike, without a finding."
      workingChoice := "No. It is read with the sentence before it, on the default alignment of \
        initblk and cpblk, which are not in the slice."
      alternatives :=
        [ { reading := "It binds every instruction that takes an address. ldind, stind, stfld or \
              ldobj without unaligned. is then not correct in code that is not restricted to a \
              32-bit word size, where the alignment is not known to be 8-byte."
            effect := .rejectsMore } ] }
  | .unmanagedGloss =>
    { number := 266
      kind := .ambiguous
      about :=
        [ std .III [2, 5] "Description, paragraph 1, sentence 1 (\"The unaligned. prefix specifies that addr (an unmanaged pointer (&), or native int) on the stack\")" ]
      summary := "The sentence calls addr \"an unmanaged pointer (&), or native int\", and & is the \
        sign of a managed pointer. Does it restrict the address that the prefixed instruction may \
        take? Author 2 raised this. Author 1's draft answers alike, without a finding."
      workingChoice := "No. The sentence says what the prefix warns of. Which addresses are allowed \
        is for the instruction that follows."
      alternatives :=
        [ { reading := "The word governs: with unaligned. the address is an unmanaged pointer or a \
              native int, and a managed pointer is rejected, such as the address of an int32 local \
              for ldind.i4. So is an object for stfld."
            effect := .rejectsMore }
        , { reading := "The sign governs: with unaligned. the address is a managed pointer or a \
              native int. An object is then rejected for stfld, although §III.4.28 lets obj be \
              \"an O\" and lets the prefix stand there. An unmanaged pointer that is kept as a type \
              of its own is rejected too, but no instruction of this slice that unaligned. may \
              precede is verifiable with one as its address in any case (§III.1.1.5.1)."
            effect := .rejectsMore } ] }
  | .implementorToken =>
    { number := 267
      kind := .ambiguous
      about :=
        [ std .III [2, 1] "Correctness, sentence 2 (\"thisType shall be a valid typedef, typeref, or typespec metadata token.\")"
        , constrainedAmended ]
      summary := "The amended text calls the operand of constrained. thisType before callvirt and \
        implementorType before call, and asks that thisType be a valid token. Does it ask the same \
        of implementorType? Author 2 raised this. Author 1's draft answers alike, without a \
        finding."
      workingChoice := "Yes. It is the same operand, and one that names no type is invalid before \
        either instruction."
      alternatives :=
        [ { reading := "Before call the operand is bound only by the condition of verification on \
              implementorType. One that names no type then makes the call unverifiable."
            effect := .verdictOnly } ] }

instance : Findings FindingId where
  info := FindingId.info
  all :=
    [ .shallOrShould, .repeated, .together, .diagram, .noFlags, .undefinedFlags, .checkLists
    , .typecheckStelem, .readonlyCallvirt, .alignmentDuty, .unmanagedGloss, .implementorToken ]

/-! ## Which instruction a prefix may precede

Each list is that of the prefix's section, without the instructions that are not in the slice. -/

/-- The checks that `no.` can name (§III.2.2). -/
inductive Check where
  | typecheck | rangecheck | nullcheck
  deriving DecidableEq, Repr

/-- The flags name the check: "0x01: typecheck", "0x02: rangecheck", "0x04: nullcheck". -/
def names (flags : Nat) : Check → Bool
  | .typecheck => flags.testBit 0
  | .rangecheck => flags.testBit 1
  | .nullcheck => flags.testBit 2

/-- The instructions listed with a check. Of the list for typecheck none is in the slice
(finding F-263). -/
def CheckOn (f : Follower) : Check → Prop
  | .typecheck => False
  | .rangecheck => f = .stelem
  | .nullcheck => f = .stfld ∨ f = .callvirt ∨ f = .stelem

/-- The executable form of `CheckOn`. -/
def checkOn : Follower → Check → Bool
  | .stelem, .rangecheck | .stelem, .nullcheck | .stfld, .nullcheck | .callvirt, .nullcheck => true
  | _, _ => false

theorem checkOn_iff (f : Follower) (c : Check) : CheckOn f c ↔ checkOn f c = true := by
  cases c <;> cases f <;> simp [CheckOn, checkOn]

/-- The prefix may precede the instruction. For `no.`, each check that the flags name may be named on
it (finding F-262). -/
def MayPrecede (f : Follower) : Prefix → Prop
  | .constrained _ | .readonly | .tail => f = .call ∨ f = .callvirt
  | .no flags => ∀ c, names flags c = true → CheckOn f c
  | .unaligned _ => f = .ldind ∨ f = .stind ∨ f = .stfld ∨ f = .ldobj
  | .volatile => f = .ldind ∨ f = .stind ∨ f = .stfld ∨ f = .ldobj ∨ f = .ldsfld

/-- The executable form of `MayPrecede`. -/
def mayPrecede (f : Follower) : Prefix → Bool
  | .constrained _ | .readonly | .tail =>
    match f with
    | .call | .callvirt => true
    | _ => false
  | .no flags =>
    [Check.typecheck, .rangecheck, .nullcheck].all fun c => !names flags c || checkOn f c
  | .unaligned _ =>
    match f with
    | .ldind | .stind | .stfld | .ldobj => true
    | _ => false
  | .volatile =>
    match f with
    | .ldind | .stind | .stfld | .ldobj | .ldsfld => true
    | _ => false

theorem mayPrecede_iff (f : Follower) (q : Prefix) : MayPrecede f q ↔ mayPrecede f q = true := by
  cases q with
  | no flags =>
    simp only [MayPrecede, mayPrecede, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', checkOn_iff]
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩ <;> (first
        | (cases e : names flags .typecheck <;> simp_all; done)
        | (cases e : names flags .rangecheck <;> simp_all; done)
        | (cases e : names flags .nullcheck <;> simp_all; done))
    · rintro ⟨h1, h2, h3⟩ c hc
      cases c <;> simp_all
  | _ => cases f <;> simp [MayPrecede, mayPrecede]

/-! ## How prefixes stand together -/

/-- How many prefixes of a kind the list has. -/
def count (k : Kind) (ps : List Prefix) : Nat := (ps.map kind).count k

/-- "The unaligned. and volatile. prefixes can be combined in either order." (§III.2.5, §III.2.6) -/
def combined : Kind → Kind → Bool
  | .unaligned, .volatile | .volatile, .unaligned => true
  | _, _ => false

/-- Every two different prefixes of the list are two that can be combined. -/
def Together (ps : List Prefix) : Prop :=
  ∀ x ∈ ps, ∀ y ∈ ps, kind x ≠ kind y → combined (kind x) (kind y) = true

instance (ps : List Prefix) : Decidable (Together ps) := by unfold Together; infer_instance

/-- **What the conditions on the list allow.** No prefix is repeated and every two different ones can
be combined, exactly when the list is empty, or one prefix, or `unaligned.` and `volatile.` in either
order. The last is the form in which both authors state the condition. -/
theorem arranged_iff (ps : List Prefix) :
    ((∀ k, count k ps ≤ 1) ∧ Together ps) ↔
      ps.length ≤ 1 ∨ (∃ a, ps = [.unaligned a, .volatile]) ∨ (∃ a, ps = [.volatile, .unaligned a]) := by
  match ps with
  | [] => simp [count, Together]
  | [x] => simp [count, Together, List.count_cons]; intro k; split <;> omega
  | [x, y] =>
    cases x <;> cases y <;>
      simp [count, Together, kind, combined, List.count_cons] <;>
      first
        | (intro k; cases k <;> simp; done)
        | exact ⟨.constrained, by decide⟩
        | exact ⟨.no, by decide⟩
        | exact ⟨.readonly, by decide⟩
        | exact ⟨.tail, by decide⟩
        | exact ⟨.unaligned, by decide⟩
        | exact ⟨.volatile, by decide⟩
  | x :: y :: z :: rest =>
    constructor
    · rintro ⟨h1, h2⟩
      exfalso
      have hxy := h2 x (by simp) y (by simp)
      have hxz := h2 x (by simp) z (by simp)
      have hyz := h2 y (by simp) z (by simp)
      have hx := h1 (kind x)
      have hy := h1 (kind y)
      simp only [count, List.map_cons, List.count_cons] at hx hy
      revert hxy hxz hyz hx hy
      generalize kind x = a
      generalize kind y = b
      generalize kind z = c
      intro hxy hxz hyz hx hy
      by_cases hab : a = b
      · subst hab; simp at hx
      · by_cases hac : a = c
        · subst hac; simp at hx
        · by_cases hbc : b = c
          · subst hbc; simp at hy; omega
          · have h1 := hxy hab
            have h2 := hxz hac
            have h3 := hyz hbc
            cases a <;> cases b <;> cases c <;> simp_all [combined]
    · rintro (h | ⟨a, h⟩ | ⟨a, h⟩)
      · simp at h
      · simp at h
      · simp at h

/-! ## The operands -/

/-- The operand of a `constrained.` prefix resolves to a type. -/
def resolves (resolve : Nat → Option Ty) : Prefix → Bool
  | .constrained t => (resolve t).isSome
  | _ => true

/-- The flags of a `no.` prefix name one check or more, and nothing else: "The byte values can be
OR-ed" (§III.2.2). -/
def flagsDefined : Prefix → Bool
  | .no flags => decide (1 ≤ flags ∧ flags ≤ 7)
  | _ => true

/-- "The value of alignment shall be 1, 2, or 4" (§III.2.5). -/
def aligned : Prefix → Bool
  | .unaligned a => decide (a = 1 ∨ a = 2 ∨ a = 4)
  | _ => true

/-! ## The record -/

/-- What the prefixes of an instruction tell the rule for it. -/
structure Prefixed where
  /-- `tail.` stands on it. -/
  tail : Bool := false
  /-- `none`: `constrained.` does not stand on it. `some none`: it does, and its operand names no type,
  which is invalid. `some (some t)`: it does, and its operand names `t`. -/
  constrained : Option (Option Ty) := none
  /-- `readonly.` stands on it. -/
  readonly : Bool := false
  deriving DecidableEq

/-- The type that the operand of `constrained.` names, if the prefix is there and names one. A
condition that reads the type looks here; one that asks only whether the prefix is there reads
`constrained`. -/
abbrev Prefixed.thisType (pre : Prefixed) : Option Ty := pre.constrained.join

/-- The record of a list, whether or not the conditions on the list hold. If a prefix is repeated,
which is invalid, the first counts. `resolve`: what a type token names, if it names a type. -/
def record (resolve : Nat → Option Ty) (ps : List Prefix) : Prefixed :=
  { tail := ps.contains .tail
    constrained := ps.findSome? fun
      | .constrained t => some (resolve t)
      | _ => none
    readonly := ps.contains .readonly }

/-! ## Clauses -/

inductive Clause where
  /-- The prefix stands on an instruction it may precede. -/
  | permitted (k : Kind)
  /-- The prefix appears only once. -/
  | once (k : Kind)
  /-- Two different prefixes stand together only where the standard says so. -/
  | together
  /-- The operand of `constrained.` names a type. -/
  | thisType
  /-- The flags of `no.`. -/
  | flags
  /-- The operand of `unaligned.`. -/
  | alignment
  /-- `no.` is not verifiable. -/
  | noVerifiable
  /-- The prefixes that leave the instruction as it is. -/
  | transparent
  /-- What the list gives, on the last line of the rule for the list alone. -/
  | record
  deriving DecidableEq, Repr

private def everyPrefix : Place :=
  std .III [2] "paragraph 1 (\"It is not valid CIL to have a prefix without immediately \
    following it by one of the instructions it is permitted to precede.\")"

/-- The sentences on `unaligned.` and `volatile.` together. -/
private def bothOrders (n : Nat) : Place :=
  std .III [2, n] "Description, the paragraph beginning \"The unaligned. and volatile. prefixes can be \
    combined in either order.\", sentences 1 and 2 (\"They shall immediately precede a ldind, stind, \
    ldfld, stfld, ldobj, stobj, initblk, or cpblk instruction.\")"

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo FindingId
  | .permitted .constrained =>
    { kind := requires invalid
      text := "constrained., if it is there, stands on a call or a callvirt"
      sources :=
        [ .text (std .III [2, 1] "Correctness, sentence 1")
        , .text (std .III [2, 1] "Description, sentence 1")
        , .text constrainedAmended
        , .text everyPrefix ]
      leftOut := some "The amended text permits it on ldftn too, which is not in the slice. What it \
        asks of the call or callvirt is in the rules for those." }
  | .permitted .no =>
    { kind := requires invalid
      text := "no., if it is there, stands on an instruction on which it may name each check that its \
        flags name: rangecheck on stelem.ref; nullcheck on stfld, callvirt and stelem.ref; typecheck \
        on no instruction of the slice"
      sources :=
        [ .text (std .III [2, 2] "Description, the paragraph \"The prefix can be used in the following circumstances:\" and the three checks after it")
        , .text (std .III [2, 2] "Correctness (\"Correct IL permits the prefix only on the instructions specified above.\")")
        , .text everyPrefix
        , .finding .checkLists
        , .finding .typecheckStelem ]
      leftOut := some "castclass, unbox, ldelema, ldelem.*, ldfld, ldvirtftn and the other forms of \
        stelem, which the section names too, are not in the slice." }
  | .permitted .readonly =>
    { kind := requires invalid
      text := "readonly., if it is there, stands on a call or a callvirt"
      sources :=
        [ .text (std .III [2, 3] "Description, sentence 1 (\"This prefix can only appear only immediately preceding the ldelema instruction and calls to the special Address method on arrays.\")")
        , .text everyPrefix
        , .finding .readonlyCallvirt ]
      leftOut := some "That the method is the Address method of an array is a clause of the rules for \
        call and callvirt. ldelema is not in the slice. The Correctness paragraph of §III.2.3 is \
        empty." }
  | .permitted .tail =>
    { kind := requires invalid
      text := "tail., if it is there, stands on a call or a callvirt"
      sources :=
        [ .text (std .III [2, 4] "Description, sentence 1 (\"The tail. prefix shall immediately precede a call, calli, or callvirt instruction.\")")
        , .text everyPrefix ]
      leftOut := some "calli is not in the slice. What tail. asks of the call is in the rules for call \
        and callvirt." }
  | .permitted .unaligned =>
    { kind := requires invalid
      text := "unaligned., if it is there, stands on ldind, stind, stfld or ldobj"
      sources :=
        [ .text (bothOrders 5)
        , .text (std .III [2, 5] "Correctness and Verifiability (\"An unaligned. prefix shall be followed immediately by one of the instructions listed above.\")")
        , .text everyPrefix ]
      leftOut := some "ldfld, stobj, initblk and cpblk are not in the slice." }
  | .permitted .volatile =>
    { kind := requires invalid
      text := "volatile., if it is there, stands on ldind, stind, stfld, ldobj or ldsfld"
      sources :=
        [ .text (bothOrders 6)
        , .text (std .III [2, 6] "Description, paragraph 2, last sentence (\"Only the volatile. prefix is allowed with the ldsfld and stsfld instructions.\")")
        , .text (std .III [2, 6] "Correctness and Verifiability")
        , .text everyPrefix
        , .finding .shallOrShould ]
      leftOut := some "ldfld, stobj, initblk, cpblk and stsfld are not in the slice." }
  | .once k =>
    { kind := requires invalid
      text := "the " ++ k.name ++ " prefix appears no more than once on the instruction"
      sources := [ .text everyPrefix, .finding .repeated ] }
  | .together =>
    { kind := requires invalid
      text := "if the instruction has two different prefixes, they are unaligned. and volatile., in \
        either order"
      sources :=
        [ .text (bothOrders 5)
        , .text (bothOrders 6)
        , .text everyPrefix
        , .finding .together ] }
  | .thisType =>
    { kind := requires invalid
      text := "the operand of constrained. is a typedef, typeref or typespec token that names a type"
      sources :=
        [ .text (std .III [2, 1] "Correctness, sentence 2 (\"thisType shall be a valid typedef, typeref, or typespec metadata token.\")")
        , .text constrainedAmended
        , .finding .implementorToken ]
      leftOut := some "What the token names is input." }
  | .flags =>
    { kind := requires invalid
      text := "the flags of no. name one or more of the checks 0x01, 0x02 and 0x04, and nothing else"
      sources :=
        [ .text (std .III [2, 2] "Description, the paragraph \"The prefix can be used in the following circumstances:\" and the three checks after it")
        , .text (std .III [2, 2] "Description, the paragraph after the three checks (\"The byte values can be OR-ed\")")
        , .text (std .III [2, 2] "Correctness (\"Correct IL permits the prefix only on the instructions specified above.\")")
        , .finding .noFlags
        , .finding .undefinedFlags ] }
  | .alignment =>
    { kind := requires invalid
      text := "the alignment of unaligned. is 1, 2 or 4"
      sources :=
        [ .text (std .III [2, 5] "Description, paragraph 2 (\"The value of alignment shall be 1, 2, or 4\")") ] }
  | .noVerifiable =>
    { kind := requires unverifiable
      text := "no. does not stand on the instruction"
      sources :=
        [ .text (std .III [2, 2] "Verifiability (\"Verifiable IL does not permit the use of no.\")")
        , .text (std .III [2, 2] "Description, paragraph 1, last sentence (\"This instruction is not verifiable.\")") ] }
  | .transparent =>
    { kind := defines
      text := "no., unaligned. and volatile. change nothing in what the instruction asks of the stack \
        or leaves on it"
      sources :=
        [ .text (std .III [2, 6] "Stack Transition")
        , .text (std .III [2, 5] "Stack Transition")
        , .text (std .III [2, 2] "Description, paragraph 1, sentence 1")
        , .text (std .III [1, 7, 1] "paragraph 4 (a prefixed instruction is one instruction)")
        , .finding .diagram
        , .finding .alignmentDuty
        , .finding .unmanagedGloss ]
      leftOut := some "What the prefixes change when the instruction is run: a fault check that may be \
        skipped, the alignment assumed, and the ordering of memory accesses." }
  | .record =>
    { kind := defines
      text := "the rule for the instruction is told whether tail., readonly. and constrained. stand on \
        it, and the type that the operand of constrained. names"
      sources :=
        [ .text (std .III [2, 1] "Verifiability")
        , .text constrainedAmended
        , .text (std .III [2, 3] "Description, item 2")
        , .text (std .III [2, 4] "Correctness and Verifiability")
        , .text (std .III [1, 7, 1] "paragraph 4 (a prefixed instruction is one instruction)") ] }

instance : Clauses Clause FindingId where
  info := Clause.info
  all :=
    [ .permitted .constrained, .once .constrained, .permitted .no, .once .no
    , .permitted .readonly, .once .readonly, .permitted .tail, .once .tail
    , .permitted .unaligned, .once .unaligned, .permitted .volatile, .once .volatile
    , .together, .thisType, .flags, .alignment, .noVerifiable, .transparent, .record ]

/-! ## The lines, and the rule for the list alone -/

section
variable {D σ : Type}

/-- The two lines for one kind of prefix, in front of a shape. -/
def kindShape (emb : Clause → D) (k : Kind) (rest : Shape D) : Shape D :=
  .test (emb (.permitted k)) <|
  .test (emb (.once k)) <|
  rest

/-- The lines on the list of prefixes, in front of a shape. It is the same whatever the prefixes. -/
def linesShape (emb : Clause → D) (rest : Shape D) : Shape D :=
  kindShape emb .constrained <|
  kindShape emb .no <|
  kindShape emb .readonly <|
  kindShape emb .tail <|
  kindShape emb .unaligned <|
  kindShape emb .volatile <|
  .test (emb .together) <|
  .test (emb .thisType) <|
  .test (emb .flags) <|
  .test (emb .alignment) <|
  .test (emb .noVerifiable) <|
  .note (emb .transparent) <|
  rest

/-- The two lines for one kind of prefix: every prefix of the kind may precede the instruction, and
there is no more than one. -/
def kindLines (emb : Clause → D) (k : Kind) (ps : List Prefix) (f : Follower) {rest : Shape D}
    (next : Rule D σ rest) : Rule D σ (kindShape emb k rest) :=
  .test (emb (.permitted k)) (∀ q ∈ ps, kind q = k → mayPrecede f q = true) <|
  .test (emb (.once k)) (count k ps ≤ 1) <|
  next

/-- The lines on the list of prefixes `ps` that stands on an instruction of the family `f`, in front of
any rule. `emb`: the caller's name for each clause; `resolve`: what a type token names. -/
def lines (emb : Clause → D) (resolve : Nat → Option Ty) (ps : List Prefix) (f : Follower)
    {rest : Shape D} (next : Rule D σ rest) : Rule D σ (linesShape emb rest) :=
  kindLines emb .constrained ps f <|
  kindLines emb .no ps f <|
  kindLines emb .readonly ps f <|
  kindLines emb .tail ps f <|
  kindLines emb .unaligned ps f <|
  kindLines emb .volatile ps f <|
  .test (emb .together) (Together ps) <|
  .test (emb .thisType) (∀ q ∈ ps, resolves resolve q = true) <|
  .test (emb .flags) (∀ q ∈ ps, flagsDefined q = true) <|
  .test (emb .alignment) (∀ q ∈ ps, aligned q = true) <|
  .test (emb .noVerifiable) (∀ q ∈ ps, kind q ≠ .no) <|
  .note (emb .transparent) <|
  next

/-- **With no prefix the lines ask nothing.** The rule behind them runs as it would alone. -/
theorem lines_nil (emb : Clause → D) (resolve : Nat → Option Ty) (f : Follower) {rest : Shape D}
    (next : Rule D σ rest) : (lines emb resolve [] f next).run = next.run := by
  simp [lines, kindLines, Rule.run, count, Together]

end

def shape : Shape Clause := linesShape id (.done .record)

/-- The rule for the list alone: the lines, and then the record. -/
def rule (resolve : Nat → Option Ty) (ps : List Prefix) (f : Follower) :
    Rule Clause Prefixed shape :=
  lines id resolve ps f <|
  .done Clause.record (record resolve ps)

/-! ## Checks on the form -/

theorem findingsHaveReadings : Codicil.findingsHaveReadings FindingId = true := by decide
theorem rulingsChooseAReading : Codicil.rulingsChooseAReading FindingId = true := by decide

/-- Every clause stands on one line of the rule for the list, and every line has a clause. -/
theorem eachClauseOnce :
    ((Clauses.all (C := Clause)).all fun c => shape.clauses.count c == 1) = true := by decide
theorem noStrayClause :
    (shape.clauses.all fun c => (Clauses.all (C := Clause)).contains c) = true := by decide
/-- Every clause of the group has a source. -/
theorem sourced :
    ((Clauses.all (C := Clause)).all fun c => !(Clauses.info c).sources.isEmpty) = true := by
  decide
theorem wellKinded : shape.wellKinded = true := by decide
/-- Every finding of the group is cited by one of its clauses. -/
theorem findingsCited :
    ((Findings.all (F := FindingId)).all fun x =>
      (Clauses.all (C := Clause)).any fun c => (Clauses.findingsOf c).contains x) = true := by decide
/-- No clause of the list needs another. -/
theorem crossVerdict : shape.crossVerdict = [] := by decide

/-- What the definitions of this module rest on. -/
def prefixesStated : List (Stated FindingId) :=
  [ { declarations :=
        [ "Codicil.Prefixes.MayPrecede", "Codicil.Prefixes.mayPrecede"
        , "Codicil.Prefixes.mayPrecede_iff", "Codicil.Prefixes.Check", "Codicil.Prefixes.names"
        , "Codicil.Prefixes.CheckOn", "Codicil.Prefixes.checkOn", "Codicil.Prefixes.checkOn_iff" ]
      defines := "which instruction of the slice each prefix may precede"
      cites :=
        [ std .III [2, 1] "Correctness, sentence 1, and Description, sentence 1"
        , constrainedAmended
        , std .III [2, 2] "Description, the three checks and their lists; Correctness"
        , std .III [2, 3] "Description, sentence 1"
        , std .III [2, 4] "Description, sentence 1"
        , std .III [2, 5] "Description, last paragraph before the note"
        , std .III [2, 6] "Description, paragraph 2" ]
      findings := [ .shallOrShould, .checkLists, .typecheckStelem, .readonlyCallvirt ]
      leftOut := some "The instructions that a list names and the slice does not have." }
  , { declarations :=
        [ "Codicil.Prefixes.Together", "Codicil.Prefixes.combined", "Codicil.Prefixes.count"
        , "Codicil.Prefixes.arranged_iff" ]
      defines := "which prefixes may stand together on one instruction"
      cites :=
        [ std .III [2, 5] "Description, last paragraph before the note, sentence 1"
        , std .III [2, 6] "Description, paragraph 2, sentence 1"
        , std .III [2] "paragraph 1" ]
      findings := [ .repeated, .together ] }
  , { declarations :=
        [ "Codicil.Prefixes.record", "Codicil.Prefixes.Prefixed"
        , "Codicil.Prefixes.Prefixed.thisType", "Codicil.Prefixes.resolves"
        , "Codicil.Prefixes.flagsDefined", "Codicil.Prefixes.aligned" ]
      defines := "what a list of prefixes tells the rule for the instruction, and which operands of a \
        prefix are defined"
      cites :=
        [ std .III [2, 1] "Correctness, sentence 2"
        , std .III [2, 2] "Description"
        , std .III [2, 3] "Description, item 2"
        , std .III [2, 4] "Correctness and Verifiability"
        , std .III [2, 5] "Description, paragraph 2" ]
      findings := [ .noFlags, .undefinedFlags, .implementorToken ] } ]

theorem statedSourced : Stated.allSourced prefixesStated = true := by decide

/-! ## Examples

They run the rule for the list alone. Lean's kernel checks each by evaluation. A passing example shows
only that the checker agrees with what its author expected. -/

namespace Examples

/-- The type token 1 names int32, and no other names a type. -/
def resolve (t : Nat) : Option Ty := if t = 1 then some (.integer .w32 false) else none

def run (ps : List Prefix) (f : Follower) : Result Clause Prefixed := (rule resolve ps f).run

-- No prefix, on any instruction of the slice: accepted, and the record is empty.
example : Follower.all.all (fun f => decide (run [] f = .ok {})) = true := by decide

-- Each prefix alone, where it may stand.
example : run [.constrained 1] .call = .ok { constrained := some (some (.integer .w32 false)) } := by decide
example : run [.constrained 1] .callvirt = .ok { constrained := some (some (.integer .w32 false)) } := by
  decide
example : run [.readonly] .call = .ok { readonly := true } := by decide
example : run [.readonly] .callvirt = .ok { readonly := true } := by decide
example : run [.tail] .call = .ok { tail := true } := by decide
example : run [.tail] .callvirt = .ok { tail := true } := by decide
example : run [.unaligned 1] .ldind = .ok {} := by decide
example : run [.volatile] .ldind = .ok {} := by decide

/-- The instructions of the slice on which a prefix fails no clause but the one that says no. is not
verifiable. -/
def standsOn (q : Prefix) : List Follower :=
  Follower.all.filter fun f => (run [q] f).failed.all (· == .noVerifiable)

-- Over the whole slice, the instructions that each prefix may precede.
example : standsOn (.constrained 1) = [.call, .callvirt] := by decide
example : standsOn .readonly = [.call, .callvirt] := by decide
example : standsOn .tail = [.call, .callvirt] := by decide
example : standsOn (.unaligned 2) = [.stfld, .ldobj, .ldind, .stind] := by decide
example : standsOn .volatile = [.ldsfld, .stfld, .ldobj, .ldind, .stind] := by decide
example : standsOn (.no 1) = [] := by decide
example : standsOn (.no 2) = [.stelem] := by decide
example : standsOn (.no 4) = [.stfld, .stelem, .callvirt] := by decide
example : standsOn (.no 6) = [.stelem] := by decide
example : standsOn (.no 0) = [] := by decide

-- A prefix on an instruction it may not precede: invalid. For volatile. that is the working choice of
-- finding F-002.
example : (run [.constrained 1] .newobj).failed = [.permitted .constrained] := by decide
example : (run [.constrained 1] .newobj).verdict? = some .invalid := by decide
example : (run [.readonly] .ldobj).failed = [.permitted .readonly] := by decide
example : (run [.readonly] .ldobj).verdict? = some .invalid := by decide
example : (run [.tail] .newobj).failed = [.permitted .tail] := by decide
example : (run [.tail] .newobj).verdict? = some .invalid := by decide
example : (run [.unaligned 1] .ldsfld).failed = [.permitted .unaligned] := by decide
example : (run [.unaligned 1] .ldsfld).verdict? = some .invalid := by decide
example : (run [.volatile] .stelem).failed = [.permitted .volatile] := by decide
example : (run [.volatile] .stelem).verdict? = some .invalid := by decide
example : (run [.volatile] .stelem).restsOn shape = [.shallOrShould] := by decide

-- A repeated prefix (F-003): invalid, each of the six.
example : (run [.constrained 1, .constrained 1] .callvirt).failed = [.once .constrained] := by decide
example : (run [.no 4, .no 4] .callvirt).failed = [.once .no, .noVerifiable] := by decide
example : (run [.readonly, .readonly] .call).failed = [.once .readonly] := by decide
example : (run [.tail, .tail] .call).failed = [.once .tail] := by decide
example : (run [.unaligned 1, .unaligned 2] .ldind).failed = [.once .unaligned] := by decide
example : (run [.volatile, .volatile] .ldind).failed = [.once .volatile] := by decide
example : (run [.volatile, .volatile] .ldind).verdict? = some .invalid := by decide
example : (run [.volatile, .volatile] .ldind).restsOn shape = [.repeated] := by decide

-- unaligned. and volatile. in both orders: accepted. With a third prefix: invalid.
example : run [.unaligned 2, .volatile] .stind = .ok {} := by decide
example : run [.volatile, .unaligned 2] .stind = .ok {} := by decide
example : (run [.unaligned 2, .volatile, .unaligned 2] .stind).failed = [.once .unaligned] := by decide

-- Any other two (F-026): invalid, in either order.
example : (run [.tail, .constrained 1] .callvirt).failed = [.together] := by decide
example : (run [.constrained 1, .tail] .callvirt).failed = [.together] := by decide
example : (run [.tail, .constrained 1] .callvirt).verdict? = some .invalid := by decide
example : (run [.tail, .constrained 1] .callvirt).restsOn shape = [.together] := by decide
example : (run [.readonly, .tail] .call).failed = [.together] := by decide
example : (run [.no 4, .volatile] .stfld).failed = [.together, .noVerifiable] := by decide

-- An operand of constrained. that names no type: invalid. The record still has the prefix, and no type.
example : (run [.constrained 2] .callvirt).failed = [.thisType] := by decide
example : (run [.constrained 2] .callvirt).verdict? = some .invalid := by decide
example : (record resolve [.constrained 2]).constrained = some none := by decide
example : (record resolve [.constrained 2]).thisType = none := by decide
example : (record resolve [.constrained 1]).thisType = some (.integer .w32 false) := by decide
example : (record resolve [.readonly]).constrained = none := by decide

-- no. is never verifiable. A check on an instruction that is not on its list is invalid (F-262), and
-- so is typecheck on stelem.ref (F-263).
example : (run [.no 4] .callvirt).failed = [.noVerifiable] := by decide
example : (run [.no 4] .callvirt).verdict? = some .unverifiable := by decide
-- The record carries nothing for no., unaligned. and volatile.
example : [Prefix.no 4, .unaligned 1, .volatile].all (fun q => decide (record resolve [q] = {})) = true := by
  decide
example : (run [.no 2] .stfld).failed = [.permitted .no, .noVerifiable] := by decide
example : (run [.no 1] .callvirt).failed = [.permitted .no, .noVerifiable] := by decide
example : (run [.no 1] .callvirt).verdict? = some .invalid := by decide
example : (run [.no 1] .stelem).failed = [.permitted .no, .noVerifiable] := by decide
example : (run [.no 7] .stelem).failed = [.permitted .no, .noVerifiable] := by decide

-- The flags 0 (F-260): invalid on every instruction. The flags 8 (F-261): invalid.
example : (run [.no 0] .callvirt).failed = [.flags, .noVerifiable] := by decide
example : (run [.no 0] .callvirt).verdict? = some .invalid := by decide
example : (run [.no 0] .add).failed = [.flags, .noVerifiable] := by decide
example : (run [.no 0] .add).verdict? = some .invalid := by decide
example : (run [.no 8] .callvirt).failed = [.flags, .noVerifiable] := by decide
example : (run [.no 8] .callvirt).verdict? = some .invalid := by decide

-- The alignment, on both sides of each allowed value.
example : ([0, 1, 2, 3, 4, 5, 8].map fun a => (run [.unaligned a] .ldind).failed)
    = [[.alignment], [], [], [.alignment], [], [.alignment], [.alignment]] := by decide
example : (run [.unaligned 3] .ldind).verdict? = some .invalid := by decide

-- Every condition that fails is reported.
example : (run [.no 9, .tail] .ldobj).failed
    = [.permitted .no, .permitted .tail, .together, .flags, .noVerifiable] := by decide

-- What an accepted list rests on: the findings with a reading that would reject it.
example : (run [.volatile] .ldind).restsOn shape = [.diagram, .alignmentDuty, .unmanagedGloss] := by
  decide

end Examples

end Codicil.Prefixes
