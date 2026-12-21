import Codicil.Exceptions.Regions

/-!
# When an exception table is well formed

The conditions the standard puts on a method's exception table as a whole: on
each entry, on each pair of entries, and on the order of the entries. Each is
written as a proposition and as a `Bool` function, with a proof that the two
agree, and has a `Stated` record giving its sources and what a failure makes the
method.

Sources searched: §I.12.4.2 (paragraph 2), §I.12.4.2.5, §I.12.4.2.7, §II.19 to
§II.19.6, §III.1.7.1 to §III.1.7.3, §III.3.34. The augments document amends none
of these sections.

What a failure makes the method: §III.1.7.3 says "It is invalid" for one of these
conditions; for the others the text does not say (F-068), and the working choice,
which both authors took, is *invalid*.

Two conditions are on the instructions inside a filter, given which instructions
are endfilter: that the filter's lexically last instruction is endfilter
(`FilterEndsWithEndfilter`) and that it has only one endfilter
(`SingleEndfilter`). The rule for an endfilter instruction (`EndfilterSource`, in
`Codicil/Exceptions/Flow.lean`) states the first again, of the instruction.
§I.12.4.2.8.1 (no filter or handler at the beginning of a method) is a rule on fall
through, and is with the rules of control flow.

Reconciled from two drafts; the text follows author 1's. `SingleEndfilter` comes
from author 2's draft, where it was a condition on the table; author 1 reached it
only through the rule for endfilter.
-/

namespace Codicil.Exceptions

open Codicil

variable {Tok : Type}

/-! ## Pairwise disjointness of a list of regions -/

/-- The regions of the list are pairwise disjoint. -/
def PairwiseDisjoint : List Region → Prop
  | [] => True
  | r :: rs => (∀ s ∈ rs, Disjoint r s) ∧ PairwiseDisjoint rs

/-- `PairwiseDisjoint`, computed. -/
def pairwiseDisjoint : List Region → Bool
  | [] => true
  | r :: rs => (rs.all fun s => !overlaps r s) && pairwiseDisjoint rs

theorem pairwiseDisjoint_iff (l : List Region) : pairwiseDisjoint l = true ↔ PairwiseDisjoint l := by
  induction l with
  | nil => simp [pairwiseDisjoint, PairwiseDisjoint]
  | cons r rs ih =>
    simp [pairwiseDisjoint, PairwiseDisjoint, ih, overlaps_eq_false_iff]

/-! ## Conditions on each entry -/

/-- The regions an entry has: its protected block, its filter if it has a
filterstart, and its handler region. -/
def Entry.regionsPresent (e : Entry Tok) : List Region :=
  e.tryRegion :: ((if e.hasFilter then [e.filterRegion] else []) ++ [e.handlerRegion])

/-- Each region begins at the address of an instruction (§I.12.4.2.7, paragraph 5;
§III.1.7.3, sentence 2: "The starting address of a protected block, filter clause,
or handler shall be a valid branch target as specified in §III.1.7.2."). -/
def BeginsOnInstruction (c : Code) (e : Entry Tok) : Prop :=
  ∀ r ∈ e.regionsPresent, r.start ∈ c.starts

/-- `BeginsOnInstruction`, computed. -/
def beginsOnInstruction (c : Code) (e : Entry Tok) : Bool :=
  e.regionsPresent.all fun r => c.starts.contains r.start

theorem beginsOnInstruction_iff (c : Code) (e : Entry Tok) :
    beginsOnInstruction c e = true ↔ BeginsOnInstruction c e := by
  simp [beginsOnInstruction, BeginsOnInstruction]

/-- Each region ends on an instruction boundary: its end is the address of an
instruction, or the end of the instruction block (§I.12.4.2.7, paragraph 5;
§III.1.7.3, sentence 3; F-064). -/
def EndsOnBoundary (c : Code) (e : Entry Tok) : Prop :=
  ∀ r ∈ e.regionsPresent, r.stop ∈ c.starts ∨ r.stop = c.size

/-- `EndsOnBoundary`, computed. -/
def endsOnBoundary (c : Code) (e : Entry Tok) : Bool :=
  e.regionsPresent.all fun r => c.starts.contains r.stop || r.stop == c.size

theorem endsOnBoundary_iff (c : Code) (e : Entry Tok) :
    endsOnBoundary c e = true ↔ EndsOnBoundary c e := by
  simp [endsOnBoundary, EndsOnBoundary]

/-- The protected block and the handler region each contain an instruction
(F-065). A lookup; it is decidable. -/
def NonEmpty (e : Entry Tok) : Prop := 0 < e.tryLength ∧ 0 < e.handlerLength

instance (e : Entry Tok) : Decidable (NonEmpty e) := by unfold NonEmpty; infer_instance

/-- "If an exception entry contains a filterstart, then filterstart strictly
precedes handlerstart." (§I.12.4.2.7, paragraph 3, sentence 1; also §II.19.4.) -/
def FilterPrecedesHandler (e : Entry Tok) : Prop :=
  ∀ fs, e.handler.filterStart? = some fs → fs < e.handlerStart

/-- `FilterPrecedesHandler`, computed. -/
def filterPrecedesHandler (e : Entry Tok) : Bool :=
  match e.handler.filterStart? with
  | some fs => decide (fs < e.handlerStart)
  | none => true

theorem filterPrecedesHandler_iff (e : Entry Tok) :
    filterPrecedesHandler e = true ↔ FilterPrecedesHandler e := by
  unfold filterPrecedesHandler FilterPrecedesHandler
  cases e.handler.filterStart? <;> simp

/-- "The lexically last instruction in the filter must be endfilter."
(§I.12.4.2.7, paragraph 3, sentence 3; §III.3.34, Description.) `isEndfilter a`
says whether the instruction at `a` is endfilter; it is given. The last
instruction of the filter is the instruction start, within the filter, that no
other instruction start within the filter follows. -/
def FilterEndsWithEndfilter (c : Code) (isEndfilter : Nat → Bool) (e : Entry Tok) : Prop :=
  ∀ fs, e.handler.filterStart? = some fs →
    ∃ s ∈ c.starts, fs ≤ s ∧ s < e.handlerStart ∧ isEndfilter s = true ∧
      ∀ s' ∈ c.starts, fs ≤ s' → s' < e.handlerStart → s' ≤ s

/-- `FilterEndsWithEndfilter`, computed. -/
def filterEndsWithEndfilter (c : Code) (isEndfilter : Nat → Bool) (e : Entry Tok) : Bool :=
  match e.handler.filterStart? with
  | some fs =>
    c.starts.any fun s => decide (fs ≤ s ∧ s < e.handlerStart) && isEndfilter s &&
      c.starts.all fun s' => !decide (fs ≤ s' ∧ s' < e.handlerStart) || decide (s' ≤ s)
  | none => true

theorem filterEndsWithEndfilter_iff (c : Code) (isEndfilter : Nat → Bool) (e : Entry Tok) :
    filterEndsWithEndfilter c isEndfilter e = true ↔ FilterEndsWithEndfilter c isEndfilter e := by
  unfold filterEndsWithEndfilter FilterEndsWithEndfilter
  cases e.handler.filterStart? with
  | none => simp
  | some fs =>
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Option.some.injEq,
      forall_eq']
    constructor
    · rintro ⟨s, hs, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩
      refine ⟨s, hs, h1, h2, h3, fun s' hs' h5 h6 => ?_⟩
      exact (h4 s' hs').resolve_left (fun h => h ⟨h5, h6⟩)
    · rintro ⟨s, hs, h1, h2, h3, h4⟩
      refine ⟨s, hs, ⟨⟨⟨h1, h2⟩, h3⟩, fun s' hs' => ?_⟩⟩
      by_cases h : fs ≤ s' ∧ s' < e.handlerStart
      · exact .inr (h4 s' hs' h.1 h.2)
      · exact .inl h

/-- A filter has only one endfilter: "The endfilter shall be the (lexically) last
instruction in the filter's code block (hence there can only be one endfilter for
any single filter block)." (§III.3.34, Description.) Every instruction start within
the filter that is an endfilter is one that no other instruction start within the
filter follows. From author 2's draft. -/
def SingleEndfilter (c : Code) (isEndfilter : Nat → Bool) (e : Entry Tok) : Prop :=
  ∀ fs, e.handler.filterStart? = some fs →
    ∀ s ∈ c.starts, fs ≤ s → s < e.handlerStart → isEndfilter s = true →
      ∀ s' ∈ c.starts, fs ≤ s' → s' < e.handlerStart → s' ≤ s

/-- `SingleEndfilter`, computed. -/
def singleEndfilter (c : Code) (isEndfilter : Nat → Bool) (e : Entry Tok) : Bool :=
  match e.handler.filterStart? with
  | some fs =>
    c.starts.all fun s => !(decide (fs ≤ s ∧ s < e.handlerStart) && isEndfilter s) ||
      c.starts.all fun s' => !decide (fs ≤ s' ∧ s' < e.handlerStart) || decide (s' ≤ s)
  | none => true

theorem singleEndfilter_iff (c : Code) (isEndfilter : Nat → Bool) (e : Entry Tok) :
    singleEndfilter c isEndfilter e = true ↔ SingleEndfilter c isEndfilter e := by
  unfold singleEndfilter SingleEndfilter
  cases e.handler.filterStart? with
  | none => simp
  | some fs =>
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, decide_eq_true_eq, Option.some.injEq, forall_eq']
    constructor
    · intro h s hs h1 h2 h3 s' hs' h5 h6
      rcases h s hs with (h4 | h4) | h4
      · exact absurd ⟨h1, h2⟩ h4
      · simp [h3] at h4
      · exact (h4 s' hs').resolve_left (fun h => h ⟨h5, h6⟩)
    · intro h s hs
      by_cases hr : fs ≤ s ∧ s < e.handlerStart
      · by_cases he : isEndfilter s = true
        · refine .inr fun s' hs' => ?_
          by_cases h' : fs ≤ s' ∧ s' < e.handlerStart
          · exact .inr (h s hs hr.1 hr.2 he s' hs' h'.1 h'.2)
          · exact .inl h'
        · exact .inl (.inr (by simpa using he))
      · exact .inl (.inl hr)

/-- "No two regions (protected block, filter, handler region) of a single exception
entry may overlap with one another." (§I.12.4.2.7, paragraph 4.) -/
def RegionsOfEntryDisjoint (e : Entry Tok) : Prop := PairwiseDisjoint e.regions

/-- The conditions on one entry. -/
def EntryWellFormed (c : Code) (isEndfilter : Nat → Bool) (e : Entry Tok) : Prop :=
  BeginsOnInstruction c e ∧ EndsOnBoundary c e ∧ NonEmpty e ∧ FilterPrecedesHandler e ∧
    FilterEndsWithEndfilter c isEndfilter e ∧ SingleEndfilter c isEndfilter e ∧
    RegionsOfEntryDisjoint e

/-- `EntryWellFormed`, computed. -/
def entryWellFormed (c : Code) (isEndfilter : Nat → Bool) (e : Entry Tok) : Bool :=
  beginsOnInstruction c e && endsOnBoundary c e && decide (NonEmpty e) &&
    filterPrecedesHandler e && filterEndsWithEndfilter c isEndfilter e &&
    singleEndfilter c isEndfilter e && pairwiseDisjoint e.regions

theorem entryWellFormed_iff (c : Code) (isEndfilter : Nat → Bool) (e : Entry Tok) :
    entryWellFormed c isEndfilter e = true ↔ EntryWellFormed c isEndfilter e := by
  simp only [entryWellFormed, EntryWellFormed, Bool.and_eq_true, beginsOnInstruction_iff,
    endsOnBoundary_iff, decide_eq_true_eq, filterPrecedesHandler_iff,
    filterEndsWithEndfilter_iff, singleEndfilter_iff, pairwiseDisjoint_iff,
    RegionsOfEntryDisjoint, and_assoc]

/-! ## Conditions on each pair of entries

"For every pair of exception entries in an exception set, one of the following
must be true" (§I.12.4.2.7, paragraph 6). -/

/-- They nest, `e1` inside `e2`: "all three regions of one entry shall be within a
single region of the other entry, with the further restriction that the enclosing
region shall not be a filter." (§I.12.4.2.7, paragraph 6, bullet 1.) The enclosing
region is therefore the protected block or the handler region of `e2`. An absent
filter is the empty region, which is within every region (F-067). §III.3.34 says the
same of a filter: "It is not valid to embed a try block within a filter block." -/
def NestsWithin (e1 e2 : Entry Tok) : Prop :=
  ∃ r ∈ [e2.tryRegion, e2.handlerRegion], ∀ x ∈ e1.regions, RegionWithin x r

/-- `NestsWithin`, computed. -/
def nestsWithin (e1 e2 : Entry Tok) : Bool :=
  [e2.tryRegion, e2.handlerRegion].any fun r => e1.regions.all fun x => regionWithin x r

theorem nestsWithin_iff (e1 e2 : Entry Tok) : nestsWithin e1 e2 = true ↔ NestsWithin e1 e2 := by
  simp only [nestsWithin, NestsWithin, List.any_eq_true, List.all_eq_true, regionWithin_iff]

/-- They are disjoint: "all six regions of the two entries are pairwise-disjoint (no
addresses overlap)." (§I.12.4.2.7, paragraph 6, bullet 2.) -/
def EntriesDisjoint (e1 e2 : Entry Tok) : Prop := PairwiseDisjoint (e1.regions ++ e2.regions)

/-- The handler is a catch handler or a filtered handler. A lookup; it is decidable. -/
def Entry.IsCatchOrFiltered (e : Entry Tok) : Prop :=
  e.handler.kind = .catch ∨ e.handler.kind = .filtered

instance (e : Entry Tok) : Decidable e.IsCatchOrFiltered := by
  unfold Entry.IsCatchOrFiltered; infer_instance

/-- They mutually protect: "the protected blocks are the same and the other regions
are pairwise-disjoint. In this case, all handlers shall be either catch handlers or
filtered handlers." (§I.12.4.2.7, paragraph 6, bullet 3; F-062.) "The same" is read
as the same region: the same trystart and trylength. -/
def MutuallyProtect (e1 e2 : Entry Tok) : Prop :=
  e1.tryRegion = e2.tryRegion ∧
    PairwiseDisjoint [e1.filterRegion, e1.handlerRegion, e2.filterRegion, e2.handlerRegion] ∧
    e1.IsCatchOrFiltered ∧ e2.IsCatchOrFiltered

/-- `MutuallyProtect`, computed. -/
def mutuallyProtect (e1 e2 : Entry Tok) : Bool :=
  decide (e1.tryRegion = e2.tryRegion) &&
    pairwiseDisjoint [e1.filterRegion, e1.handlerRegion, e2.filterRegion, e2.handlerRegion] &&
    decide e1.IsCatchOrFiltered && decide e2.IsCatchOrFiltered

theorem mutuallyProtect_iff (e1 e2 : Entry Tok) :
    mutuallyProtect e1 e2 = true ↔ MutuallyProtect e1 e2 := by
  simp only [mutuallyProtect, MutuallyProtect, Bool.and_eq_true, decide_eq_true_eq,
    pairwiseDisjoint_iff, and_assoc]

/-- The pair nests (one way or the other), is disjoint, or mutually protects. -/
def PairAllowed (e1 e2 : Entry Tok) : Prop :=
  NestsWithin e1 e2 ∨ NestsWithin e2 e1 ∨ EntriesDisjoint e1 e2 ∨ MutuallyProtect e1 e2

/-- `PairAllowed`, computed. -/
def pairAllowed (e1 e2 : Entry Tok) : Bool :=
  nestsWithin e1 e2 || nestsWithin e2 e1 || pairwiseDisjoint (e1.regions ++ e2.regions) ||
    mutuallyProtect e1 e2

theorem pairAllowed_iff (e1 e2 : Entry Tok) : pairAllowed e1 e2 = true ↔ PairAllowed e1 e2 := by
  simp only [pairAllowed, PairAllowed, Bool.or_eq_true, nestsWithin_iff, pairwiseDisjoint_iff,
    mutuallyProtect_iff, EntriesDisjoint, or_assoc]

/-! ## Conditions on the table as a whole -/

/-- The pairs of a list, each pair once, the earlier element first. "Every pair of
exception entries" is read over pairs of distinct positions in the table. -/
def pairs {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ pairs xs

/-- Every pair of entries nests, is disjoint, or mutually protects. -/
def EveryPairAllowed (t : Table Tok) : Prop := ∀ p ∈ pairs t, PairAllowed p.1 p.2

/-- `EveryPairAllowed`, computed. -/
def everyPairAllowed (t : Table Tok) : Bool := (pairs t).all fun p => pairAllowed p.1 p.2

theorem everyPairAllowed_iff (t : Table Tok) : everyPairAllowed t = true ↔ EveryPairAllowed t := by
  simp [everyPairAllowed, EveryPairAllowed, pairAllowed_iff]

/-- "If handlers are nested, the most deeply nested try blocks shall come before the
try blocks that enclose them." (§I.12.4.2.5, "Some things to notice", bullet 1;
F-069.) No entry's protected block lies within, and differs from, the protected
block of an entry that comes before it. -/
def InnerTryBlocksFirst (t : Table Tok) : Prop :=
  ∀ p ∈ pairs t, ¬ (RegionWithin p.2.tryRegion p.1.tryRegion ∧ p.2.tryRegion ≠ p.1.tryRegion)

/-- `InnerTryBlocksFirst`, computed. -/
def innerTryBlocksFirst (t : Table Tok) : Bool :=
  (pairs t).all fun p =>
    !(regionWithin p.2.tryRegion p.1.tryRegion && decide (p.2.tryRegion ≠ p.1.tryRegion))

theorem innerTryBlocksFirst_iff (t : Table Tok) :
    innerTryBlocksFirst t = true ↔ InnerTryBlocksFirst t := by
  simp only [innerTryBlocksFirst, InnerTryBlocksFirst, List.all_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, Decidable.not_not]
  constructor
  · intro h p hp ⟨h1, h2⟩
    rcases h p hp with h3 | h3
    · rw [← regionWithin_iff] at h1; simp [h1] at h3
    · exact h2 h3
  · intro h p hp
    by_cases h1 : regionWithin p.2.tryRegion p.1.tryRegion = true
    · exact .inr (Decidable.byContradiction fun h2 => h p hp ⟨(regionWithin_iff _ _).1 h1, h2⟩)
    · exact .inl (by simpa using h1)

/-- "No two handlers (fault, filter, catch, or finally) can have the same starting
address." (§II.19, paragraph 2, sentence 1; F-070.) -/
def HandlerStartsDistinct (t : Table Tok) : Prop :=
  ∀ p ∈ pairs t, p.1.handlerStart ≠ p.2.handlerStart

/-- `HandlerStartsDistinct`, computed. -/
def handlerStartsDistinct (t : Table Tok) : Bool :=
  (pairs t).all fun p => p.1.handlerStart != p.2.handlerStart

theorem handlerStartsDistinct_iff (t : Table Tok) :
    handlerStartsDistinct t = true ↔ HandlerStartsDistinct t := by
  simp [handlerStartsDistinct, HandlerStartsDistinct]

/-! ## Well formed -/

/-- A method's exception table is well formed: every entry satisfies the
conditions on an entry, every pair the condition on a pair, and the table the
conditions on order and on handler starts. -/
def WellFormed (c : Code) (isEndfilter : Nat → Bool) (t : Table Tok) : Prop :=
  (∀ e ∈ t, EntryWellFormed c isEndfilter e) ∧ EveryPairAllowed t ∧ InnerTryBlocksFirst t ∧
    HandlerStartsDistinct t

/-- `WellFormed`, computed. -/
def wellFormed (c : Code) (isEndfilter : Nat → Bool) (t : Table Tok) : Bool :=
  t.all (entryWellFormed c isEndfilter) && everyPairAllowed t && innerTryBlocksFirst t &&
    handlerStartsDistinct t

theorem wellFormed_iff (c : Code) (isEndfilter : Nat → Bool) (t : Table Tok) :
    wellFormed c isEndfilter t = true ↔ WellFormed c isEndfilter t := by
  simp only [wellFormed, WellFormed, Bool.and_eq_true, List.all_eq_true, entryWellFormed_iff,
    everyPairAllowed_iff, innerTryBlocksFirst_iff, handlerStartsDistinct_iff, and_assoc]

/-- The conditions on the table, by name, for reporting. -/
inductive Condition where
  | beginsOnInstruction | endsOnBoundary | nonEmpty | filterPrecedesHandler
  | filterEndsWithEndfilter | singleEndfilter | regionsOfEntryDisjoint | pairAllowed
  | innerTryBlocksFirst | handlerStartsDistinct
  deriving DecidableEq, Repr

/-- Every condition on the table that it fails, each once, in the order above. -/
def failedConditions (c : Code) (isEndfilter : Nat → Bool) (t : Table Tok) : List Condition :=
  [ (.beginsOnInstruction, t.all (beginsOnInstruction c))
  , (.endsOnBoundary, t.all (endsOnBoundary c))
  , (.nonEmpty, t.all fun e => decide (NonEmpty e))
  , (.filterPrecedesHandler, t.all filterPrecedesHandler)
  , (.filterEndsWithEndfilter, t.all (filterEndsWithEndfilter c isEndfilter))
  , (.singleEndfilter, t.all (singleEndfilter c isEndfilter))
  , (.regionsOfEntryDisjoint, t.all fun e => pairwiseDisjoint e.regions)
  , (.pairAllowed, everyPairAllowed t)
  , (.innerTryBlocksFirst, innerTryBlocksFirst t)
  , (.handlerStartsDistinct, handlerStartsDistinct t) ].filterMap fun (k, ok) =>
    if ok then none else some k

/-! ## Sources -/

def wellFormedStated : List (Stated FindingId) :=
  [ { declarations := ["Codicil.Exceptions.BeginsOnInstruction", "Codicil.Exceptions.Entry.regionsPresent"]
      defines := "each region begins at the address of an instruction"
      cites :=
        [ std .I [12, 4, 2, 7] "paragraph 5 (“Each region must begin and end on an instruction \
            boundary.”)"
        , std .III [1, 7, 3] "sentence 2 (“The starting address of a protected block, filter \
            clause, or handler shall be a valid branch target as specified in §III.1.7.2.”)"
        , std .III [1, 7, 2] "paragraph 1, sentences 1 and 2" ]
      findings := [.tableVerdict]
      onFail := some .invalid }
  , { declarations := ["Codicil.Exceptions.EndsOnBoundary"]
      defines := "each region ends at the address of an instruction or at the end of the code"
      cites :=
        [ std .I [12, 4, 2, 7] "paragraph 5"
        , std .III [1, 7, 3] "sentence 3 (“It is invalid for a protected block, filter clause, \
            or handler to end without forming a complete last instruction.”)" ]
      findings := [.boundaryAtEnd]
      onFail := some .invalid }
  , { declarations := ["Codicil.Exceptions.NonEmpty"]
      defines := "the protected block and the handler region are not empty"
      cites :=
        [ std .I [12, 4, 2, 7] "paragraph 1, sentences 1 and 3"
        , std .III [1, 7, 3] "sentence 3" ]
      findings := [.emptyRegions, .tableVerdict]
      onFail := some .invalid }
  , { declarations := ["Codicil.Exceptions.FilterPrecedesHandler"]
      defines := "filterstart strictly precedes handlerstart"
      cites :=
        [ std .I [12, 4, 2, 7] "paragraph 3, sentence 1"
        , std .II [19, 4] "the paragraph after the grammar (“the filter block shall immediately \
            precede, within the CIL stream, its corresponding handler block”)" ]
      findings := [.tableVerdict]
      onFail := some .invalid }
  , { declarations := ["Codicil.Exceptions.FilterEndsWithEndfilter"]
      defines := "the lexically last instruction of a filter is endfilter"
      cites :=
        [ std .I [12, 4, 2, 7] "paragraph 3, sentence 3 (“The lexically last instruction in the \
            filter must be endfilter.”)"
        , std .III [3, 34] "Description (“The endfilter shall be the (lexically) last instruction \
            in the filter's code block”); Correctness" ]
      findings := [.tableVerdict]
      onFail := some .invalid }
  , { declarations := ["Codicil.Exceptions.SingleEndfilter"]
      defines := "a filter has only one endfilter"
      cites :=
        [ std .III [3, 34] "Description (“hence there can only be one endfilter for any single \
            filter block”); Correctness" ]
      findings := [.tableVerdict]
      onFail := some .invalid }
  , { declarations := ["Codicil.Exceptions.RegionsOfEntryDisjoint", "Codicil.Exceptions.PairwiseDisjoint"]
      defines := "no two regions of one entry overlap"
      cites := [std .I [12, 4, 2, 7] "paragraph 4"]
      findings := [.tableVerdict]
      onFail := some .invalid }
  , { declarations :=
        [ "Codicil.Exceptions.NestsWithin"
        , "Codicil.Exceptions.EntriesDisjoint"
        , "Codicil.Exceptions.MutuallyProtect"
        , "Codicil.Exceptions.PairAllowed" ]
      defines := "every pair of entries nests, is disjoint, or mutually protects"
      cites :=
        [ std .I [12, 4, 2, 7] "paragraph 6 and its three bullets"
        , std .III [3, 34] "Description (“It is not valid to embed a try block within a filter \
            block.”)" ]
      findings := [.handlersPerBlock, .absentFilterNesting, .sharedEnds, .tableVerdict]
      onFail := some .invalid }
  , { declarations := ["Codicil.Exceptions.InnerTryBlocksFirst"]
      defines := "a protected block nested in another comes before it in the table"
      cites :=
        [ std .I [12, 4, 2, 5] "“Some things to notice”, bullet 1"
        , std .I [12, 4, 2, 7] "paragraph 6, bullet 3, the last sentence (“The precedence of the \
            handler regions is determined by their ordering in the Exception Handler Table”)" ]
      findings := [.orderingScope, .tableVerdict]
      onFail := some .invalid }
  , { declarations := ["Codicil.Exceptions.HandlerStartsDistinct"]
      defines := "no two handlers have the same starting address"
      cites := [std .II [19] "paragraph 2, sentence 1"]
      findings := [.handlerStarts, .tableVerdict]
      onFail := some .invalid }
  , { declarations :=
        [ "Codicil.Exceptions.WellFormed"
        , "Codicil.Exceptions.EntryWellFormed"
        , "Codicil.Exceptions.EveryPairAllowed"
        , "Codicil.Exceptions.pairs" ]
      defines := "all the conditions on the exception table"
      cites :=
        [ std .I [12, 4, 2, 7] "paragraphs 3 to 6"
        , std .I [12, 4, 2, 5] "“Some things to notice”, bullet 1"
        , std .II [19] "paragraph 2, sentence 1"
        , std .III [1, 7, 3] "sentences 2 and 3"
        , std .III [3, 34] "Description, the paragraph on the endfilter" ]
      findings := [.tableVerdict]
      onFail := some .invalid } ]

theorem wellFormedStated_sourced : Stated.allSourced wellFormedStated = true := by decide

/-- Every condition on the table says what a failure makes the method. -/
theorem wellFormedVerdicts : wellFormedStated.all (fun s => s.onFail.isSome) = true := by decide

end Codicil.Exceptions
