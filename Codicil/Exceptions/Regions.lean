import Codicil.Exceptions.Table

/-!
# Relations between regions and addresses

The words the standard uses when it states its rules about regions, each defined
once. Where a word is more than a lookup of input data it is written twice: as a
proposition that reads like the standard, and as a `Bool` function, with a proof
that the two agree.

The words, and where the standard uses or defines them:

* *region*, *trystart*, *trylength*, *tryend*, *handlerstart*, *handlerend*,
  *filterstart*, *filter*: §I.12.4.2.7, paragraphs 1 and 3.
* *within* (an address within a region; a region within a region): used in
  §I.12.4.2.7 ("all three regions of one entry shall be within a single region of
  the other entry") and throughout §I.12.4.2.8.2, and not defined (F-066). An
  address is within a region from the start up to, not including, the end, which
  is what §I.12.4.2.7 paragraph 1 gives ("the tryend, the address immediately
  following the last instruction to be protected") and what §I.12.4.2.8.2,
  paragraph 2, sentence 3 confirms for the start ("An instruction is considered to
  be within a block even if the source of the instruction is at the very start of
  that block."). A region is within another when every address within the first
  is within the second.
* *overlap*, *disjoint*: §I.12.4.2.7, paragraphs 4 and 6 ("no addresses overlap").
* *exception-handling block*: §I.12.4.2.7, paragraph 8.
* *enclose*: §I.12.4.2.8.2, paragraph 2 ("each protected block, filter, or handler
  that encloses that address").
* *innermost enclosing*: §I.12.4.2.8.2.6; not defined (F-075).
* *associated* protected block, handler: §I.12.4.2.8.2.8 (F-077).
* *enclosing protected block*: §I.12.4.2.8.2.8, source rule 2 (F-076).
* *disjoint protected block*: §I.12.4.2.8.2.8, source rules 2 and 3. What it is
  disjoint from is the library's finding F-005 (in `Codicil/Families/Leave.lean`);
  `DisjointProtected` follows its working choice.
* *first instruction* of a protected block: §I.12.4.2.8.2.7–8; it is the
  instruction at trystart (§I.12.4.2.7, paragraph 1).

Reconciled from two drafts; the text follows author 1's. Author 2 stated the same
relations over bare regions; where the two differ, they differ only for regions of
length 0, which the conditions on the table reject (F-065).
-/

namespace Codicil.Exceptions

open Codicil

/-! ## Regions -/

/-- A region: an address and a length (§I.12.4.2.7, paragraph 1). -/
structure Region where
  start : Nat
  length : Nat
  deriving DecidableEq, Repr

/-- The address immediately following the region's last instruction: the tryend
or handlerend of §I.12.4.2.7, paragraph 1. -/
def Region.stop (r : Region) : Nat := r.start + r.length

/-- Address `a` is within region `r`: from its start, inclusive, up to its end,
exclusive (F-066). A lookup; it is decidable. -/
def Within (a : Nat) (r : Region) : Prop := r.start ≤ a ∧ a < r.stop

instance (a : Nat) (r : Region) : Decidable (Within a r) := by
  unfold Within; infer_instance

/-- Two regions overlap: some address is within both (§I.12.4.2.7, paragraph 6,
bullet 2: "no addresses overlap"). -/
def Overlap (r s : Region) : Prop := ∃ a, Within a r ∧ Within a s

/-- `Overlap`, computed. -/
def overlaps (r s : Region) : Bool :=
  decide (0 < r.length ∧ 0 < s.length ∧ r.start < s.stop ∧ s.start < r.stop)

theorem overlaps_iff (r s : Region) : overlaps r s = true ↔ Overlap r s := by
  unfold overlaps Overlap Within Region.stop
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨_, _, h1, h2⟩
    exact ⟨max r.start s.start, ⟨Nat.le_max_left _ _, by omega⟩, ⟨Nat.le_max_right _ _, by omega⟩⟩
  · rintro ⟨a, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
    omega

/-- Two regions are disjoint: they do not overlap. -/
def Disjoint (r s : Region) : Prop := ¬ Overlap r s

theorem overlaps_eq_false_iff (r s : Region) : overlaps r s = false ↔ Disjoint r s := by
  rw [Disjoint, ← overlaps_iff]; simp

/-- Region `r` is within region `s`: every address within `r` is within `s`
(F-066). The two may share their start and their end. -/
def RegionWithin (r s : Region) : Prop := ∀ a, Within a r → Within a s

/-- `RegionWithin`, computed. An empty region is within every region. -/
def regionWithin (r s : Region) : Bool :=
  decide (r.length = 0 ∨ (s.start ≤ r.start ∧ r.stop ≤ s.stop))

theorem regionWithin_iff (r s : Region) : regionWithin r s = true ↔ RegionWithin r s := by
  unfold regionWithin RegionWithin Within Region.stop
  simp only [decide_eq_true_eq]
  constructor
  · rintro (h | ⟨h1, h2⟩) a ⟨h3, h4⟩ <;> omega
  · intro h
    by_cases h0 : r.length = 0
    · exact .inl h0
    · right
      have hs := h r.start ⟨Nat.le_refl _, by omega⟩
      have he := h (r.start + r.length - 1) ⟨by omega, by omega⟩
      omega

/-! ## The regions of an entry -/

variable {Tok : Type}

/-- The protected block (try block) of an entry. -/
def Entry.tryRegion (e : Entry Tok) : Region := ⟨e.tryStart, e.tryLength⟩

/-- The handler region of an entry. -/
def Entry.handlerRegion (e : Entry Tok) : Region := ⟨e.handlerStart, e.handlerLength⟩

/-- The filter of an entry: from filterstart up to, not including, handlerstart
(§I.12.4.2.7, paragraph 3, sentence 2). "If there is no filterstart then the filter
is empty (hence it does not overlap with any region)" (sentence 4): it is then the
empty region at handlerstart (F-067). If filterstart does not precede handlerstart,
which the conditions on the table forbid, the region is empty too. -/
def Entry.filterRegion (e : Entry Tok) : Region :=
  match e.handler with
  | .filtered fs => ⟨fs, e.handlerStart - fs⟩
  | _ => ⟨e.handlerStart, 0⟩

/-- Whether the entry has a filter (a filterstart). -/
def Entry.hasFilter (e : Entry Tok) : Bool := e.handler.filterStart?.isSome

/-- The three regions of an entry (§I.12.4.2.7, paragraph 4: "protected block,
filter, handler region"), the filter being empty when there is none. -/
def Entry.regions (e : Entry Tok) : List Region := [e.tryRegion, e.filterRegion, e.handlerRegion]

/-! ## Exception-handling blocks

"An exception-handling block is either a protected region, a filter, a catch
handler, a filter handler, a fault handler, or a finally handler." (§I.12.4.2.7,
paragraph 8.) A block is one of the regions of one entry; it knows its entry, so
that its kind of handler and its associated protected block can be read off. -/

/-- Which region of its entry a block is. -/
inductive BlockKind where
  | protectedBlock | filter | handler
  deriving DecidableEq, Repr

/-- An exception-handling block: the `index`-th entry of the table, and which of its
regions. -/
structure Block (Tok : Type) where
  index : Nat
  entry : Entry Tok
  kind : BlockKind
  deriving DecidableEq, Repr

/-- The region of a block. -/
def Block.region (b : Block Tok) : Region :=
  match b.kind with
  | .protectedBlock => b.entry.tryRegion
  | .filter => b.entry.filterRegion
  | .handler => b.entry.handlerRegion

/-- The blocks of the entries from the `i`-th on: for each entry, its protected
block, its filter if it has one, and its handler. -/
def blocksFrom : Nat → List (Entry Tok) → List (Block Tok)
  | _, [] => []
  | i, e :: es =>
    ⟨i, e, .protectedBlock⟩ ::
      ((if e.hasFilter then [⟨i, e, .filter⟩] else []) ++ ⟨i, e, .handler⟩ :: blocksFrom (i + 1) es)

/-- Every exception-handling block of a table. -/
def Table.blocks (t : Table Tok) : List (Block Tok) := blocksFrom 0 t

/-! ### The kinds of block. These are lookups of input data. -/

def Block.IsProtected (b : Block Tok) : Prop := b.kind = .protectedBlock
def Block.IsFilter (b : Block Tok) : Prop := b.kind = .filter
def Block.IsHandler (b : Block Tok) : Prop := b.kind = .handler
/-- A handler region whose handler is of kind `k`. -/
def Block.IsHandlerOf (k : HandlerKind) (b : Block Tok) : Prop :=
  b.kind = .handler ∧ b.entry.handler.kind = k
/-- A filter or a handler: the blocks that only the exception system may enter
(§I.12.4.2.8.1). -/
def Block.IsFilterOrHandler (b : Block Tok) : Prop := b.IsFilter ∨ b.IsHandler
/-- A catch handler or a filtered handler: the handlers of leave source rule 3. The
filter of a filtered handler is not part of it. -/
def Block.IsCatchOrFiltered (b : Block Tok) : Prop :=
  b.IsHandlerOf .catch ∨ b.IsHandlerOf .filtered

instance (b : Block Tok) : Decidable b.IsProtected := by unfold Block.IsProtected; infer_instance
instance (b : Block Tok) : Decidable b.IsFilter := by unfold Block.IsFilter; infer_instance
instance (b : Block Tok) : Decidable b.IsHandler := by unfold Block.IsHandler; infer_instance
instance (k : HandlerKind) (b : Block Tok) : Decidable (b.IsHandlerOf k) := by
  unfold Block.IsHandlerOf; infer_instance
instance (b : Block Tok) : Decidable b.IsFilterOrHandler := by
  unfold Block.IsFilterOrHandler; infer_instance
instance (b : Block Tok) : Decidable b.IsCatchOrFiltered := by
  unfold Block.IsCatchOrFiltered; infer_instance

/-! ## Enclosing -/

/-- Block `b` encloses address `a`: `a` is within the block's region
(§I.12.4.2.8.2, paragraph 2). A lookup; it is decidable. -/
def Encloses (b : Block Tok) (a : Nat) : Prop := Within a b.region

instance (b : Block Tok) (a : Nat) : Decidable (Encloses b a) := by
  unfold Encloses; infer_instance

/-- Address `a` is within some protected block, filter or handler of the table. -/
def WithinAnyBlock (t : Table Tok) (a : Nat) : Prop := ∃ b ∈ t.blocks, Encloses b a

/-- `WithinAnyBlock`, computed. -/
def withinAnyBlock (t : Table Tok) (a : Nat) : Bool := t.blocks.any fun b => decide (Encloses b a)

theorem withinAnyBlock_iff (t : Table Tok) (a : Nat) :
    withinAnyBlock t a = true ↔ WithinAnyBlock t a := by
  simp [withinAnyBlock, WithinAnyBlock]

/-- Address `a` is within some protected block of the table. -/
def WithinAnyProtected (t : Table Tok) (a : Nat) : Prop :=
  ∃ b ∈ t.blocks, b.IsProtected ∧ Encloses b a

/-- `WithinAnyProtected`, computed. -/
def withinAnyProtected (t : Table Tok) (a : Nat) : Bool :=
  t.blocks.any fun b => decide (b.IsProtected ∧ Encloses b a)

theorem withinAnyProtected_iff (t : Table Tok) (a : Nat) :
    withinAnyProtected t a = true ↔ WithinAnyProtected t a := by
  simp [withinAnyProtected, WithinAnyProtected]

/-- Block `b` (of table `t`) is an innermost block enclosing `a` (F-075): it
encloses `a`, and its region is within the region of every block of the table
that encloses `a`. That `b` is a block of `t` is stated where the word is used. -/
def InnermostEnclosing (t : Table Tok) (a : Nat) (b : Block Tok) : Prop :=
  Encloses b a ∧ ∀ b' ∈ t.blocks, Encloses b' a → RegionWithin b.region b'.region

/-- `InnermostEnclosing`, computed. -/
def innermostEnclosing (t : Table Tok) (a : Nat) (b : Block Tok) : Bool :=
  decide (Encloses b a) &&
    t.blocks.all fun b' => !decide (Encloses b' a) || regionWithin b.region b'.region

theorem innermostEnclosing_iff (t : Table Tok) (a : Nat) (b : Block Tok) :
    innermostEnclosing t a b = true ↔ InnermostEnclosing t a b := by
  simp only [innermostEnclosing, InnermostEnclosing, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    regionWithin_iff]
  constructor
  · rintro ⟨h2, h3⟩
    exact ⟨h2, fun b' hb' he => (h3 b' hb').resolve_left (fun h => h he)⟩
  · rintro ⟨h2, h3⟩
    refine ⟨h2, fun b' hb' => ?_⟩
    by_cases he : Encloses b' a
    · exact .inr (h3 b' hb' he)
    · exact .inl he

/-! ## Words of the rules for leave (§I.12.4.2.8.2.8) -/

/-- The associated protected block of a handler or filter: the protected block of
its entry. As a region, so that entries that mutually protect share it (F-077). -/
def Block.associatedProtected (h : Block Tok) : Region := h.entry.tryRegion

/-- `h` is an associated catch handler or filtered handler of protected block `p`
(F-077): it is a catch or filtered handler, and the protected block of its entry is
the region of `p`. A lookup; it is decidable. -/
def AssociatedCatchOrFiltered (p h : Block Tok) : Prop :=
  h.IsCatchOrFiltered ∧ h.entry.tryRegion = p.region

instance (p h : Block Tok) : Decidable (AssociatedCatchOrFiltered p h) := by
  unfold AssociatedCatchOrFiltered; infer_instance

/-- `q` is a protected block enclosing block `b` (F-076): its region contains
`b`'s. -/
def EnclosingProtected (b q : Block Tok) : Prop := q.IsProtected ∧ RegionWithin b.region q.region

/-- `EnclosingProtected`, computed. -/
def enclosingProtected (b q : Block Tok) : Bool :=
  decide q.IsProtected && regionWithin b.region q.region

theorem enclosingProtected_iff (b q : Block Tok) :
    enclosingProtected b q = true ↔ EnclosingProtected b q := by
  simp [enclosingProtected, EnclosingProtected, regionWithin_iff]

/-- `q` is a protected block disjoint from block `b`: their regions do not overlap.
This is the working choice of the library's finding F-005 (disjoint from the block
that encloses the source), which both authors took as well. -/
def DisjointProtected (b q : Block Tok) : Prop := q.IsProtected ∧ Disjoint b.region q.region

/-- `DisjointProtected`, computed. -/
def disjointProtected (b q : Block Tok) : Bool :=
  decide q.IsProtected && !overlaps b.region q.region

theorem disjointProtected_iff (b q : Block Tok) :
    disjointProtected b q = true ↔ DisjointProtected b q := by
  simp [disjointProtected, DisjointProtected, overlaps_eq_false_iff]

/-- Address `a` is the first instruction of block `q`: it is the block's start
(§I.12.4.2.7, paragraph 1: "the trystart is the address of the first instruction to
be protected"). A lookup; it is decidable. -/
def IsFirstInstruction (a : Nat) (q : Block Tok) : Prop := a = q.region.start

instance (a : Nat) (q : Block Tok) : Decidable (IsFirstInstruction a q) := by
  unfold IsFirstInstruction; infer_instance

/-! ## Sources -/

def regionsStated : List (Stated FindingId) :=
  [ { declarations := ["Codicil.Exceptions.Region", "Codicil.Exceptions.Region.stop"]
      defines := "a region given by an address and a length, and its end"
      cites :=
        [ std .I [12, 4, 2, 7] "paragraph 1"
        , std .II [19, 1] "the paragraph after the TryBlock table (“the second label is the \
            instruction just beyond the last one to be protected”)"
        , std .II [19, 2] "the paragraph after the HandlerBlock table (“the second is the \
            instruction immediately after the handler”)" ] }
  , { declarations := ["Codicil.Exceptions.Within", "Codicil.Exceptions.RegionWithin"]
      defines := "an address within a region; a region within a region"
      cites :=
        [ std .I [12, 4, 2, 7] "paragraph 1 (tryend and handlerend follow the last instruction)"
        , std .I [12, 4, 2, 7] "paragraph 6, bullet 1 (“within a single region of the other \
            entry”)"
        , std .I [12, 4, 2, 8, 2] "paragraph 2, sentence 3 (“An instruction is considered to be \
            within a block even if the source of the instruction is at the very start of that \
            block.”)"
        , std .I [12, 4, 2, 8, 2, 9] "Example 1" ]
      findings := [.sharedEnds] }
  , { declarations := ["Codicil.Exceptions.Overlap", "Codicil.Exceptions.Disjoint"]
      defines := "two regions overlap: some address is within both; disjoint otherwise"
      cites :=
        [ std .I [12, 4, 2, 7] "paragraph 4 (“No two regions … may overlap”)"
        , std .I [12, 4, 2, 7] "paragraph 6, bullet 2 (“pairwise-disjoint (no addresses \
            overlap)”)" ] }
  , { declarations :=
        [ "Codicil.Exceptions.Entry.tryRegion"
        , "Codicil.Exceptions.Entry.handlerRegion"
        , "Codicil.Exceptions.Entry.filterRegion"
        , "Codicil.Exceptions.Entry.regions" ]
      defines := "the protected block, filter and handler region of an entry"
      cites :=
        [ std .I [12, 4, 2, 7] "paragraph 1"
        , std .I [12, 4, 2, 7] "paragraph 3, sentences 2 and 4"
        , std .II [19, 4] "the paragraph after the grammar (“The filter code begins at the \
            specified label and ends at the first instruction of the handler block.”)" ]
      findings := [.absentFilterNesting] }
  , { declarations :=
        [ "Codicil.Exceptions.BlockKind"
        , "Codicil.Exceptions.Block"
        , "Codicil.Exceptions.Table.blocks"
        , "Codicil.Exceptions.Block.region"
        , "Codicil.Exceptions.blocksFrom"
        , "Codicil.Exceptions.Block.IsProtected"
        , "Codicil.Exceptions.Block.IsFilter"
        , "Codicil.Exceptions.Block.IsHandler"
        , "Codicil.Exceptions.Block.IsHandlerOf"
        , "Codicil.Exceptions.Block.IsFilterOrHandler"
        , "Codicil.Exceptions.Block.IsCatchOrFiltered" ]
      defines := "the exception-handling blocks of a table, and their kinds"
      cites :=
        [ std .I [12, 4, 2, 7] "paragraph 8 (the definition of exception-handling block)"
        , std .I [12, 4, 2, 7] "paragraph 2, bullet 3 (the four kinds of handler regions)" ] }
  , { declarations :=
        [ "Codicil.Exceptions.Encloses"
        , "Codicil.Exceptions.WithinAnyBlock"
        , "Codicil.Exceptions.WithinAnyProtected" ]
      defines := "a block encloses an address; an address is within some block"
      cites :=
        [ std .I [12, 4, 2, 8, 2] "paragraph 2, sentences 1 and 3"
        , std .I [12, 4, 2, 8, 2, 3] "source, rule 1 (“enclosed in any protected block, filter, \
            or handler”)"
        , std .I [12, 4, 2, 8, 2, 8] "source, rules 2 and 3 (“not within any protected block”)" ] }
  , { declarations := ["Codicil.Exceptions.InnermostEnclosing"]
      defines := "an innermost block enclosing an address"
      cites :=
        [ std .I [12, 4, 2, 8, 2, 6] "source, rule 1"
        , std .I [12, 4, 2, 8, 2, 5] "the second note"
        , std .II [19] "paragraph 2, sentence 2 (“the correct most lexically nested try \
            block”)" ]
      findings := [.innermost] }
  , { declarations :=
        [ "Codicil.Exceptions.Block.associatedProtected"
        , "Codicil.Exceptions.AssociatedCatchOrFiltered" ]
      defines := "the protected block associated with a handler, and the handlers associated \
        with a protected block"
      cites :=
        [ std .I [12, 4, 2, 8, 2, 8] "source, rule 3; target, rule 2; the second note after the \
            target rules"
        , std .I [12, 4, 2, 7] "paragraph 6, bullet 3 (mutual protection)"
        , std .II [19] "paragraph 1, sentence 3 (“It can then associate one or more handlers \
            with that try block.”)"
        , std .III [3, 46] "Description, the sentence beginning “To ease code generation”" ]
      findings := [.associatedHandler] }
  , { declarations := ["Codicil.Exceptions.EnclosingProtected"]
      defines := "a protected block that encloses a block"
      cites :=
        [ std .I [12, 4, 2, 8, 2, 8] "source, rule 2 (“within an enclosing protected block”)"
        , std .I [12, 4, 2, 8, 2, 8] "source, rule 3 (“within a protected block that encloses the \
            catch handler or filtered handler”)" ]
      findings := [.enclosingProtectedBlock] }
  , { declarations := ["Codicil.Exceptions.DisjointProtected"]
      defines := "a protected block disjoint from a block (the library's F-005)"
      cites :=
        [ std .I [12, 4, 2, 8, 2, 8] "source, rules 2 and 3 (“the first instruction of a disjoint \
            protected block”)"
        , std .I [12, 4, 2, 8, 2, 9] "Example 3, the paragraph on the inner catch handler" ]
      elsewhere := [5] }
  , { declarations := ["Codicil.Exceptions.IsFirstInstruction"]
      defines := "an address is the first instruction of a block"
      cites :=
        [ std .I [12, 4, 2, 7] "paragraph 1, sentence 1"
        , std .I [12, 4, 2, 8, 2, 7] "target, rule 1 (“except the first instruction of that \
            protected block”)" ] } ]

theorem regionsStated_sourced : Stated.allSourced regionsStated = true := by decide

/-! ## Examples

Lean's kernel checks each by evaluation. They show what the definitions compute;
they do not show that the definitions read the standard correctly. -/

example : overlaps ⟨0, 4⟩ ⟨3, 2⟩ = true := by decide
example : overlaps ⟨0, 4⟩ ⟨4, 2⟩ = false := by decide
-- An empty region overlaps nothing, even a region that spans its address.
example : overlaps ⟨2, 0⟩ ⟨0, 4⟩ = false := by decide
example : regionWithin ⟨1, 2⟩ ⟨0, 4⟩ = true := by decide
example : regionWithin ⟨1, 4⟩ ⟨0, 4⟩ = false := by decide
-- A region within another may share its start and its end (F-066).
example : regionWithin ⟨0, 4⟩ ⟨0, 4⟩ = true := by decide

end Codicil.Exceptions
