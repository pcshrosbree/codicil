import Codicil.Exceptions.Findings

/-!
# The exception table

What the standard says a method's exception handling information consists of:
its entries, the regions of each entry, and the kinds of handler. §I.12.4.2.7
("Lexical nesting of protected blocks"), paragraphs 1 and 2:

> Every method can have associated with it a set of exception entries, called
> the exception set. Each exception entry consists of
> • Optional: a type token (the type of exception to be handled) or filterstart
>   (the address of the first instruction of the user-supplied filter code)
> • Required: protected block
> • Required: handler region. There are four kinds of handler regions: catch
>   handlers, filtered handlers, finally handlers, and fault handlers.

A region is "described by an address and a length" (paragraph 1). §I.12.4.2,
paragraph 2, and §I.12.4.2.5, paragraph 2, describe the same information more
briefly.

The exception set is a *set* in §I.12.4.2.7 but an *array* in §I.12.4.2.5 ("a
(possibly empty) array of exception handling information"), whose order matters
(§I.12.4.2.5, "Some things to notice", bullet 1; §I.12.4.2.7, paragraph 6, bullet
3). It is therefore a list.

**The table is taken as decoded.** §II.25.4.6 gives the encoding of an exception
handling clause in the file, in a small and a fat layout, with a table of flag
values. The charter gives the checker decoded input, so the encoding, and what a
flag value outside that table means, are not stated here. They belong to the
conditions on the input.

Instruction addresses are natural numbers, offsets from the start of the method
body (§II.25.4.6: "Offset in bytes of try block from start of method body").
Which addresses begin an instruction, and where the instruction block ends, is
given to the definitions (`Code`), not computed by them. The type token of a
catch handler is kept abstract (`Tok`): these definitions say nothing about
types.

Reconciled from two drafts; the text follows author 1's. The augments document
amends none of the sections cited in `Codicil/Exceptions/`.
-/

namespace Codicil.Exceptions

open Codicil

/-! ## The kinds of handler -/

/-- The four kinds of handler region (§I.12.4.2.7, paragraph 2, bullet 3;
§I.12.4.2, paragraph 2). A *filtered handler* is "the code that runs if the filter
evaluates to true". -/
inductive HandlerKind where
  | catch | filtered | finally | fault
  deriving DecidableEq, Repr

/-- The handler of an entry, with the optional datum of §I.12.4.2.7, paragraph 2,
bullet 1: a catch handler has a type token, a filtered handler a filterstart, and a
finally or fault handler neither (F-063). The form makes true what §I.12.4.2.7,
paragraph 7 says the file format guarantees: "only a filtered handler (not a catch
handler, fault handler or finally handler) can have a filter". -/
inductive Handler (Tok : Type) where
  | catch (classToken : Tok)
  | filtered (filterStart : Nat)
  | finally
  | fault
  deriving DecidableEq, Repr

/-- The kind of a handler. -/
def Handler.kind {Tok : Type} : Handler Tok → HandlerKind
  | .catch _ => .catch
  | .filtered _ => .filtered
  | .finally => .finally
  | .fault => .fault

/-- The filterstart of a filtered handler. -/
def Handler.filterStart? {Tok : Type} : Handler Tok → Option Nat
  | .filtered fs => some fs
  | _ => none

/-! ## Entries and tables -/

/-- One exception entry (§I.12.4.2.7, paragraphs 1 and 2): its protected block,
given by trystart and trylength, its handler region, given by handlerstart and
handlerlength, and its handler with the optional datum. Its filter is not given
separately: it runs from filterstart up to handlerstart (§I.12.4.2.7, paragraph 3,
sentence 2). -/
structure Entry (Tok : Type) where
  tryStart : Nat
  tryLength : Nat
  handlerStart : Nat
  handlerLength : Nat
  handler : Handler Tok
  deriving DecidableEq, Repr

/-- A method's exception table: its entries, in order. One handler belongs to each
entry, and several entries may share a protected block (F-062). -/
abbrev Table (Tok : Type) := List (Entry Tok)

/-- What is given about the method's code: the addresses at which an instruction
begins (§III.1.7.1; §III.1.7.2: "The set of addresses composed of the first byte
of each instruction … defines the only valid instruction targets"), and the length
of the instruction block (§III.1.7.1, paragraph 1). An instruction with prefixes
begins at its first prefix (§III.1.7.1). -/
structure Code where
  starts : List Nat
  size : Nat
  deriving DecidableEq, Repr

/-! ## Sources -/

def tableStated : List (Stated FindingId) :=
  [ { declarations := ["Codicil.Exceptions.HandlerKind", "Codicil.Exceptions.Handler"]
      defines := "the four kinds of handler region, and the datum each carries"
      cites :=
        [ std .I [12, 4, 2] "paragraph 2 (the four kinds of handlers)"
        , std .I [12, 4, 2, 7] "paragraph 2, bullets 1 and 3"
        , std .I [12, 4, 2, 7] "paragraph 7 (only a filtered handler can have a filter)"
        , std .I [12, 4, 2, 5] "paragraph 2, sentence 2 (“which shall be a catch handler, a \
            filter handler, a finally handler, or a fault handler”)"
        , std .II [19, 3] "the production for catch"
        , std .II [19, 4] "the productions for filter" ]
      findings := [.payloadPerKind] }
  , { declarations := ["Codicil.Exceptions.Entry"]
      defines := "an exception entry: protected block, handler region, handler"
      cites :=
        [ std .I [12, 4, 2, 7] "paragraph 1 (regions described by an address and a length)"
        , std .I [12, 4, 2, 7] "paragraph 2 (what an exception entry consists of)"
        , std .I [12, 4, 2, 7] "paragraph 3, sentence 2 (the filter runs from filterstart up to \
            handlerstart)" ]
      findings := [.handlersPerBlock] }
  , { declarations := ["Codicil.Exceptions.Table"]
      defines := "a method's exception table, as an ordered list of entries"
      cites :=
        [ std .I [12, 4, 2] "paragraph 3, sentence 1 (“an Exception Handler Table associated \
            with each method”)"
        , std .I [12, 4, 2, 5] "paragraph 2, sentences 1 and 2 (“a (possibly empty) array of \
            exception handling information”)"
        , std .I [12, 4, 2, 7] "paragraph 2, sentence 1 (“a set of exception entries, called the \
            exception set”)"
        , std .I [12, 4, 2, 5] "“Some things to notice”, bullet 1 (the ordering is important)"
        , std .II [19] "paragraph 1, sentence 3, and the production for SEHBlock" ]
      findings := [.handlersPerBlock] }
  , { declarations := ["Codicil.Exceptions.Code"]
      defines := "the instruction starts and the length of the instruction block, given"
      cites :=
        [ std .III [1, 7, 1] "paragraphs 1 to 3"
        , std .III [1, 7, 2] "paragraph 1, sentence 1" ] } ]

theorem tableStated_sourced : Stated.allSourced tableStated = true := by decide

end Codicil.Exceptions
