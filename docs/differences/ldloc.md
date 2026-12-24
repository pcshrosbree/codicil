# Differences between the drafts of the batch `ldloc`

> **TL;DR:** Two authors independently wrote the rule for `ldloc`, which loads a local
> variable, from the text of ECMA-335. The rules agree on the conditions on the index and on
> the type pushed. They differ on one question of reading, which is put to the maintainer
> below as question S. A verifiable method must have its localsinit flag set, so that its
> local variables are initialized at entry. May a proof that a variable has been assigned
> take the place of the flag at a load? Author 1 says no, and author 2 says yes. The
> maintainer decided on 2026-12-24 to make no ruling until the case of an observation request
> has been observed. Meanwhile the library
> asks for the flag, as it did before. The other differences are of scope and form. The batch
> adds four findings and rewrites one. The rule replaces the one that a single reader had
> written as the example of the format.

This page records how the lead compared and reconciled the two drafts of the batch `ldloc`,
by the procedure in [`docs/process.md`](../process.md), section 3. The batch holds one family,
in six forms: `ldloc`, `ldloc.s` and `ldloc.0` to `ldloc.3`. The maintainer decides which
readings to adopt.

## How to read this page

- **The drafts.** Each of two authors, **author 1** and **author 2**, worked alone from the
  standard and the augments document (the .NET runtime project's addendum to ECMA-335).
  Neither saw the other's draft, or any rule the library has for `ldloc` or for another load
  or store of an argument or a local variable. Their example of the format was the rule for
  `ldstr`, and their Lean files were those of an earlier commit.
  [`docs/process.md`](../process.md#what-an-author-is-given) says what they were given, and
  why.
- **The old rule.** Before the drafts, the lead had written a rule for `ldloc`, as the example
  of the format. It has no more weight than either draft, and the reconciled rule replaces it.
- **Kinds of difference.** A difference of *reading* is one where the two rules give different
  answers on some input. A difference of *scope* is one where one draft states something that
  the other assumes of its input. A difference of *form* changes no answer.
- **Clauses and findings.** A rule is made of named conditions, called *clauses*. Each question
  that the text leaves open is a *finding*, with a number, the reading the library follows
  meanwhile (its *working choice*) and the other readings. All are on
  [the page of findings](../generated/by-finding.md). The new ones are F-301 to F-304.
- **The numbers of the drafts.** Each author numbered its findings from F-301, so their numbers
  and the library's mean different things. This page uses the library's:

| Library | Author 1's draft | Author 2's draft |
|---|---|---|
| F-006 | F-301 | F-302 |
| F-114 | part of F-302 | F-303 |
| F-301 | part of F-302 | F-304 |
| F-302 | F-303 | F-301 |
| F-303 | F-304 | F-305 |
| F-304 | none; its F-302 quotes the passage | F-306 |

## What the two drafts agree on

- The index is at most 65534, and an index above that is invalid. It is the index of a local
  variable of the method, and any other index is invalid.
- A load in a method that has the localsinit flag set is verifiable, whatever the type of the
  variable.
- A load without the flag, and without a proof that the variable has been assigned, is
  unverifiable and not invalid.
- The instruction pushes the intermediate type of the variable's type, and control falls
  through.

## Part 1. A question for the maintainer

### Question S. Is a load verifiable without the localsinit flag, where the variable has been assigned? (finding F-006)

**The question.** A method does not have its localsinit flag set. It stores to a local
variable on every path to a load of that variable. Is the load verifiable?

**The text.** The passages stand in four places.

- §III.3.43, Verifiability, on `ldloc`: "For verifiable code, this instruction shall guarantee
  that it is not loading an uninitialized value – whether that initialization is done
  explicitly by having set thelocalsinit bit for the method, or by previous instructions
  (where the CLI performs definite-assignment analysis)." The Exceptions paragraph of the
  section says that an exception is thrown where the bit is not set and the assembly has not
  been granted a permission, "(and the CIL does not perform automatic definite-assignment
  analysis)". Both paragraphs of §III.3.44, on `ldloca`, say the like.
- §III.1.8.1.1, paragraph 2, on the verification algorithm: "Furthermore, verifiable methods
  shall have the localsinit bit set". The rationale after it: "Note that a CLI might optionally
  choose to perform definite-assignment analysis – in such a case, it might confirm that a
  method, even without the localsinit bit set, might in fact be verifiable".
- §III.1.8.1, paragraphs 2 and 3: the algorithm "creates a minimum level for all compliant
  implementations of the CLI", and an implementation "might also run other programs provided it
  is able to show they do not violate memory safety".
- §II.15.4.1.3, a note: "Verifiable methods shall include the init keyword."

No passage defines the analysis.

**What each draft says.** Both record a conflict.

- *Author 1:* the flag must be set. The draft rests on §III.1.8.1. The analysis is something
  that a CLI "might optionally choose to perform", so the words in parentheses in §III.3.43 name
  an extension that is permitted, and not a part of the portable rule. The sentence of
  §III.1.8.1.1 then gives the condition.
- *Author 2:* at the load, the flag or a proof of assignment is enough. The draft follows the
  Verifiability paragraph of §III.3.43, which names the two side by side. Its rule takes as
  input, for each local variable, whether an analysis has proved that earlier instructions
  initialize it on every path. Author 2 keeps the flag as a condition on the method as a whole,
  "for the standard minimum method judgment".

**An input on which they differ.** A method without the flag, with one local variable of type
`int32`, whose instructions are `ldc.i4.0`, `stloc.0`, `ldloc.0`, `pop` and `ret`. The `ldloc.0`
is unverifiable for author 1. For author 2, given the proof that the variable has been assigned,
it is accepted.

**The options.**

1. The flag is the condition at the load. Definite assignment is an extension that a CLI may
   make, outside the portable rule. This is author 1's reading.
2. At the load, the flag or a proof of assignment on every path is enough. The flag stays a
   condition on the method as a whole. This is author 2's reading.
3. A proof of assignment takes the place of the flag for the method as a whole too. Author 2
   lists this reading and does not take it.

**What each changes.**

| | Option 1 | Option 2 | Option 3 |
|---|---|---|---|
| The `ldloc.0` of the input above | unverifiable | accepted | accepted |
| The method of that input as a whole | unverifiable | unverifiable, for want of the flag | verifiable, if nothing else in it is at fault |
| What the state carries for this | nothing | which local variables have been assigned | the same as option 2 |
| `stloc` | as now | also records that the variable has been assigned | the same as option 2 |
| The judgment on a whole method | asks for the flag | asks for the flag, and follows the assignments | follows the assignments, and asks for the flag only where a proof is missing |

This is worked out from the text and not proved. When this comparison was written, the
library had no judgment on a whole method. The judgment on the flow of control and the stack,
written since, asks for the flag of every method ([its differences](method-flow.md), Part 2).
The judgment that follows a method with it is written too
([`Codicil/Method/Whole.lean`](../../Codicil/Method/Whole.lean)), and a later module joins it to
the rules ([`Codicil/Method/Joined.lean`](../../Codicil/Method/Joined.lean)).
Four things follow.

- Options 1 and 2 make the same methods verifiable. A method without the flag fails the
  condition on the whole method under both. They differ on whether the load itself is
  verifiable. Option 3 makes more methods verifiable.
- Under options 2 and 3, a variable counts as assigned where paths meet only if it has been
  assigned on each of them.
- Under options 2 and 3 the library would have to define the analysis, since the standard does
  not. For example, it would have to say whether a store through the address that `ldloca` gives
  counts as an assignment.
- The Verifiability paragraph of `ldloca` names the same two ways of initialization. So the
  answer bears on the rule for `ldloca` as well, which now asks for the flag in the same way.

**The text each rests on.** Option 1 rests on the sentence of §III.1.8.1.1, which has no
exception, and on the minimum level of §III.1.8.1. Against it, the Verifiability paragraph of the
instruction itself names a second way, in a sentence with "shall". Option 2 rests on that
paragraph for the load, and on §III.1.8.1.1 for the method, so that each passage governs what it
speaks of. Against it, the second way holds only "where the CLI performs definite-assignment
analysis", which §III.1.8.1.1 makes optional. Option 3 rests on the rationale of §III.1.8.1.1,
by which a CLI that performs the analysis "might confirm that a method, even without the
localsinit bit set, might in fact be verifiable". Against it, that is a rationale, and the
sentence it explains says that verifiable methods "shall" have the bit set.

**Recommendation.** Option 1 as the working choice, with the question left open until the
case of observation request [OR-003](../../observations/requests/OR-003.md) has been observed.
The one sentence that speaks of the method, in §III.1.8.1.1, has no exception. The second way
of §III.3.43 holds only where a CLI performs an analysis that the standard makes optional and
does not define. Options 1 and 2 make the same methods verifiable, so under option 2 the
library would have to define that analysis to change the judgment on the load without
changing which methods are verifiable.
Option 3 alone accepts more, and it rests on a rationale. OR-003 was written for F-006 before
this batch, and its case is the method of the input above. The verdict on that method tells
option 3 from the other two. It does not tell option 1 from option 2, under both of which the
method is rejected: for that, an observation has to show how the load is judged apart from
the method.

**In the library meanwhile.** Option 1, which is also what the old rule had. By the maintainer's
decision of 2026-12-24 it stands until the case has been observed. The clause `init`
of the rules for `ldloc` and `ldloca` cites F-006. The finding records, as its other reading,
that a proof of assignment is enough at a load, and says that the two authors differ. Examples
in `Codicil/Families/Ldloc.lean` check that a load without the flag is unverifiable. The rule
takes no input that says whether a variable has been assigned.

**Decision (2026-12-24).** No ruling. The working choice, option 1, stands until the case of request
OR-003 has been observed. Finding F-006 stays open, and nothing is added to
[`RULINGS.md`](../../RULINGS.md).

## Part 2. Differences of scope and form, with the resolution

| | Difference | Resolution |
|---|---|---|
| 1 | Author 2 tests that the operand of `ldloc.s` is at most 255, and makes a larger one invalid. Author 1 has no such test. | No clause. The operand is an unsigned int8, so a decoded one cannot exceed 255. That is a condition on the input. The same difference on `ldarg` was settled so ([the batch `loads-stores`](loads-stores.md), Part 2, row 1). |
| 2 | Author 2's rule takes the form of the instruction with its operand. Author 1's takes the index. Author 1 has a type of forms too, which its examples use. | The index. The library's instructions do not keep the form ([`docs/rule-format.md`](../rule-format.md), section 9). |
| 3 | Author 1 takes the list of the types of the local variables. Author 2 takes a function from an index to a type and to whether the variable is proved assigned. | The list, as the rules for `ldloca` and `stloc` have it. The second part of author 2's function belongs to question S. |
| 4 | Author 1 tests the flag above the line that looks the variable up, and author 2 below it. Author 2's test has to stand there, since it reads what the lookup finds. | Above, since the library's test reads only the flag. So a bad index in a method without the flag is reported with both failures. Author 2's rule reports the index only. The verdict is invalid either way. |
| 5 | The two authors give two findings different kinds. On whether a variable of an object type needs the flag (F-301), author 1 has a conflict, in one finding with F-114, and author 2 an ambiguity. On how many local variables a method can have (F-303), author 1 has a conflict and author 2 an ambiguity. | F-301 is ambiguous: the passages do not contradict each other, and the question is what counts as an uninitialized value. F-303 is recorded as a conflict. The range and its rationale suggest that a method might have 65535 local variables, and §II.23.2.6 allows at most 65534. The two stated limits can both be obeyed: index 65534 is in the range, and cannot name a declared local variable. |
| 6 | The clause that cites F-302, on the short form: the lookup for author 1, and the test of the operand's width for author 2. | The lookup, `index`, since the library has no clause on the width. |

## Part 3. Questions the authors answered alike

The two authors give the same answer to each of these, and it is the working choice.

- **Does the flag suffice for a local variable of value type?** (F-114.) Yes. The finding was
  recorded with the rule for `ldloca`. It now covers a load as well.
- **Does null at entry count as an initialization of a local variable of an object type?**
  (F-301.) §I.12.4.1 says that
  the local variables array "always has null for object types". Neither author takes that for
  an initialization: the Verifiability paragraph names the ways of initialization and does not
  name this one. So each asks of such a variable what it asks of any other, which is the flag
  for author 1, and the flag or a proof of assignment for author 2 (question S). The library
  asks for the flag. The same holds of `ldloca`, whose rule now cites the finding too.
- **May `ldloc.s` name local variables 0 to 3?** (F-302.) The Description says that it "provides
  an efficient encoding for accessing local variables 4–255". Both authors say yes: the sentence
  is about efficiency. The sections of `ldarg` and `stloc` have the like sentence, and neither
  author of those two rules raised the question. Their clauses on the index now cite the finding.
- **How many local variables can a method have?** (F-303.) §III.3.43 admits index 65534, the last
  of 65535 variables. §II.23.2.6 allows at most 65534 variables. Both authors follow §II.23.2.6
  for what the input may hold. No clause states it. The sections of `ldloca` and `stloc` give the
  same range as that of `ldloc`, with the same rationale.

## Part 4. A finding that one author raised

**Does the flag run constructors at entry?** (F-304.) The table of §II.25.4.4 describes the flag
as "Call default constructor on all local variables." The other passages speak of zero and null.
Author 2 raised the question, and answers that no constructor runs. Author 1 quotes the row of
the table among the passages by which the flag initializes every local variable, and does not
raise it. The question concerns execution. No verdict of the rules written so far depends on it,
and no clause cites the finding.

## Part 5. The findings of the shared definitions

The clause on the result cites F-011 and F-037, as that of `ldarg` does: a reading of each
changes the type pushed in a way that a later store can tell. Each author named others beside
these in the text of its clause. They are not cited:

| Finding | Named by | Why no clause of this rule cites it |
|---|---|---|
| F-042 | both | Its other reading "changes the name of the type" pushed for a floating-point variable, F or `float64`, "and no verdict of a load or a store". |
| F-032 | author 2 | Its other readings change only how controlled-mutability pointers are treated, and "no argument or local variable has a type of either kind" that they compare. |
| F-050 | author 1 | Its other reading "has an effect only if a declaration of the class library makes a built-in type an enumeration". "No admitted text has such a declaration". |

The words quoted in this table are those of the findings themselves.

## Part 6. What changed against the old rule

- **The conditions are the same four**, with the same names and verdicts: `range`, `init`,
  `index` and `result`.
- **The types.** The old rule was stated over any type of types, and took as a parameter the
  function that gives the intermediate type. The new rule is about the library's own types, and
  takes the reading of the shared definitions instead. The parameter is gone, and with it the
  choice that `Codicil/Instr.lean` made for it.
- **F-006** was recorded as ambiguous. Both authors have it as a conflict, and it now is one. Its
  text was rewritten from the two drafts. The working choice and the other reading are the same.
- **Three questions that the old rule did not raise** are now cited by its clauses: F-114, F-301
  and F-302. Two more, F-303 and F-304, are recorded and cited by none.
- **What an outcome rests on.** An accepted load used to rest on no finding. It now rests on
  F-114, F-302, F-011 and F-037, each of which has a reading that rejects something the rule
  accepts.

## Part 7. What carrying the drafts to the present definitions changed

In the text of the drafts, nothing: both compile against the present definitions as they were
written, and all their examples hold.

In what the two rules give, one thing. Since the commit whose files the authors had, the
maintainer has decided that a managed pointer to an unmanaged pointer type has the verification
type `native int&` under the working choice of F-011 ([the batch
`loads-stores`](loads-stores.md), the last section). So a load of a local variable of type
`int32*&` now pushes `native int&`, where it pushed `int32*&` under the definitions the authors
had. Neither draft has an example of such a variable. `Codicil/Families/Ldloc.lean` has one,
under each of the three readings of F-011.

## Part 8. Slips in the drafts

These are not readings. The reconciled text corrects them.

- Author 1 cites the table of forms for saying that "the operands of ldloc.s and of ldloc.0 to
  ldloc.3" are at most 255. The forms `ldloc.0` to `ldloc.3` have no operand. The index is part
  of the instruction.
- Author 1 gives the condition of the Exceptions paragraph without its last words, "(and the CIL
  does not perform automatic definite-assignment analysis)". They bear on question S.
- Author 1's notes say that the Correctness and Verifiability paragraphs of §III.3.44 repeat those
  of §III.3.43. The first does. The second speaks of the address of a value, and gives another
  type for what is pushed.

The comparison found no inexact quotation of the standard in author 1's draft, and no wrong
locator in the clauses and findings of either. Author 2 quotes nothing. It names the section and
the paragraph.

## What was checked, and how

- **By Lean, in the library:** the checks on the form of the rule, and its examples. The examples
  of the rule for an instruction with its prefixes (`Codicil/Instr/Examples/`) run `ldloc` too.
  None of them had to be changed.
- **By Lean, once, outside the library:** the two drafts were compiled beside the reconciled rule.
  It was proved that author 1's rule accepts exactly what the library's accepts, and fails on the
  same clauses, for every input. For author 2's rule it was proved that, where the operand fits
  its form, it accepts the same as the library's when no variable is proved assigned, and the
  same as the library's with the flag set when every variable is. These proofs are not kept.
- **By changing the rule:** twenty-two changes were made to the conditions, verdicts and citations of
  the rule, and to the line that gives it its arguments, one at a time and undone. One was not noticed at first:
  a change of the verdict of the clause `range`. An example was added for it. The changes were run
  again, and an example or a check on the form noticed each.
- **By script:** each quotation of the standard on this page, in the rule and in the findings was
  compared with the text copy of the standard.
- **By reading only:** the locators, that each clause says what its source says, and the table of
  question S.
