# The format, for authors

> *This is what an author of definitions or rules is given, and the form
> the work takes. A rule is written once, in a single form, as a list of clauses: its
> conditions, its result and what it records as accepted, each clause with its sources.
> One family of instructions, `ldstr`, is given whole as the example. Section 10 gives
> the form of a judgment on a whole method. Everything you
> write is argued from the texts in `sources/` alone.*

You are one of two authors who write the same batch (what `BRIEF.md` asks for)
independently. Neither sees the other's draft. Afterwards the two drafts are compared,
and every difference between them is recorded as a question. So write what you read
in the text, and where the text does not settle something, say so as a **finding**
(section 6). Do not guess what the other author will write.

## 1. What you are given

| File | What it is |
|---|---|
| `sources/` | ECMA-335, 6th edition, as a PDF and as a plain-text copy, and the augments document. The PDF of the standard, not the plain-text copy, is the authority; read every table from it. |
| `Codicil/Source.lean` | The data every clause carries (section 2), and the types for places in the texts, findings and conventions (section 6). |
| `Codicil/Tree.lean` | What a rule is, what it means, and the checker. The proof that the checker agrees with what a rule means is made once, and holds for every rule. |
| `Codicil/State.lean` | The verification state, and the operations a rule's result may use. |
| `Codicil/Family.lean` | What a family states about itself, and the checks on its form. |
| `Codicil/Families/Ldstr.lean` | One family, whole: the example. It is the rule the library has for `ldstr`. Two authors drafted that rule without seeing each other's draft, and the drafts were reconciled. The two findings recorded for it, and a place that it cites, are copied into the file, so that it stands alone. It may be wrong. |
| `Codicil/Types/` | The shared definitions on types: the types, the functions on them, the three relations with a checker of certificates, the merge of stack states, their laws and their findings. Two authors drafted them without seeing each other's draft, and the drafts were reconciled. Your brief says what to build on them. |
| `Codicil/Exceptions/` | The shared definitions on exception handling: the exception table, the regions of an entry, the conditions on a table, and the conditions on the flow of control into, out of and within protected blocks, filters and handlers, with their findings. Two authors drafted them without seeing each other's draft, and the drafts were reconciled. |
| `Codicil/Slice.lean` | The names of the six prefixes, and of the families of instructions that the library covers. |
| `Codicil/Method/Frame.lean` | The types that a judgment on a whole method is written over, and what such a judgment states about itself (section 10). It was written by one reader. It carries no reading of the standard. |
| `Codicil/Method/Tracked.lean` | What a judgment on the open component of a frame is given about an instruction and about the method (section 10). It was written by one reader. It carries no reading of the standard. |
| `BRIEF.md` | What this batch asks you to write, and where to put it. |

You are given nothing else, and you read nothing else. In particular you do not read
the source of any CIL verifier or runtime, and what an implementation does is not
evidence for what the standard says.

## 2. Clauses

A **clause** is one thing a rule says: a condition, a definition of part of the result,
or a record that something is accepted. Each clause has an identifier and this data
(`ClauseInfo`):

- **kind**: `requires invalid` or `requires unverifiable` for a condition, `defines`
  for part of the result, `allows` for something accepted. Only a condition can fail.
  The standard distinguishes code that is not correct CIL, *invalid*, from correct
  CIL outside the verifiable subset, *unverifiable* (§III.1.8). Every condition says
  which of the two its failure is. The two are never merged.
- **text**: one line of English, for the reader. Lean does not check it against the
  rule, so write it to say exactly what the rule's line says.
- **sources**: where the clause comes from. Never empty.
- **leftOut**: if the clause states less than its sources do, what is left out and
  why.

A source is a place in the standard, a place in the augments document, or a finding.
A place in the standard is a partition, a section number and a locator within the
section: `.standard .III [4, 16] "Correctness"`. Make the locator exact
enough that a reader finds the sentence at once. Where you quote, quote exactly.

## 3. A rule

A rule is a **clause tree**: its clauses in order, one to a line. Each line pairs a
clause with what it states: a test, a lookup, the result, or nothing, for a clause that
always holds. This is the rule for `ldstr`:

```lean
def rule (stringLiteral : Nat → Bool) (stringName : Nat) (tok : Nat) (s : State Ty) :
    Rule Clause (Succ Ty) shape :=
  .test Clause.token (stringLiteral tok = true) <|
  .note Clause.noMore <|
  .done Clause.result (.fallThrough (s.push (.named .classType stringName .nil)))
```

- `.bind c found fun x => …`: clause `c` holds when `found` yields a value, and the
  lines below may use it as `x`. Those lines *need* this clause: if it fails, they
  cannot be stated and are not reported.
- `.test c p`: clause `c` holds when `p` does. The lines below do not need it, and
  are checked whether or not it holds.
- `.note c`: clause `c` always holds.
- `.done c result`: clause `c` defines the result.

The rule for `ldstr` has no `bind` line. Here are the lines of a rule that has one. It is
not a rule of the standard: it is made up, about buying the item `name` from a price list
with a budget.

```lean
  .test Clause.named (name ≠ "") <|
  .bind Clause.listed (prices name) fun price =>
  .test Clause.affordable (price ≤ budget) <|
  .done Clause.result (budget - price)
```

Put a condition below a `bind` line only if it reads that line's value: a condition
below a `bind` is not reported when the `bind` fails. Here the test `named` comes
before the lookup, so it is checked even when the lookup fails, and the test
`affordable` reads the price that the lookup finds, so it stands below. The order of the
lines is a statement about which condition depends on which, with one exception. Two
`bind` lines that do not depend on each other still have to be written one above the
other, and the lower one is then not reported when the upper one fails. That is a
limit of the format: the order of those two lines states no dependence.

A rule may take as an input a *mark*: a fact about one value on the stack that the type of the
value does not show. A mark says something of that value and of no other, so its test counts as
reading the value: put it below the `bind` line that finds the value. If it has to stand above
that line, let it hold where there is no such value.

Before the rule comes its **shape**: every clause in the same order, each with its kind
of line (`bind`, `test`, `note` or `done`), but without what the line tests, looks up
or gives. Lean rejects a rule that does not have the shape declared for it.

A rule takes as parameters exactly what it reads: for `ldstr`, which tokens are valid
string literal tokens (`stringLiteral`), the name the program gives `System.String`
(`stringName`), the instruction's operand (`tok`) and the state (`s`).

**What you do not write.** `Tree.lean` defines these once, for all rules: when a rule
accepts, which clauses fail, the verdict, the checker, and the proofs that these agree.
Every failed clause whose needed clauses (the `bind` lines it sits below) hold is
reported, not only the first. The verdict is *invalid* if any failed clause is of kind
`requires invalid`.

## 4. Results

The last line gives where control goes and with what state. Use the operations of
`State.lean` (`push`, `withStack`, `fallThrough`, `branchTo`, `fallThroughOr`). Do
not build a state by hand. If you need an operation that is not there, say so in a
note with your draft; do not add fields to the state yourself.

## 5. Named predicates, tables and functions

A condition may use a named predicate, table or function. If it is more than a
lookup of input data, write it **twice**: as a relation or proposition that reads
like the standard's own words, and as an executable function, with a proof that the
two agree exactly. A table of the standard is transcribed from the PDF, with the
printed page cited.

## 6. Findings

Where the texts are silent, can be read in more than one way, or disagree with each
other, record a **finding** (`Finding` in `Source.lean`). State the question once.
Give the reading your draft takes, its **working choice**, and each other reading the
texts allow, with its effect: it accepts something the working choice rejects, it
rejects something the working choice accepts, it changes only the verdict of a
rejection, or its effect is not established.
A clause whose statement depends on the finding cites the finding among its sources.
A clause may not cite a finding that has a reading whose effect is not established:
if your rule needs the finding, work the effect out.

Three **conventions**, working rules for a whole class of findings, are in force. Their
text is `Convention.statement` in `Source.lean`. Where your working choice applies one,
the finding names it. A convention is not a ruling (the maintainer's decision on a
finding): the finding stays open, and each clause that applies the convention still
cites the finding.

Do not settle a doubt quietly. A doubt you resolve without a finding cannot be
compared with what the other author did.

## 7. What a family states about itself

A family module holds its findings, its clauses, its shape, its rule, a `Family`
record, the checks on its form as theorems, and its examples, as `Ldstr.lean` does.
Where your brief puts the findings of a whole batch in one module, follow the brief.
Set `authorship := .blind` on every record you write: of the values of `Authorship`,
it is the one for what the two authors draft.

Each example is checked by Lean's kernel, by evaluation. Examples show that the
checker computes and what its answers look like. They do not show that the rule
reads the standard correctly. Where a rule has a numeric limit, test it on both
sides.

## 8. Prefixes

A prefix is not an instruction with a rule of its own. "Instruction prefixes extend
the length of an instruction without introducing a new instruction; an instruction
having one or more prefixes introduces only one instruction that begins at the first
byte of the first instruction prefix" (§III.1.7.1), and prefixes "do not constitute
full instructions in their own right" (§III.2). So the subject of a rule is an
instruction together with the list of its prefixes.

Unless your brief asks for prefixes, write the rule for the instruction without a
prefix. If the standard lets a prefix stand on an instruction of your batch, say so in
your notes.

A batch that writes prefixes writes them in this form:

- **One rule on the list of prefixes.** Its parameters are the prefixes as they stand
  on the instruction, in order, each with its operand, and which instruction follows
  them. The brief names the types for both. Like any rule, it takes as further
  parameters whatever else it reads (section 3). Its clauses are what the standard
  asks of the list. Its result is not a state. It is a record, which you define, of
  what the rule of the instruction that follows has to read from its prefixes.
- **The rule of the instruction that follows takes that record as a parameter.** It
  states, as clauses of its own, whatever a prefix changes in what the instruction
  requires or produces.
- **A prefix that changes nothing.** Where you read a prefix as changing nothing in
  the rule of the instruction it stands on, say so in a `note` clause of the rule on
  the list, with its source. The record then carries nothing for that prefix.
- **An instruction outside your batch.** Where a prefix may stand on an instruction
  whose rule is not in your batch, write no rule for that instruction. If you read the
  prefix as changing that rule, the record carries what the rule would read, and your
  notes say what the rule would do with it, with the passage.

## 9. What is not allowed

The library imports only Lean's core library. It may not use `sorry`, new axioms,
`partial`, `unsafe`, `native_decide`, `implemented_by`, `extern`, `opaque`, `csimp`,
`Lean.ofReduceBool` or `Lean.trustCompiler`. If you cannot prove something, say so
in a note with your draft and leave the statement out; do not leave a hole.

A definition follows the standard's text and is never bent to make a law provable.
If a law you were asked to prove fails, that is a finding: prove a counterexample
where you can, and record which passage of the standard is responsible.

## 10. A judgment on a whole method

Sections 3, 4, 7 and 8 are about the rule of one family of instructions. A batch that
writes a *judgment on a method* writes no rule and no `Family` record. It writes in the
same form otherwise: clauses with their data (section 2), clause trees with their
shapes (section 3), named definitions written twice (section 5), findings (section 6),
and nothing that section 9 forbids. `Codicil/Method/Frame.lean` and
`Codicil/Method/Tracked.lean` give the types.

**Frames.** For an instruction that is checked, a *frame* is kept: the state that the
rule of the instruction reads, and one more component (`Frame`). `Frame.lean` leaves
that component open. A judgment on the open component says what it holds.

**Where the component is produced.** In four kinds of place, and in no other: at the
first instruction of the method; after an instruction, for the next instruction, where
the instruction falls through, and for each target that its operand names; where control
arrives at an instruction for which a component is already kept; and where control
enters a filter or a handler. `Carry` names the first,
the third and the fourth as operations (`atEntry`, `combine`, `intoHandler`), and
`Entered` says what control enters.

**Four trees, each checked at its own kind of site.** A rule is one tree, checked at one
instruction. A judgment on the open component is made of four trees, each with its own
shape. The result of each is a component.

- `entry` is checked once for the method. Its result is the component at the first
  instruction.
- `instruction` is checked at an instruction, with the frame before it. Its result is
  the component after the instruction: the component of the frame that goes to the next
  instruction, where the instruction falls through, and to each target that its operand
  names. It is not the component with which a filter or a handler is entered.
- `meeting` is checked where control arrives at an instruction for which a component is
  kept. It is given the component kept and the component that arrives. Its result is the
  component to keep. It fails where the two cannot be combined.
- `handler` is checked where control enters a filter or a handler. It is given what is
  entered, and the component of the frame from which control enters it. Its result is
  the component with which the filter or the handler is entered.

They have these types, each with whatever further parameters it reads. `Tracked` is the
type that you define for the component.

```lean
def entry {Ty : Type} (b : Body Ty) … : Rule Clause Tracked entryShape := …

def instruction {Ty : Type} (b : Body Ty) (pc : Nat) (i : Seen)
    (before : Frame Ty Tracked) … : Rule Clause Tracked instructionShape := …

def meeting (kept arriving : Tracked) … : Rule Clause Tracked meetingShape := …

def handler (what : Entered) (entering : Tracked) … :
    Rule Clause Tracked handlerShape := …
```

A tree that reads the shared definitions on types is written for their type of types,
not for every `Ty`. A tree takes as parameters exactly what it reads, so a parameter
shown here that a tree does not read is left out.

**Where the result stands.** The result of a tree is on its `done` line, as in a rule
(section 3). A step that cannot fail is not a condition: write it as a named function
and use it on the `done` line. A `bind` line is for a step that can fail and whose
value later lines read, and its clause is a condition with a verdict (section 2).

**What the trees are given.** `Tracked.lean` has it: the method (`Body`), with its
declaration (`Declared`) and each of its instructions (`Seen`); of an instruction, what
`Frame.lean` gives (`Decoded`), its operand as far as it is given (`Operand`, `Called`),
and two counts, `taken` and `put`, which say what the instruction does to the depth of
the stack. All of it is given. Nothing in your draft computes any of it from something
else.

**One type of clauses.** The four trees share one type of clause identifiers and one
type of findings. Every clause stands on exactly one line of exactly one tree.

**What a judgment states about itself.** A `Judgment` record: its name and, for each
tree, a `Part` with the kind of site, one line saying what a site of that kind is, and
the tree's shape. The checks on its form are in `Frame.lean` (`Judgment.eachClauseOnce`,
`noStrayClause`, `sourced`, `wellKinded`, `findingsCited`), and are proved as theorems,
as a family proves its own. `Judgment.crossVerdict` lists, for all the trees, the pairs
that `Shape.crossVerdict` of `Tree.lean` lists for one: a validity clause, and a
verifiability clause that it needs. A judgment states what that list is, as a theorem,
and gives the reason for each pair.

**The four trees are the form asked for, not a limit.** Nothing in `Frame.lean` or in
`Tracked.lean` fixes their number or their names. Your brief says what to do if the
standard asks something that none of the four can state.

**What you do not write.** `Tree.lean` gives, for each tree, when it accepts, which
clauses fail, the verdict and the checker. You do not write a `Carry`: your trees say
what its operations are. You do not say to which instructions control passes from an
instruction, or from which frame control enters a filter or a handler: that is not this
batch's.

**Examples.** Each tree is run by itself, with `Rule.run`, on a small method that you
make up.
