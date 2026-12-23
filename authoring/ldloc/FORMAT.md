# The format, for authors

> **TL;DR:** This is what an author of definitions or rules is given, and the form
> the work takes. A rule is written once, in a single form, as a list of clauses: its
> conditions, its result and what it records as accepted, each clause with its sources.
> One family of instructions, `ldstr`, is given whole as the example. Everything you
> write is argued from the texts in `sources/` alone.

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

Each example is checked by Lean's kernel, by evaluation. Examples show that the
checker computes and what its answers look like. They do not show that the rule
reads the standard correctly. Where a rule has a numeric limit, test it on both
sides.

## 8. What is not allowed

The library imports only Lean's core library. It may not use `sorry`, new axioms,
`partial`, `unsafe`, `native_decide`, `implemented_by`, `extern`, `opaque`, `csimp`,
`Lean.ofReduceBool` or `Lean.trustCompiler`. If you cannot prove something, say so
in a note with your draft and leave the statement out; do not leave a hole.

A definition follows the standard's text and is never bent to make a law provable.
If a law you were asked to prove fails, that is a finding: prove a counterexample
where you can, and record which passage of the standard is responsible.
