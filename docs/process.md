<p>
  <a href="../README.md">
    <picture>
      <source media="(prefers-color-scheme: dark)" srcset="../assets/logo/codicil-lockup-horizontal-dark.svg">
      <img src="../assets/logo/codicil-lockup-horizontal.svg" alt="Codicil" width="248">
    </picture>
  </a>
</p>

# How the work is done

> **TL;DR:** Two authors draft each batch of the specification independently, with no
> access to each other's work, the rest of the repository or the network. The lead
> reconciles the two drafts and records every difference. The first two batches, the
> shared definitions, have been written this way; their differences are in
> [`DIFFERENCES.md`](../DIFFERENCES.md), with the maintainer's decision on each. The reading
> is committed before anyone observes what an implementation does, and those who write
> the rules never make the observations. The six batches of rules for the first slice of
> instructions have been written in the same way (section 7), and so has the rule for `ldloc`,
> in a batch of its own. No worked rule by one author is left in the repository.

The [charter](../CHARTER.md), section 5, states the principles. This page gives the
procedure. Where a step has not been carried out yet, it says so.

## 1. Who does what

- **The maintainer** decides every open question. A decision that chooses a reading is a
  *ruling*. It is recorded as data in the library, and [`RULINGS.md`](../RULINGS.md) is
  generated from that data. The maintainer rules at once where the text decides. Where the
  text is ambiguous or in conflict, the finding stays open under its working choice until
  its cases have been observed (section 5). The maintainer may also keep or change a
  working choice and leave the finding open; such a decision is recorded with the question
  it answers, and is not a ruling.
- **Two authors** draft each batch (a group of definitions or rules drafted together;
  section 2). They are AI models of two different families. Each
  works alone, from the sources.
- **The lead** prepares each batch, reconciles the two drafts, and records the
  differences. The lead is an AI agent. The lead wrote the worked rules that show the
  format.
- **The advisor** reviews each deliverable before it is published. It is an AI model of
  a different family from the lead.
- **An operator**, who takes no part in writing or reconciling the rules, started the
  author processes of the first four batches. From the batch `numeric` on, the lead
  starts them (section 2, *Who starts an author*).
- **Observers**, who take no part in writing the rules, run small cases on
  implementations (section 5).

The authors, the lead and the advisor do not read the source code of any CIL verifier
or CLR implementation.

## 2. A batch

A batch is a group of definitions or rules drafted together: for example, the
verification types and the type relations, or the rules for one group of instructions.
For each batch the lead writes a brief, which says what to write and which sections of
the standard to start from. The brief gives no reading of those sections.

### What an author is given

An author works in a folder that holds only what
[`authoring/MANIFEST.tsv`](../authoring/MANIFEST.tsv) lists, the brief, and an empty
folder for the draft:

- the source documents: the standard as a PDF, a text copy of it for searching, and the
  augments document (the .NET runtime project's addendum to ECMA-335), each checked
  against the SHA-256 that [`SOURCES.md`](../SOURCES.md) gives;
- [`authoring/FORMAT.md`](../authoring/FORMAT.md), which describes the form a draft
  takes;
- the Lean files the draft builds on. They give the form of a rule, which is a *clause
  tree*: one line for each named condition, or *clause*. They give the form in which a
  clause's sources are recorded, and the form of a *finding*, an open question about
  how to read the standard. They state the working conventions in force, each a
  working rule for a whole class of findings ([`conventions.md`](conventions.md)).
  They hold the placeholder state (what a rule reads, which today holds only the stack),
  the form of a *family* (the instructions that one rule covers), and one worked rule,
  `ldloc`, as it stood before its own batch, with the one finding it cited (F-006), as an
  example of the format;
- the shared definitions that the batch builds on, once they are reconciled. From the
  first batch after the reconciliation, `relations-decide`, on, these are the
  definitions on types (`Codicil/Types/`). The batches `branches` and `calls-prefixes`
  are given the definitions on exception handling (`Codicil/Exceptions/`) as well;
- for the batch `calls-prefixes`, a module of names (`Codicil/Slice.lean`): the six
  prefixes, each with its operand as decoded, and the families of the first slice. It
  says nothing of which instruction a prefix may stand before, which prefixes go
  together, or what a prefix does.

An author is not given the other worked rules, the other author's draft, or the history
of the repository. Nor is an author given the findings recorded with those rules or
elsewhere in the library, with one exception that comes with the shared definitions:
the definitions on types name three findings where they bear on a definition (F-008,
F-011 and F-013), because the two authors of those definitions met the same questions.

The authors of one batch, `relations-decide`, were given one more module, the table of
the headings of the augments document, which the definitions on types then imported.
That table records three misprints in the document, with the section each is taken to
mean (findings F-014 to F-016). None bears on what that batch writes. The definitions
on types no longer import the table, and from the batch `loads-stores` on an author is
not given it.

The authors of the batch `branches` are given the five modules of the definitions on
exception handling whole, by a decision of the maintainer of 2026-12-21. They write the
rule for `leave`, and the worked rule for `leave` is in no author's folder. But the
modules name four findings of that worked rule where they bear on a definition: F-004,
F-005, F-010 and F-020. For F-005 and F-010 they say which reading a definition follows.
For F-020, on whether a `leave` may stay within a filter, a fault handler or a finally
handler, they state both readings as definitions, say which is the working choice, and
record an argument that bears on the question. One finding of the modules, F-077, also says
that the worked rule for `leave` reads a passage as both authors of the definitions read it.
So these authors see the question of F-020 and its readings before they write the rule.
The ground of the decision: the two authors of the definitions on exception handling
wrote where a `leave` may go without seeing those findings or the worked rule, each met
the question of F-020 alone, and it became question 8 of
[`DIFFERENCES.md`](../DIFFERENCES.md). What the rule for `leave` says beyond where it may
go, the authors of `branches` have now written, without seeing that worked rule. The rule
reconciled from their drafts has replaced it ([the differences](differences/branches.md),
Part 8).

The authors of the batch `calls-prefixes` are given the same five modules, so that a rule
can say whether an instruction lies in a protected block, a filter or a handler. They
write no rule for `leave`. They write the rules for `call` and `callvirt` and the rule on
a list of prefixes, and the worked rules for `call` and `callvirt` and for the prefixes
`constrained.` and `volatile.` are in no author's folder. Of the findings of those worked rules, the files
these authors are given name one, F-013: the definitions on types say that it is a
question about what the prefix `constrained.` does with a reference type. They do not
give its working choice. The rules reconciled from these authors' drafts have replaced those worked
rules ([the differences](differences/calls-prefixes.md), Part 8).

The authors of the batch `ldloc` write the rule for `ldloc` itself, which until then was
the worked example and one reader's. This batch has been run, and its two drafts have been
reconciled ([the differences](differences/ldloc.md)). Its
folder differs from the others in three ways, so that what the library has written about
`ldloc`, and since the batch `loads-stores` about the other loads and stores, does not
reach these authors:

- It does not hold the worked rule for `ldloc`. The example is the rule for `ldstr`,
  copied into one file with the two findings recorded for it, one of which a clause
  cites, and a place that its last clause cites
  ([`authoring/ldloc/Ldstr.lean`](../authoring/ldloc/Ldstr.lean)).
- Its format page is the page as the authors of `loads-stores` had it, with that example
  in place of `ldloc`, and with a made-up rule, which is not a rule of the standard, to
  show a lookup ([`authoring/ldloc/FORMAT.md`](../authoring/ldloc/FORMAT.md)).
- Its Lean files are the files as the authors of `loads-stores` were given them, at the
  commit the manifest names, and not as they are now. Since then the library has
  recorded, with the findings of the definitions on types, what the rules for the other
  loads and stores cite and push. The draft is carried over to the present definitions
  when it is reconciled.

The folder holds neither the definitions on exception handling nor the module of names.

What these authors do see of the matter comes with the files of that commit. The authors
of `loads-stores` saw the same, and the worked rule for `ldloc` besides, which these
authors do not.

- The files that give the form use §III.3.43 as an example of how a place is written,
  and F-006 as an example of how a finding is numbered, without saying what the finding
  is about. One of them names "the type of a local" as an example of a value that a rule
  looks up.
- The definitions on types are given whole, as to every batch of rules. They, their laws
  and their findings read what the standard says of types, and some of that is said of
  loads and stores. They say that a load from an argument or a local puts the
  intermediate type of the declared type on the stack, with the Verifiability paragraphs
  of §III.3.38 and §III.3.43 as their source. They say what that type is for an unmanaged
  pointer type under each reading of F-011, a finding they name together with the module
  that states it, and that for `float32` and `float64` it is F and not `float64`
  (F-042). Two more of their findings touch neighbouring instructions: F-031 reads the
  sentence of §III.3.45, the section of `ldnull`, on what the null type is assignable
  to, and F-051 quotes what §III.3.20 and §III.1.6 say of an implicit `starg`.

The authors of the batch `method-flow` write no rule for an instruction. They write the
first part of the judgments on a whole method: what the standard asks of a method about
the flow of control and the evaluation stack, beyond what it asks of each instruction.
This batch was run on 2026-12-23, and its two drafts are reconciled
([the differences](differences/method-flow.md)). The reconciled judgment has four trees,
one more than the form its authors were given. Its folder holds the files made for it, as
its authors were given them, and differs from the others in three ways:

- It holds the rule of no instruction but the example, and the example is the rule for
  `ldstr`, in the file made for the batch `ldloc`. The rule for `ldloc`, the example of
  the other batches, tests a flag of the method header and cites a question about it
  (F-006), and what the header must hold is part of what these authors read for
  themselves.
- Its format page is [`authoring/FORMAT.md`](../authoring/FORMAT.md) with that example in
  place of `ldloc`, the made-up rule that shows a lookup, and one more section, on the
  form of a judgment on a method
  ([`authoring/method-flow/FORMAT.md`](../authoring/method-flow/FORMAT.md)).
- It holds one more module, [`Codicil/Method/Frame.lean`](../Codicil/Method/Frame.lean):
  the types that a judgment on a method is written over. The lead wrote it. It states
  nothing that a method must satisfy. But its form is a choice, and the authors are told
  to say where the text does not fit it. What is kept for an instruction is one *frame*:
  the state that the instruction's rule reads, and one more component that this batch
  carries and does not read, which a later batch is to define. In the form asked for, a judgment is three clause
  trees, each checked at its own kind of place: once for the method, at an instruction
  that its own rule has accepted, and where control arrives at an instruction. The module
  also says what is given about the method: its code and exception table, the two fields
  of its header that are not about the encoding (the declared depth of the stack and the
  localsinit flag), each instruction as decoded, and what type a token names.

These authors are given the six modules of the definitions on types that every batch of
rules has been given, the five modules on exception handling, and the module of names.
They are not given the procedures that decide the relations on types, the rule of any
instruction but the example, the findings recorded with the other rules, or the page that
lists the conditions that instructions share.

**What the shared definitions already say of the matter.** Two authors drafted those
definitions and the drafts were reconciled, as the first step of the work. A few
declarations and findings were added or changed afterwards, in the reconciliation and to
carry out decisions of the maintainer, and each says so. Part of what the standard asks of
a whole method is stated in these modules, and the authors of this batch are told to use
what is there. On the points below the batch therefore does not give two new readings. It
takes over one that was made earlier, and its authors are asked to note where they read
the text differently. The list names the main points. It is not every sentence: the
authors read the modules whole, with the passages of the standard that the modules quote,
and the manifest names the files, so that anyone can read what the authors read.

- *Where control arrives.* The definitions on types say what a stack state is, state the
  merge of two stack states (§III.1.8.1.3), and say what is stored for an instruction when
  a stack state arrives at it: that state the first time, its merge with the stored state
  afterwards, and nothing where the merge fails. They quote the passage whole: that the
  algorithm simulates all control flow paths, merges at the next instruction in the flow,
  and fails if the merge fails. They give that failure neither of the library's two
  verdicts. They name three findings on the merge, F-008, F-028 and F-029; the record of
  F-008 is in a module that these authors are not given. Their laws treat
  verifier-assignable-to on stack states as a preorder that is not antisymmetric, say
  where a merge gives a least upper bound and prove that under the working choice it need
  not (F-034), prove that two types with one may fail to merge (F-035), and say what the
  merge of a controlled-mutability managed pointer with an ordinary one is.
- *Stack states.* The same modules say which types occur only on the stack, what types an
  argument or a local variable may have, and what a load puts on the stack.
- *Fall through.* The definitions on exception handling say which instructions can fall
  through, and quote the two lists that the standard gives of those that cannot. They say
  that the first instruction of a method is at address 0, that no filter or handler stands
  there, that none follows an instruction that can fall through, that control does not
  fall through out of a block, and that it falls through into a protected block only with
  an empty stack. Under the working choice a branch into a protected block has no such
  condition and may go to the block's first instruction (F-072 and F-073).
- *Filters and handlers.* They say that control enters a filter or a handler only through
  the exception mechanism, that a filtered handler runs if its filter evaluates to true,
  that the order of the table decides which handler is tried first, by which instructions
  a filter may be left, and how a finally or fault handler ends where it ends without
  throwing (F-079). Where such a handler ends is an input of that definition, not
  something it works out.
- *The exception table.* They state the conditions on a table, among them that a filter
  ends with one `endfilter`. The findings of these definitions are F-060 to F-080. In the
  copies that these authors were given, several said that no clause cited them yet, because
  the judgment on a whole method was not written.
- *Verdicts.* They class a failure of each condition on the table and on the flow of
  control as invalid, also where the text does not say which it is (F-068, F-071 and
  F-080).
- *The instructions that transfer control.* They say where each such instruction may
  stand and where its targets may stand, the same for a call with `tail.`, and that such
  a call is followed by `ret`. Some of these definitions are readings that the rules do
  not follow. Where an instruction and its targets may stand is for the rules of those
  instructions to state, and not for this batch. What must hold at another instruction,
  such as the `ret` after such a call, the authors of this batch state if they read it
  so, although a rule tests it too; the overlap is settled when the drafts are
  reconciled. The modules name four findings of the rule for `leave` (F-004, F-005, F-010 and
  F-020), as the authors of `branches` saw them, and the definitions on types name F-011
  and F-013.
- *What an instruction is, and what a target is.* The format page and the definitions say
  that an instruction with prefixes begins at its first prefix, that the addresses at
  which instructions begin are the only valid targets, and that the targets of an
  instruction are the instructions of the method that might be executed after it, other
  than by fall through.

**What else these authors see.**

- The example, the rule for `ldstr`, with its two findings (F-118 and F-119). For where
  control goes after `ldstr` it cites the paragraph of §III.1.8.1.1 on the path from an
  instruction to the next.
- `Codicil/Method/Frame.lean`, as described above. The three trees are the form asked
  for; nothing in the module fixes their number. The module makes assumptions of its own,
  which are not readings of a passage but do shape a draft: that a method is entered at
  its first instruction; that the open component has a value there, that two of them may
  fail to combine, and that a filter or a handler gets its from the frame from which
  control enters it; that only a branch, a `leave` and a `switch` have operands that name
  addresses; that a method with an instruction outside the first slice gets no judgment;
  and that for a method with a tiny header the declared depth of the stack is the one the
  format gives.
- The brief. It names the chapters where the matter stands (§III.1.7 and §III.1.8,
  §I.12.3 and §I.12.4, §II.25.4). It says what a rule gives as its result: a state for
  falling through and one for each target that the operand names, and no further
  destination for a transfer that the exception mechanism makes or for what follows when
  a filter or a handler ends. It says that a rule judges one instruction, and that
  whatever cannot be judged at one instruction is for this batch, also where the passage
  names an instruction: what must hold at another instruction, how a path, a block, a
  filter or a handler must begin or end, and what the header and the table must satisfy.
  It tells the authors to state what they read the standard to ask of a method whether or
  not a rule may test the same thing, since overlaps are settled when the drafts are
  reconciled. It says where a draft has to produce the open component of a frame: at the
  entry of the method, where control arrives again at an instruction, and at the entry of
  a filter or a handler. It leaves to another batch what the standard says of an
  uninitialized `this`, of where a value on the stack came from, of the sequences that
  create a delegate, and of an analysis of which local variables have been assigned. And
  it asks the authors to say in their notes, from the text, how the standard describes
  following a method: where it starts, what is done where control arrives again at an
  instruction, in what order paths are followed, what is said of an instruction that
  control never reaches, and which instructions are reached through the exception
  mechanism and with what stack. The authors write no function that follows a method.

The authors of the batch `method-marks` write what the open component of a frame holds:
what the standard has a verifier keep track of along the paths of a method that the
types on the stack do not show. The batch was run on 2026-12-23, and its two drafts are
reconciled: [the differences](differences/method-marks.md). Its folder held what the
authors of `method-flow` were given, as those files then were, and differed in three
ways:

- It holds one more module,
  [`Codicil/Method/Tracked.lean`](../Codicil/Method/Tracked.lean), which the lead wrote.
  It says what such a judgment is given about the method and about an instruction: of the
  method, whether it is called on an instance, whether it is an instance constructor, and
  whether a value type declares it; of an instruction, the number of the argument or
  local variable it names, or, for a method it names, whether that method is called on an
  instance, whether it is virtual or final, and whether it is an instance constructor of
  the class of the method that is checked (and then whether it is that very method) or
  of its base class; and how many items the
  instruction takes from the stack and puts on it. It states nothing that a method must
  satisfy. But what it gives is a choice, and the authors are told to take any further
  fact they need as a parameter and to name the passage that calls for it. Since the
  batch ran the module has gained one sentence: the two counts are given no meaning for
  an instruction whose rule passes a stack on to no instruction. The two authors had
  taken the counts differently there.
- `Codicil/Method/Frame.lean` has changed since the first batch. The operation that gives
  the open component on entry to a filter or a handler is now told what is entered: a
  catch handler, a filter, the handler of a filtered entry, a finally handler or a fault
  handler. Without that a draft could not keep anything in step with the stack there,
  which holds one item in the first three and none in the last two, and could not treat
  one kind of handler differently from another.
- Its format page is that of `method-flow` with the last section written for this batch
  ([`authoring/method-marks/FORMAT.md`](../authoring/method-marks/FORMAT.md)). In the form
  asked for, the judgment is a type for the component and four clause trees, one for
  each kind of place where the component is produced: at the entry of the method, after
  an instruction, where control arrives at an instruction for which a component is kept,
  and where a filter or a handler is entered.

These authors are not given the rule of any instruction but the example, and so not the
facts about `this` and about where a value came from that the rules take as given. They
are not given the judgment on the flow of control that the first batch wrote, its
findings, or the module that follows a method with it, which states what the combining
of two components must satisfy for following to keep a certificate. Whether what the
authors read out of the standard satisfies that was to be learned when the drafts were
reconciled. It does: the combining of each draft meets the three conditions, as was
worked out by hand when the drafts were compared, and of the reconciled judgment it is
proved
(`Codicil.Method.Marks.carry_settles`).

The brief names two passages to start from: §III.1.8.1.4, on the initialization of
classes and objects, and the paragraph of §III.3.19 on a call of a non-final virtual
method. It asks the authors to find what else in the standard has a verifier remember
something along a path. It tells them to track what the text makes a verifier track and
no more, with the condition that needs each part; to state every condition that reads
what is tracked, whether or not a rule may test the same thing; and to say what the text
says, or leaves open, where two paths meet and for each kind of filter and handler. It
does not name any question that the rules have recorded on these passages.

**Delegates are left out of this batch.** The standard verifies the creation of a
delegate by sequences of instructions (§III.1.8.1.5 and §III.4.21): `dup`, `ldvirtftn`,
`newobj`, or `ldftn`, `newobj`. `ldftn` and `ldvirtftn` are not in the first slice, and a
method with an instruction outside the slice is given no judgment. So no method that the
library judges holds such a sequence. The rules of `newobj` and of the branches state
their conditions on the sequences as conditions on something they are given, and no
method exercises them until the slice has those two instructions. Until then a `newobj`
of a delegate's constructor cannot meet the condition on the sequence in any method of
the slice. Where it is valid otherwise, the rule of `newobj` makes it unverifiable when
it is given that there is no sequence, by the sentence "No other cases are verifiable"
of §III.4.21. When the batch was drafted, the module that follows a method did not call
the rules, so this was what the rule says, and not a verdict on a method. The module that
joins them, written since (section 7), gives every `newobj` that there is no sequence, so
that the `newobj` of a delegate's constructor is refused by its rule wherever following
reaches it.

[`scripts/author_copy.py`](../scripts/author_copy.py) builds the folder from the
manifest and writes a record of every file in it with its SHA-256. A line of the manifest
may name a file as it was at a commit.

### One prompt

Both authors are started from the same fixed prompt. The lead fills in the name of the
batch and the list of files, and nothing else. The prompt tells an author to read the
format and the brief, to work from the sources alone, to record a finding wherever the
text does not settle a question, and to set aside anything it knows of how an
implementation behaves. It also tells the author that a second author is writing the
same batch independently, and that differences between the two drafts are wanted,
because they show where the text can be read in more than one way. The advisor reviews
the prompt before its first use. The prompt is kept outside the published repository.

### How an author is confined

The confinement is enforced by the author's process, not left to the author. Each
author runs in a sandbox in which:

1. there is no network;
2. no instruction file or memory file is loaded, so that nothing reaches the author
   but the prompt and the folder;
3. the history of the repository cannot be seen;
4. nothing can be read outside the author's folder and the Lean toolchain.

Before the first batch, a test run of each author process must show all four, and the
advisor checks the records of both test runs. **Both test runs have been made, and
the advisor has checked their records: each showed all four.**

The first two batches, `definitions-1` and `definitions-2`, were drafted in these
sandboxes, and the advisor checked the record of each of the four runs. For the two
runs of one of the author processes, the text of the test that the sandbox runs when
it starts was not saved. The advisor audited the full transcripts and request logs of
those two runs instead, and found no access outside the folder and the toolchain.

The first two batches of step 4, `relations-decide` and `loads-stores`, were drafted in
the same sandboxes. Every run saved the output of the test that the sandbox runs when it
starts, and the advisor audited the records of all four runs. No run reached the network.
None read a file outside its folder and the Lean toolchain, apart from the output of its
own commands, which author 1's process had saved in the sandbox.

In both of its runs, author 1 departed from the working rules that its prompt then gave.
The prompt allowed shell commands only for building and for reading files, allowed no
file to be written outside the author's folder, and said that a draft breaking a rule
would be discarded.

- Author 1 wrote and edited files of its draft with shell commands and scripts: about
  forty commands in `relations-decide`, a handful in `loads-stores`.
- In `relations-decide` it left a folder of test files beside its draft. Some of them
  used a construct the library does not allow (`native_decide`). The check of the
  working copy, described below, failed on that folder.
- In each run it wrote one file in the sandbox's own temporary folder.
- Its notes reported some of this and not all of it.

The maintainer decided that both drafts stand. The confinement held, by enforcement, in
every run. The test files are not part of the draft and are left out. Neither draft holds
a construct the library does not allow. The prompt was changed afterwards. How an author
writes its files is no longer a ground for discarding a draft, and the prompt asks an
author to report every departure in its notes.

Each draft records how its author was confined. A draft is discarded for what is enforced
or checked, and for nothing else:

- the author reached the network;
- it read a file in neither its folder nor the Lean toolchain;
- it changed a file it was given;
- it left files other than its draft and its notes;
- the draft uses a construct the library does not allow.

The batch is then drafted again by a fresh author, and the breach is recorded with the
batch.
Where an author process keeps a log of the files it opened, a script checks every path
in the log against the folder and the toolchain. That is a second check; the
confinement rests on the sandbox.

After an author has finished, `python3 scripts/author_copy.py verify` compares its
folder with the record made when the folder was built. A file the author was given
must be unchanged. Anything new must be the draft, the author's notes file `NOTES.md`,
or what Lean's build writes.

### Who starts an author

For the first four batches an operator started each author process by hand, after
checking the batch against the lead's request. On 2026-12-21 the maintainer decided that
the lead starts the author processes from the next batch on, and that nothing else
changes: the sandbox, the saved output of its start-up test, the one prompt, the
advisor's approval of each brief, and the record of how each draft was confined.

From the batch `numeric` on, the lead writes a request for the batch and hands it to a
queue. The request names the commit, the two folders with their records, the two models,
the prompt and the brief, and gives the SHA-256 of the prompt and of the brief. The lead
gives the queue the SHA-256 of the request itself. The request is checked when it is
handed in, and again by the service that runs it, before any author starts. Among the
checks:

- the request is the one whose SHA-256 was given;
- the prompt is the fixed prompt with the name of the batch and the list of files filled
  in, and nothing else changed;
- each folder holds exactly the files of its record, an empty folder for the draft, and
  the brief that the request names;
- no record of an earlier run of the batch exists.

A request that fails a check is refused, and nothing runs. Otherwise the service starts
the same two author processes as before, each in its sandbox. The process of author 2 was
changed in one respect: it runs a copy of its model's command-line program that is kept
apart from the installed one, because the installed program had updated itself. The copy
is the same file, by its SHA-256, as in that author's runs of `relations-decide` and
`loads-stores`.

The queue and its service run under the same account, on the same machine, as the lead.
The machine puts no barrier between the lead and them. What it enforces is the
confinement of each author in its sandbox, as before.

Before a real batch, a small batch that asks each author for one trivial theorem was run
through the queue. Both runs saved the output of the start-up test, and it differed from
that of the runs of `loads-stores` only in its time stamps and in the size of one answer.
The advisor audited both records.

## 3. Reconciling two drafts

The lead reads the two drafts side by side and writes the reconciled text.

- Where the drafts agree, the reconciled text says what they say.
- Where they differ, the difference is recorded in `DIFFERENCES.md` as a question, with
  what each draft says and the passage each rests on. Two careful readers disagreeing
  is evidence that the standard can be read in two ways at that point. The lead does
  not settle such a question by choosing the reading it prefers. The lead records it as
  a finding, with a *working choice*: the reading the rules use until the maintainer
  rules on the finding.
- Where the lead has written a rule before the authors draft it, as it has for the
  worked rules, that rule is a third draft. It is compared with the two drafts in the
  same way, and it has no more weight than either.

For the first two batches the lead worked with two assistants, AI models that it
directed, one for each batch. Each first listed every difference between the two
drafts, and then wrote the reconciled Lean text to the lead's decisions. The lead
checked the lists against the drafts and the standard, chose the working choices,
wrote [`DIFFERENCES.md`](../DIFFERENCES.md) and reviewed the reconciled text. The
advisor read the passages independently before the reconciled text was finished, and
some working choices changed on its reading; `DIFFERENCES.md` says where.

For the batch `numeric`, one assistant, an AI model that the lead directed, listed every
difference, and then wrote the reconciled text and its public account to the lead's
decisions. The lead checked the main entries of the list against the drafts and the
standard, read every box of the five reconciled tables against the PDF, and chose the
working choices with the advisor's independent reading of the
passages; one of them, on question D of [the batch's page](differences/numeric.md),
changed on that reading.

Each family's generated page says how its rule was written: by two blind authors (two
authors, neither of whom saw the other's draft), by one author as an example, or by one
author as a third draft (a rule the lead has written before the authors draft it, as in
the last item above). Every rule in the repository today was reconciled from the drafts of two
blind authors. The
shared definitions under `Codicil/Types/` and `Codicil/Exceptions/` were drafted by two
blind authors and reconciled. A few declarations were added to them afterwards by one
author, to carry out a decision of the maintainer. Such a decision has also changed a
definition: one case of the verification type now follows the decision of 2026-12-21 on
finding F-011.
[The definitions page](generated/definitions.md) says of each definition which it is.

## 4. Checks before anything is published

Before each push:

- the library builds, which checks every proof;
- the audit runs `#print axioms` on every theorem, to list the axioms each theorem
  depends on, and looks for the constructs the project does not allow
  ([`ALLOWED.md`](../ALLOWED.md));
- the pages under [`docs/generated/`](generated/README.md) are regenerated, and what is
  committed must be exactly what the source generates;
- the driver's tests pass (`scripts/check_tests.sh`);
- the documentation site builds, and its builder's tests pass;
- the links between the files of the repository are checked (`scripts/check_links.py`);
- the advisor reviews the final state of what is to be pushed.

The first six also run in the repository's CI workflow, on every push to `main` and
on every pull request. The workflow also checks the brand files against their manifest,
the shell scripts with shellcheck and its own workflow files with actionlint. The
workflow fails if any of them fails.

These checks show that the proofs hold and that the pages match the source. They do
not show that a rule reads the standard correctly. That is checked by reading the rule
beside the passage it cites (each family's [generated page](generated/README.md) gives
the citation of each clause), and by anyone who reads a rule and opens an issue. From
the first batch on, it will also be checked by the second author's independent draft
of the same rule.

## 5. Observing implementations

The [charter](../CHARTER.md), sections 2, 3 and 5, sets the rule: no rule rests on an
implementation, and observations are kept apart from the rules. The procedure is:

1. **The reading comes first.** A batch, with its findings, its working choices and the
   other readings of each finding, is committed before any observation of it is made.
   The commit is recorded with the batch.
2. **The lead writes an observation request** for a finding: the smallest instruction
   sequence for which the readings give different verdicts, and the verdict each
   reading gives. The request says nothing about what an implementation might do.
   Requests are in [`observations/`](../observations/README.md).
3. **Observers run the cases** on named implementations, with the versions recorded.
   They take the cases from this repository as published, run each implementation as a
   black box, and note its verdict.
4. **The results go to the maintainer.** The authors, the lead and the advisor do not
   see them until the maintainer passes them on with a ruling.
5. **Only a ruling may cite an observation.** The authors, the lead and the advisor may
   not argue from one. Where the text is clear and an implementation differs, the rule
   follows the text, and the difference is listed as a *divergence* with the
   observation's identifier.
6. **A ruling on the text does not end observation.** A request may be written for a
   finding that is already ruled. A result that differs from the ruling is recorded as
   a divergence. It does not change the ruling by itself.

The requests written so far are listed in
[`observations/README.md`](../observations/README.md). No observation has been made.

## 6. The generated pages

[`Tools/GenDocs.lean`](../Tools/GenDocs.lean) works in two steps. It first writes
everything the pages show to one data file,
[`docs/generated/codicil.json`](generated/codicil.json). The file lists the families,
the groups of shared clauses and the judgments on a whole method. For each clause it gives
the kind, the sources and
the Lean line that states it. It also lists the findings with their readings, the
rulings, the conventions, the definitions the rules use, the headings of the augments
document, and the sections of the standard that are cited. The generator then reads
that file back and renders every page from it and from nothing else.

Every family, clause, finding, ruling and cited section has an identifier that does
not change when a page is moved or renamed: a family name, a dotted clause name such
as `callvirt.calls.method`, a finding identifier such as `F-006`, a ruling identifier such
as `R-001`, or a section number such as `III.3.19`. Links use these identifiers.

## 7. Planned work

**A documentation site.** The maintainer asked for a site on GitHub Pages on 2026-12-28.
The program that builds it is written: [`site/build.py`](../site/build.py), which
[`site/README.md`](../site/README.md) describes. It renders static pages from the same
data file as the pages in section 6. The sentences of the pages that are not in the data
are in one file, [`site/text.json`](../site/text.json), which the lead writes and the
advisor reviews; the builder holds titles, headings and labels, and the line on the
project's status. The addresses of its pages are the identifiers of that section. It copies
the brand files that it uses as they are, and it carries the notice of
[`NOTICE.md`](../NOTICE.md), since the pages quote the standard. The site is set in
Newsreader. [`site/fonts/`](../site/fonts/) holds the publisher's four font files,
unchanged, and their licence. The builder checks each font file and the licence against a
manifest before it copies them. The notice names the four font files. The builder needs
Python and no other dependency. Each page has one script, written by hand, which adds a search and
filters. For the search, the script loads one more file of the site, which the builder
makes from the data. Every page reads and links without the script, no script is written
into a page, and nothing is loaded from another site. The builder is tested, not proved:
its tests show that it does what their author expected, and nothing about the rules. The
site is published by the workflow `pages.yml` each time the CI workflow has succeeded on `main`. The CI workflow builds the site and
publishes nothing.

**A command-line driver.** The driver and its input format are written for one
instruction and for a whole method. Anyone can give the checker an instruction from
outside, with the state before it and what the rules take as given, and get its verdict
and the clauses that failed. [`driver.md`](driver.md) gives the format. The driver uses the same stable
identifiers as the generated data file (section 6). It is tooling, outside the
specification library, and it adds no judgment of its own. It is tested, not proved:
`scripts/check_tests.sh` compares its answers on the cases of
[`tests/check/`](../tests/check/cases.txt) with those expected. The CI workflow runs
that script. For a case that is a whole method the driver builds the input of the
module that follows a method of real instructions, runs the library's solver on it in one
order of the visits, and prints what it gave: a certificate, a rejection, or no verdict.
It makes two parts of that input itself. One is the measure along the base classes that
the library asks for, with a proof that it is one, which the audit checks. The other is
the test for the merge, which is one of two procedures of the library for
verifier-assignable-to. The "no" of the stronger one is proved right for a program whose
tables meet stated conditions; the driver asks it where the rows of the case meet them,
with a proof of that, which the audit checks too, and asks the other where they do not.
Where the procedure does not settle a comparison that the merge needs as the method is
followed, the driver answers `undecided`. The driver ships with milestone 2.

**The batches of the first slice.** The rules for the first slice are to be drafted
in six batches, each by two authors as in section 2. All six have been drafted and
reconciled. The
maintainer decided on 2026-12-20 that the batches may start once three things are
true:

- the maintainer's decisions on the shared definitions are recorded in the repository,
  checked by the advisor and published, with the checks of section 4 passing;
- the tool that starts an author saves the output of the test that the sandbox runs
  when it starts (section 2, *How an author is confined*);
- the advisor has approved the brief of each batch before that batch starts, as for the
  first two batches.

1. `relations-decide`: a procedure that decides the three type relations
   (compatible-with, assignable-to and verifier-assignable-to) for a given program,
   with a proof that it agrees with the relations as the shared definitions state
   them. The rules need it for every condition that tests a relation, and so does the
   command-line driver, so it comes before any batch of rules. **Drafted and
   reconciled:** [the differences](differences/relations-decide.md). The library keeps
   both authors' procedures and one combined answer. All are proved sound, and none is
   complete for every program. The conditions under which each is proved complete are not
   conditions on a program's declarations. The standard's passages on the hierarchy of
   classes do not imply the condition of the search from the goal: an example in the
   library meets them and not the condition. Whether they imply the conditions of the
   search of a universe is open, and is listed with the conditions on the input
   ([`shared-conditions.md`](shared-conditions.md), section 2.3).
2. `loads-stores`: `ldarg`, `ldarga`, `starg`, `ldloc`, `ldloca`, `stloc`, `ldc.i4`,
   `ldc.i8`, `ldnull`, `ldstr`, `dup`, `pop` and `nop`. The floating-point constants,
   `ldc.r4` and `ldc.r8`, are not in the first slice. **Drafted and reconciled,**
   except `ldloc`, which was the example the authors were given:
   [the differences](differences/loads-stores.md). Two questions of reading stay
   open: the maintainer decided on 2026-12-21 that their working choices stand until the
   cases of requests OR-019 and OR-020 have been observed. The rule for `ldloc` was drafted
   afterwards in a batch of its own, `ldloc` (section 2), and is **reconciled** too:
   [the differences](differences/ldloc.md). Its one question of reading stays open: the
   maintainer decided on 2026-12-24 that its working choice stands until the case of request
   OR-003 has been observed. The rule for an instruction with its prefixes (`Codicil/Instr.lean`)
   includes all thirteen families.
3. `numeric`: `add`, `sub`, `mul`, `and`, `or`, `xor`, `shl`, `ceq` and the `conv`
   instructions of the first slice (`conv.i`, `conv.i8`, `conv.u`, `conv.u2` and `conv.u8`).
   **Drafted and reconciled:** [the differences](differences/numeric.md). Of two questions of
   reading, the maintainer ruled on one on 2026-12-22 (R-003). The other stays open: its working
   choice stands until the cases of requests OR-023 and OR-036 have been observed. The rule
   for an instruction with its prefixes includes these nine families.
4. `branches`: `br`, the conditional branches, `switch`, `ret`, `leave`, `throw`,
   `rethrow`, `endfilter` and `endfinally`: twenty families. **Drafted and reconciled:**
   [the differences](differences/branches.md). One question of reading stays open: the
   maintainer decided on 2026-12-22 that its working choice stands until the cases of request OR-034
   have been observed. The rule for an instruction with its prefixes includes all twenty families.
5. `objects`: `box`, `initobj`, `isinst`, `ldflda`, `ldsfld`, `stfld`, `ldobj`, the
   `ldind` and `stind` instructions, `newarr`, `newobj`, `stelem.ref` and `ldtoken`. Of the
   `stind` instructions the first slice has `stind.i4` and `stind.i8`. **Drafted and
   reconciled:** [the differences](differences/objects.md). Four questions of reading stay
   open: the maintainer decided on 2026-12-22 that their working choices stand until the cases of
   requests OR-024 to OR-027 have been observed. The rule for an instruction with its prefixes
   includes these thirteen families.
6. `calls-prefixes`: `call`, `callvirt` and the prefixes `constrained.`, `no.`,
   `readonly.`, `tail.`, `unaligned.` and `volatile.`. **Drafted and reconciled:**
   [the differences](differences/calls-prefixes.md). Three questions of reading stay
   open: the maintainer decided on 2026-12-22 that their working choices stand until the cases of
   requests OR-038, OR-039 (with OR-010) and OR-040 have been observed. The prefixes have one rule, on the list of them. The rule for an
   instruction with its prefixes puts its lines in front of the rule of every family of the first
   slice, `call` and `callvirt` included.

Each batch was reconciled as section 3 says, and its questions of
reading go to the maintainer. A later batch does not wait for the answers unless it
depends on one.

**The judgments on a whole method** come after the rules. The first, the batch
`method-flow`, is drafted and reconciled: [the differences](differences/method-flow.md).
On its five questions of reading the maintainer decided on 2026-12-23 to make no ruling
until their cases have been observed, and the library follows a working choice on each
meanwhile. The lead then wrote the judgment that follows a method with
these trees from its entry, with the certificate checker and the solver of milestone 3
([`Codicil/Method/Whole.lean`](../Codicil/Method/Whole.lean)): the lead wrote the
definitions and the statements of the theorems, and an assistant, an AI model that the
lead directed, wrote the proofs and the examples. One statement of the lead's was false;
the assistant proved that, and the statement was changed. No blind authors drafted this
module. It reads the standard through the four trees only, and its header lists what it
chooses beyond them: choices that the text does not make, on which the maintainer has
not been asked to decide except where a question of the differences page covers one. It
takes what the rule of each instruction gives as something supplied, so that by itself it
is no verdict on a method of real instructions. Where the [charter](../CHARTER.md), section
4, speaks of a map from blocks to stack states, the certificate of this library keeps a
frame for each instruction that control reaches. The maintainer confirmed on 2026-12-24
that such a map satisfies the charter, which stays as it is.

The second, the batch `method-marks`, is drafted and reconciled too:
[the differences](differences/method-marks.md). It says what the open component of a
frame holds: in a constructor, whether another constructor has still to be called on
`this`, and for each value on the stack whether it is that uninitialized `this` and
whether it is the result of `ldarg.0`. Each draft also stated conditions on what it
kept. The reconciled judgment states none: the rules of the instructions already test
the conditions that are kept under the working choices, each with its finding, and the
judgment gives what they read, as named functions. The differences page says what became
of each condition of a draft. An assistant, an AI model that the lead directed, wrote the reconciled module
to the lead's decisions on each difference, with its proofs and examples; the lead read
it and wrote the pages. Three questions of reading went to the maintainer (Y, Z and
AA), with a note on three points where both authors read otherwise than a rule that is
already published. The maintainer decided on 2026-12-23: no ruling on Y and AA until
their cases have been observed, and on Z that the library tracks no origin of a managed
pointer for now. The library follows a working choice on each meanwhile.

The lead then joined the two judgments to the rule for an instruction
([`Codicil/Method/Joined.lean`](../Codicil/Method/Joined.lean)): a method of real
instructions is followed with the rule of each instruction, with the decisions on types
found by the combined procedure of the batch `relations-decide`, and with what a rule
takes as given about `this` filled from what `method-marks` keeps. As for the module that
follows a method, the lead wrote the definitions and the statements of the theorems, and
an assistant, an AI model that the lead directed, wrote the proofs and the examples. The
advisor read the definitions before any proof was written and found two faults in them,
which were mended first. No blind authors drafted this module. It reads no passage of the
standard, and its header lists the seven choices that the joining makes; the maintainer has
not been asked to decide on them. [`docs/status.md`](status.md) says what is proved of it
and what is not claimed.

The maintainer's decision on question W of `method-flow` waits, among other things, for
an examination of whether following a method ends. The lead has made it
([`Codicil/Method/Follow/Ends.lean`](../Codicil/Method/Follow/Ends.lean),
[`Codicil/Method/Whole/Ends.lean`](../Codicil/Method/Whole/Ends.lean),
[`Codicil/Method/Joined/Ends.lean`](../Codicil/Method/Joined/Ends.lean)), and
has stated what follows for the solver: with a test that is right for every two types,
bases of the kind of an object reference, and more fuel than the bound on the visits, it
finds a certificate of every accepted method
([`Codicil/Method/Joined/Complete.lean`](../Codicil/Method/Joined/Complete.lean)). The lead set the
argument and the statements, and an assistant, an AI model that the lead directed, wrote
the definitions in their final form, the proofs and the examples. One statement of the
lead's was false as first written, about the ways of taking the next address for which
the bound holds. The assistant proved that, and the statement was changed; some
conditions also came out weaker than the lead had set them. No blind authors drafted these modules, and they read no passage of the
standard. They prove that following ends under stated conditions, within a number of
visits that can be computed beforehand. The third module shows those conditions of the
rules of the library, where the test for verifier-assignable-to is right for every two
types and no class or delegate is declared to extend a managed pointer of either kind.
There the assistant found
that the condition on the program which the lead had named was not enough, and that a
method can be neither accepted nor rejected, and proved an example of each. No test that
can be run is proved right for every two types, so nothing is proved of a run of the
command-line driver.

The tests that show that one type is not verifier-assignable-to another
([`Codicil/Types/Decide/Apart.lean`](../Codicil/Types/Decide/Apart.lean) and the files
beside it) were made in the same way, after the batch `relations-decide`: an assistant
found them at the lead's direction and wrote the proofs and the examples to statements
that the lead set, and the advisor reviewed the design before the combined procedure of
that batch was changed to ask three of them. No blind authors drafted them.

The command-line driver then gained its second kind of case, a whole method (above,
under *A command-line driver*): an assistant, an AI model that the lead directed, wrote
it to the lead's design.

**The additional requirement of family access.** Where a member is reached under family
access, §I.8.5.3.2 asks more of verifiable code: "the reference shall be made through an
item whose exact type supports the exact type of the referent". That depends on the type
of the item on the stack, and no rule of the first slice tests it. The clauses on
accessibility of `call`, `callvirt`, `ldflda` and `stfld` say that it is left out, with
findings F-287 and F-155. The maintainer decided on 2026-12-24 to keep it out of the
judgments on a whole method and of milestones 2 and 3. It is planned work: two authors
will draft it in a batch of its own after those judgments, as section 2 describes, and
the release notes of milestones 2 and 3 will list it as left out.

**Milestone releases.** Three milestones are planned:

1. Milestone 1: the shared definitions and their laws, reconciled and ruled on.
2. Milestone 2: the rules for the first slice, with the driver.
3. Milestone 3: the certificate checker and the solver for that slice.

At each milestone, after the maintainer's approval, a version tag is prepared, with
release notes that say what is proved, what is tested and what is not yet written. The
maintainer publishes the release. The status table in the [README](../README.md) names
the milestone reached. No milestone has been reached yet. The first waits for the
maintainer's rulings on four findings that stay open until their cases have been
observed (F-020, F-028, F-060 and F-061). It may carry the other open findings, listed
in its release notes.
