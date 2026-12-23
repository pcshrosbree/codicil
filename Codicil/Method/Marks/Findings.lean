import Codicil.Method.Flow.Findings
import Codicil.Families.Objects

/-!
# Findings on what is kept of `this` along the paths of a method

The places where the texts do not settle what `Codicil/Method/Marks.lean` states. The judgment was
reconciled from the drafts of two authors, each of whom worked from the sources without seeing the
other's draft. Each finding says what each author's draft did where the two differ, or where only
one of them raised the question.

F-329 is about the entry of a method, F-330 to F-334 about an instruction, F-335 and F-336 about two
paths that meet, F-337 and F-338 about the entry of a filter or a handler. No clause cites the last
two: F-339 is about what the body of a method contains, and F-340 about what the judgment does not
keep.

Questions on this ground that the library already records are not repeated. `Cited` lists the
findings that a clause of the judgment may cite: those of this module; those that a clause of the
judgment on control flow may cite, which include those of the branches, of the loads and stores and
of the calls; and those of the instructions on objects.
-/

namespace Codicil.Method.Marks

open Codicil
open Codicil.Method.Flow (std)

/-! ## Places that several findings and clauses cite -/

/-- When a constructor may return. The standard prints “construct” where it means constructor. -/
def mayReturn : Place :=
  std .III [1, 8, 1, 4] "paragraph 2, sentence 1 (“An object constructor shall not return unless a \
    constructor for the base class or a different construct for the object’s class has been called on \
    the newly constructed object.”; “construct” is so printed)"

/-- Until when `this` is treated as uninitialized. -/
def treatedAs : Place :=
  std .III [1, 8, 1, 4] "paragraph 2, sentence 2 (“The verification algorithm shall treat the this \
    pointer as uninitialized unless the base class constructor has been called.”)"

/-- What may be done with an uninitialized `this`. -/
def noOperations : Place :=
  std .III [1, 8, 1, 4] "paragraph 2, sentence 3 (“No operations can be performed on an uninitialized \
    this except for storing into and loading from the object’s fields.”)"

/-- The note on a catch block. It is informative. -/
def catchNote : Place :=
  std .III [1, 8, 1, 4] "the note, informative (“If the constructor generates an exception the this \
    pointer in the corresponding catch block is still uninitialized.”)"

/-- The condition on the instance of a call that is not virtual. -/
def resultOfLdarg0 : Place :=
  std .III [3, 19] "Verifiability, the paragraph beginning “When using the call opcode to call a \
    non-final virtual method” (“verification checks that the instance reference to the method being \
    called is the result of ldarg.s 0, ldarg 0 or ldarg.0 and the caller’s body does not contain \
    starg.s 0, starg 0 or ldarga.s 0, ldarga 0.”)"

/-- The rationale of that condition. It is informative. -/
def sameThis : Place :=
  std .III [3, 19] "Verifiability, the rationale after that paragraph, informative (“in the case where \
    the subclass methods calls one of its superclasses using the same this object reference”)"

/-- The calls of a constructor that verification treats apart. -/
def specialCases : Place :=
  std .III [3, 19] "Verifiability, the paragraph beginning “The call instruction can also be used” \
    (“to call an object’s base class constructor, or to initialize a value type location by calling \
    an appropriate constructor, both of which are treated as special cases by verification”)"

/-- What `dup` does. -/
def duplicates : Place :=
  std .III [3, 33] "Description (“The dup instruction duplicates the top element of the stack.”)"

/-- That where two paths meet the stack states are merged. -/
def merged : Place :=
  std .III [1, 8, 1, 3] "paragraph 1 (“it shall merge the simulated stack state with any existing \
    stack state at the next CIL instruction in the flow”)"

/-- That the merge is one of types, slot by slot. -/
def slotBySlot : Place :=
  std .III [1, 8, 1, 3] "paragraph 2 (“If they match, then the overall merge shall be computed by \
    merging the states slot-by-slot as follows.”) and rules 1 to 4, which are about types"

/-! ## The findings -/

inductive FindingId where
  -- the entry of the method
  | valueTypeConstructor
  -- an instruction
  | staticCaller | copies | whatConstructs | certainlyThis | laterCall
  -- two paths that meet
  | pathsDiffer | onePath
  -- the entry of a filter or a handler
  | handlerEntry | whichConstructor
  -- cited by no clause
  | bodyScan | pointerOrigins
  deriving DecidableEq, Repr

def FindingId.info : FindingId → Finding
  | .valueTypeConstructor =>
    { number := 329
      kind := .ambiguous
      about :=
        [ mayReturn, treatedAs
        , std .I [8, 9, 7] "item 5 (“Unlike object types, instances of value types do not require a \
            constructor to be called when an instance is created.”), and item 3 (“A value type does \
            not inherit”)"
        , std .I [8, 9, 6, 6] "CLS Rule 21, last sentence (“This does not apply to value types, which \
            need not have constructors.”)"
        , std .II [13, 2] "paragraph 1 (“value types can have both instance constructors”)" ]
      summary := "§III.1.8.1.4 speaks of “an object constructor” and of the constructor of the base \
        class. Is an instance constructor of a value type an object constructor, so that it has to \
        call another before it returns, and its this is uninitialized until then? The section does \
        not say. The rules of the instructions take as given whether an uninitialized this is on the \
        stack, and have no statement on it. Both authors raised this and answered alike."
      workingChoice := "No. A value type is not an object type and does not inherit, so there is no \
        constructor of a base class for it to call. In an instance constructor of a value type no \
        constructor is owed, and no value counts as an uninitialized this."
      alternatives :=
        [ { reading := "It owes one too. An instance constructor of a value type that sets its fields \
              and returns, and calls no other constructor of the type, is then unverifiable."
            effect := .rejectsMore } ] }
  | .staticCaller =>
    { number := 330
      kind := .ambiguous
      about := [ resultOfLdarg0, sameThis ]
      summary := "In a static method argument 0 is a parameter, and not this. Is the result of \
        ldarg 0 there “the result of ldarg.s 0, ldarg 0 or ldarg.0” that §III.3.19 asks for? The \
        sentence names the instruction only. The rationale speaks of the same this object reference. \
        The two authors answered differently. That the caller need not belong to a subclass is the \
        working choice of finding F-269."
      workingChoice := "Author 2's: yes, by the letter of the sentence. What ldarg 0 pushes is its \
        result in every method, static or not."
      alternatives :=
        [ { reading := "Author 1's: only in a method that has a this, as the rationale describes the \
              use. A static method with an object as its first parameter that is ldarg.0, a call of \
              the virtual method System.Object::ToString by the call instruction, pop and ret is \
              accepted under the working choice and unverifiable here."
            effect := .rejectsMore } ] }
  | .copies =>
    { number := 331
      kind := .ambiguous
      about :=
        [ resultOfLdarg0, duplicates
        , std .III [3, 63] "Description, sentence 1 (“pops the top value off the evaluation stack and \
            moves it into local variable number indx”)"
        , std .III [3, 43] "Description, sentence 1 (“pushes the contents of the local variable number \
            indx onto the evaluation stack”)"
        , std .III [4, 6] "Description (“obj (as result) is returned unchanged while verification \
            tracks its type as typeTok”)" ]
      summary := "Is a copy of the result of ldarg 0 still the result of ldarg 0? A copy is made by \
        dup, or by a store to a local variable or an argument and a load from it; and isinst gives \
        back the object that it is given. Both authors raised this and answered alike. Finding F-269 \
        has the condition itself, and in its last other reading a this pointer known to be the \
        caller's own in some other way."
      workingChoice := "Both values that dup leaves are, where the value that it duplicates is. A \
        value that ldloc, or ldarg of another argument, loads is not, whatever was stored there; nor \
        is what isinst gives. Each of these is the result of another instruction. An uninitialized \
        this is followed in the same way: both values that dup leaves would be one. The rule of dup \
        refuses an uninitialized this (finding F-117), so that has an effect only under the other \
        readings of F-117."
      alternatives :=
        [ { reading := "Only the value that ldarg 0 itself pushed is its result, and a copy that dup \
              makes is not."
            effect := .rejectsMore }
        , { reading := "The value is followed through a store and a load back as well, and through an \
              isinst that succeeds: it is the same object."
            effect := .acceptsMore } ] }
  | .whatConstructs =>
    { number := 332
      kind := .ambiguous
      about := [ mayReturn, treatedAs, specialCases ]
      summary := "Which call ends the state in which this is uninitialized? Sentence 1 of \
        §III.1.8.1.4 lets a constructor return once a constructor of the base class, or “a different \
        construct for the object’s class”, has been called. Sentence 2 treats this as uninitialized \
        “unless the base class constructor has been called”, and names no other. Do the two have one \
        set of calls or two, and does a call of the method itself count? Both authors raised this \
        and answered alike. That only call can do it, and callvirt cannot, is the working choice of \
        finding F-279."
      workingChoice := "One set for both: a call of a constructor of the base class, or of a \
        constructor of the own class other than the method itself. A different constructor of the \
        class has to call one in its turn before it returns, so that this is initialized when it has \
        returned. A call of the method itself does not count, since the sentence says “different”. The \
        rule of call lets such a call through (F-279: a constructor of the same class); here it earns \
        nothing, and this is as uninitialized after it as before."
      alternatives :=
        [ { reading := "Two sets, by the letter of sentence 2. A call of a different constructor of \
              the class lets the method return, and this stays uninitialized for use until a \
              constructor of the base class is called."
            effect := .rejectsMore }
        , { reading := "Only a call of a constructor of the base class counts, for return as well."
            effect := .rejectsMore }
        , { reading := "A call of the method itself counts too. A constructor whose only call is one \
              of itself may then return. The rule of ret takes as given whether a constructor of the \
              base class or of the class has been called, which can be read so."
            effect := .acceptsMore } ] }
  | .certainlyThis =>
    { number := 333
      kind := .silent
      about :=
        [ mayReturn
        , std .III [1, 8, 1, 3] "paragraphs 1 and 2, which merge types and nothing else" ]
      summary := "The constructor has to be called “on the newly constructed object”. A slot of the \
        stack may hold this on one path to the call and another object on another. Does a call on it \
        count? The text does not say. Both authors answered alike; neither has a finding on it \
        alone."
      workingChoice := "No. A call counts only where its this pointer is the result of ldarg 0 on \
        every path to it. While a constructor is owed, argument 0 holds the newly constructed object, \
        since the rules of starg and ldarga refuse to change it (findings F-108 and F-104). Any other \
        call is not refused for that: it earns nothing (finding F-290)."
      alternatives :=
        [ { reading := "It counts where the pointer is this on some path. Take a constructor with two \
              paths to one call of the base constructor: on the first it has called that constructor \
              on this already, and the slot holds an argument; on the second it has called none, and \
              the slot holds this. Each path alone may return after the call. Under the working \
              choice the call earns nothing where the paths have met, and the ret after it is \
              refused; under this reading the method is accepted."
            effect := .acceptsMore } ] }
  | .laterCall =>
    { number := 334
      kind := .silent
      about :=
        [ mayReturn, treatedAs, catchNote, merged
        , std .I [8, 9, 6, 6] "CLS Rule 22 (“an object shall not be initialized twice”)" ]
      summary := "A path on which a constructor has been called on this meets one on which none has. \
        this is then uninitialized on some path (finding F-335). Can a call that comes after the \
        meeting end that state? On the path that had constructed this, the constructor then runs a \
        second time. The two authors answered differently. The case is not rare in a protected block \
        that calls the constructor: every instruction of the block arrives at its handler (finding \
        F-313), those before the call with this uninitialized and those after it, such as the leave, \
        with this initialized."
      workingChoice := "Author 1's: yes. After the call a constructor has been called on every path, \
        which is what sentence 1 of §III.1.8.1.4 asks. That one runs twice is allowed by the working \
        choice of finding F-290; the rule against it in §I.8.9.6.6 is a CLS rule."
      alternatives :=
        [ { reading := "Author 2's draft: no. After such a meeting argument 0 is not certainly the \
              uninitialized object, so no later call counts. A constructor that calls the base \
              constructor on one path only, and again where the paths have met, is then unverifiable \
              at its ret; and so is one that calls it in a protected block and again in the catch \
              handler. Author 2's notes foresee such a rejection."
            effect := .rejectsMore } ] }
  | .pathsDiffer =>
    { number := 335
      kind := .silent
      about := [ merged, slotBySlot, treatedAs, noOperations, resultOfLdarg0 ]
      summary := "§III.1.8.1.3 merges the types of two stack states, and says nothing of anything \
        else that is kept. What is kept where two paths meet that differ in whether a constructor is \
        owed, or in whether a slot holds an uninitialized this or the result of ldarg 0? Both authors \
        raised this and answered alike."
      workingChoice := "What can go wrong is kept if it holds on either path: that a constructor is \
        owed, and that a slot holds an uninitialized this. What is guaranteed is kept only if it holds \
        on both: that a slot is the result of ldarg 0. The meeting never fails. So the clause \
        `combine` of the judgment on control flow never fails for this component, and finding F-326, \
        on what such a failure makes the method, has no effect."
      alternatives :=
        [ { reading := "The meeting fails where the two paths differ, as the merge of two stacks fails \
              where their types do not merge."
            effect := .rejectsMore }
        , { reading := "A slot that is the result of ldarg 0 on some path counts as such for \
              §III.3.19."
            effect := .acceptsMore }
        , { reading := "What holds on each path is kept apart, and each is checked. One call may then \
              construct this on the only path that still owes a constructor, where on the other path \
              the same slot holds another object."
            effect := .acceptsMore }
        , { reading := "One of the two is kept, and the other is dropped. A use that is wrong on the \
              path that was dropped then passes."
            effect := .acceptsMore } ] }
  | .onePath =>
    { number := 336
      kind := .silent
      about := [ merged, slotBySlot, treatedAs, noOperations ]
      summary := "On one path a constructor has been called on this, and this has then been loaded; \
        on the other none has been called, and the same slot holds another value. Where the two meet, \
        a constructor is owed on some path, and the slot is this on some path, but not on the same \
        one. Is the slot an uninitialized this? The two authors' drafts answered differently, and \
        neither records the question."
      workingChoice := "Author 2's draft: no. A value is restricted only for what it is on one and the \
        same path. That a slot holds an uninitialized this is kept for the slot, from the load on, \
        and is cleared on a path when a constructor is called there."
      alternatives :=
        [ { reading := "Author 1's draft: yes. One flag is kept for the path, and a slot that is this \
              on some path is restricted wherever a constructor is owed on some path. A constructor \
              that on one path calls the base constructor and loads this, on the other loads null, \
              stores the slot in a local variable where the paths meet, and then throws, is accepted \
              under the working choice and unverifiable here."
            effect := .rejectsMore } ] }
  | .handlerEntry =>
    { number := 337
      kind := .silent
      about :=
        [ catchNote, treatedAs
        , std .III [1, 8, 1, 1] "the paragraph beginning “Verification simulates” (“for conditional \
            branches or instructions within a try block there might be more than one such address”)" ]
      summary := "Is this uninitialized where a filter or a handler is entered? The note of \
        §III.1.8.1.4, which is informative, speaks of a catch block, after an exception from a \
        constructor. It says nothing of a filter, a filtered handler, a finally handler or a fault \
        handler. Both authors raised this and answered alike."
      workingChoice := "For each of the five, a constructor is owed on entry exactly if it is owed in \
        the frame from which control enters. Which frame that is, the judgment on control flow says \
        (findings F-313, F-317 and F-318): for an exception raised by the call of the constructor it \
        is the frame before the call, so that the catch block is as the note says."
      alternatives :=
        [ { reading := "In an object constructor every filter and handler is entered with this \
              uninitialized, whatever the frame from which control enters. A constructor whose \
              handler leaves to a ret is then unverifiable even where a constructor was called before \
              the protected block, unless the handler calls one again. The reading accepts nothing \
              that the working choice rejects: where a constructor is owed, no condition of a rule is \
              easier to meet."
            effect := .rejectsMore }
        , { reading := "Only a catch block can be entered with this uninitialized, since the note names \
              no other: in a filter, a filtered handler, a finally handler and a fault handler this \
              counts as constructed."
            effect := .acceptsMore } ] }
  | .whichConstructor =>
    { number := 338
      kind := .ambiguous
      about :=
        [ catchNote, mayReturn
        , std .I [12, 4, 2, 5] "“Some things to notice”, bullets 2 and 3" ]
      summary := "“If the constructor generates an exception”: is that the constructor that is called, \
        or the one that is being verified? And does a call that ends with an exception count as a \
        call? Author 2 raised this; author 1 took the same side within the finding on the entry of a \
        handler."
      workingChoice := "The constructor that is called. Its call counts once it has returned: an \
        exception that the call raises leaves this uninitialized, and one that is raised after the \
        call has returned leaves this constructed."
      alternatives :=
        [ { reading := "The constructor being verified: after any exception within it, this is \
              uninitialized in the catch block, even where a constructor had been called on it before."
            effect := .rejectsMore }
        , { reading := "A call counts even where it ends with an exception, except in a catch block, \
              which is all that the note names. A method may then leave a filtered handler, and \
              return, after a call of the constructor that failed."
            effect := .acceptsMore } ] }
  | .bodyScan =>
    { number := 339
      kind := .ambiguous
      about := [ resultOfLdarg0 ]
      summary := "A call of a virtual method that is not final, by the call instruction, asks that \
        “the caller’s body does not contain starg.s 0, starg 0 or ldarga.s 0, ldarga 0”. Does an \
        instruction that no path reaches count? Both authors raised this and answered alike."
      workingChoice := "Yes. The sentence speaks of what the body contains, and not of what is \
        reached: every instruction of the method counts."
      alternatives :=
        [ { reading := "Only an instruction that some path from the entry reaches counts."
            effect := .acceptsMore } ]
      pending := some "No clause cites this finding. What the body contains is a function of the method \
        (`writesArgument0` in `Codicil/Method/Marks.lean`), which the rule of call takes as given." }
  | .pointerOrigins =>
    { number := 340
      kind := .ambiguous
      about :=
        [ std .I [12, 4, 1, 5, 2] "last paragraph (“For code to be verifiable (see §I.8.8) byref \
            parameters shall only be passed to other methods or referenced via the appropriate stind \
            or ldind instructions.”)"
        , std .I [12, 4, 1, 5, 3] "the paragraph beginning “Like a regular byref parameter” \
            (“verification imposes the same restrictions on the use of typed reference parameters as \
            it does on byref parameters”)"
        , std .III [2, 4] "Correctness, sentence 2 (“In addition, no managed pointers can be passed to \
            the method being called if they point into the stack frame that is about to be removed.”) \
            and Verifiability (“since it does not track pointers into the current frame”)"
        , .augmentHeading "Ref Fields" "III.1.7.7 Opt-in restrictions › III.1.7.7.1 (Version 11 and above) Escaping `this` from value type instance methods"
        , std .III [3, 15] "Verifiability (“the type-consistency of the stack, locals and arguments for \
            every possible path to the destination instruction”)" ]
      summary := "Does verification keep, for a managed pointer, where it came from? Three matters \
        would read it. A parameter that is a managed pointer or a typed reference may only be put to \
        certain uses (findings F-111 and F-146). After tail. no pointer into the frame may be passed \
        (finding F-274). And in a module that opts in, the this of an instance method of a value type \
        may not escape (finding F-213, which left the question to this judgment). A fourth question \
        has the same scope: whether “type-consistency” of the local variables and arguments, where \
        paths meet, asks that the pointers stored in them came from the same place. Author 1 keeps \
        nothing of it. Author 2 keeps three origins for every value, argument, local variable and \
        other place of storage."
      workingChoice := "Author 1's: nothing is kept of it. Author 2's conditions depend on a summary, \
        given for each instruction and not checked, of how pointers flow through storage and through \
        the methods that are called; author 2 says that an incomplete summary can miss an escape. On \
        the call after tail. and on the escape of this, the working choices of F-274 and F-213 state \
        no condition on where a pointer came from, and the rule on escape binds only a module that \
        opts in. On parameters the two authors differ less. F-111 and F-146 allow the stores to \
        arguments and local variables and the instructions on fields and objects, and so does author \
        2's condition. It restricts only the other uses, such as a comparison of the pointer or a \
        branch on it: no rule restricts those for where the pointer came from, and no finding of the \
        rules records the question. Author 2's component holds a function on an unbounded set of \
        places, so two components cannot be compared as following a method needs. A finite table of \
        the arguments and local variables of the method would mend that, so it is not a ground for \
        this choice."
      alternatives :=
        [ { reading := "Author 2's draft: for each value it is kept whether it may point into the \
              frame, whether it may be, or be derived from, the this of a value type, and whether it \
              may come from a parameter that is a managed pointer or a typed reference. The three are \
              followed through copies, storage and the offsets of fields, and joined where paths meet. \
              A pointer from such a parameter may then be copied, stored in an argument or a local \
              variable, dropped, passed to a method, and used by the instructions that load, store or \
              initialize what it points to or that access a field; any other use of it, such as ceq or \
              brfalse, is unverifiable. In a module that opts in, and where no exemption of F-213 holds, a \
              method is invalid if it returns the this of a value type or passes it to any method: \
              every call of one instance method of a value type by another on its own this is \
              then invalid. And a call after tail. that passes a pointer into the frame is invalid, \
              where it is unverifiable in any case."
            effect := .rejectsMore }
        , { reading := "The same, but passing this to a method that does not keep the pointer is no \
              escape. Author 2 records this reading."
            effect := .rejectsMore }
        , { reading := "The pointers stored in a local variable or an argument on two paths that meet \
              shall have come from the same place, or the method is unverifiable. Author 2 records \
              this reading, and does not take it."
            effect := .rejectsMore } ]
      pending := some "No clause cites this finding: under the working choice the judgment keeps \
        nothing of where a managed pointer came from, and so no clause states anything of it." }

def FindingId.all : List FindingId :=
  [ .valueTypeConstructor
  , .staticCaller, .copies, .whatConstructs, .certainlyThis, .laterCall
  , .pathsDiffer, .onePath
  , .handlerEntry, .whichConstructor
  , .bodyScan, .pointerOrigins ]

instance : Findings FindingId where
  info := FindingId.info
  all := FindingId.all

theorem findingsHaveReadings : Codicil.findingsHaveReadings FindingId = true := by decide
theorem rulingsChooseAReading : Codicil.rulingsChooseAReading FindingId = true := by decide

/-- Every finding's effects are established. -/
theorem effectsEstablished :
    FindingId.all.all (fun f => (FindingId.info f).effectsEstablished) = true := by decide

/-- The findings are numbered 329 to 340, in order. -/
theorem numbered :
    FindingId.all.map (fun f => (FindingId.info f).number) = (List.range 12).map (· + 329) := by
  decide

/-- The findings that no clause cites: on what a body contains, and on where a pointer came from. -/
theorem findingsPending :
    FindingId.all.filter (fun f => (FindingId.info f).pending.isSome) =
      [.bodyScan, .pointerOrigins] := by decide

/-! ## The findings that a clause may cite -/

/-- The findings that a clause of the judgment may cite. -/
inductive Cited where
  /-- A finding of this module. -/
  | own (f : FindingId)
  /-- A finding that a clause of the judgment on control flow may cite: one of that judgment, of the
  branches, of the loads and stores or of the calls, among others. -/
  | flow (f : Flow.Cited)
  /-- A finding of the instructions on objects: F-140, on an uninitialized `this` as an operand. -/
  | objects (f : Objects.FindingId)
  deriving DecidableEq, Repr

instance : Findings Cited where
  info
    | .own f => Findings.info f
    | .flow f => Findings.info f
    | .objects f => Findings.info f
  all :=
    (Findings.all (F := FindingId)).map .own
      ++ (Findings.all (F := Flow.Cited)).map .flow
      ++ (Findings.all (F := Objects.FindingId)).map .objects

/-- A finding of this module, as a source of a clause. -/
def own (f : FindingId) : Source Cited := .finding (.own f)
/-- A finding on control flow, as a source of a clause. -/
def onFlow (f : Flow.FindingId) : Source Cited := .finding (.flow (.own f))
/-- A finding of the branches and the other transfers of control, as a source of a clause. -/
def onBranches (f : Branches.FindingId) : Source Cited := .finding (.flow (.branches (.own f)))
/-- A finding of the loads and stores, as a source of a clause. -/
def onLoads (f : LoadsStores.FindingId) : Source Cited :=
  .finding (.flow (.branches (.shared (.own f))))
/-- A finding of the calls, as a source of a clause. -/
def onCalls (f : Calls.FindingId) : Source Cited := .finding (.flow (.calls f))

end Codicil.Method.Marks
