import Tools.Case

/-!
# The command-line driver

Run with `scripts/check.sh CASE.json [--reading NAME] [--fuel N] [--visits N]`. It reads one case,
runs the library on it, and prints what the library gave, as one JSON document. A case is one
instruction, for the checker `Codicil.stepWith` (`Codicil/Instr/Decide.lean`), or a whole method, for
the solver `Codicil.Method.Joined.solve` (`Codicil/Method/Joined.lean`), which `Tools/Follow.lean`
runs. `docs/driver.md` describes the input, the output and the exit codes.

The driver adds no judgment of its own. Its answer is computed by interpreted code and is not
checked by Lean's kernel: the driver is tested, not proved.

This file is a tool, not part of the specification. `Tools/Case.lean` reads the case.
-/

open Lean (Json)
open Codicil
open Codicil.Types (Ty Reading)

namespace Codicil.Tools

/-! ## The options -/

/-- The named readings of `Codicil/Types/Types.lean`. -/
def readings : List (String × Reading) :=
  [ ("working", .working), ("vectorsInRule6", .vectorsInRule6)
  , ("controlledAsOrdinary", .controlledAsOrdinary)
  , ("unmanagedNativeAtIntermediate", .unmanagedNativeAtIntermediate)
  , ("unmanagedAsOwnType", .unmanagedAsOwnType) ]

/-- The fuel unless `--fuel` gives another. It is the fuel of the library's own examples. -/
def defaultFuel : Nat := 40

structure Options where
  file : Option String := none
  reading : Option String := none
  fuel : Option Nat := none
  visits : Option Nat := none

/-- The bound on the visits of a method with this many instructions, unless `--visits` gives
another. -/
def defaultVisits (starts : Nat) : Nat := max 100 (100 * starts)

def usage : String :=
  "Use: scripts/check.sh CASE.json [--reading NAME] [--fuel N] [--visits N]"

/-- Read the command line, or say what is wrong with it. -/
def options : Options → List String → Except String Options
  | o, [] => .ok o
  | o, "--reading" :: name :: rest =>
    if o.reading.isSome then .error "--reading is given twice"
    else if (readings.lookup name).isNone then
      .error s!"\"{name}\" is not a reading. The readings are {", ".intercalate (readings.map (·.1))}"
    else options { o with reading := some name } rest
  | o, "--fuel" :: n :: rest =>
    if o.fuel.isSome then .error "--fuel is given twice"
    else match n.toNat? with
      | some n => options { o with fuel := some n } rest
      | none => .error s!"\"{n}\" is not a natural number, which --fuel takes"
  | o, "--visits" :: n :: rest =>
    if o.visits.isSome then .error "--visits is given twice"
    else match n.toNat? with
      | some n => options { o with visits := some n } rest
      | none => .error s!"\"{n}\" is not a natural number, which --visits takes"
  | o, x :: rest =>
    if ["--reading", "--fuel", "--visits"].contains x then .error s!"{x} needs a value"
    else if x.startsWith "-" then .error s!"there is no option {x}"
    else if o.file.isSome then .error "more than one case is given"
    else options { o with file := some x } rest

/-! ## The output -/

/-- The exit codes for a case that is one instruction. Codes 1 and 2 are left alone, since a failed
build and a shell give them. -/
def exitCode : String → UInt32
  | "accepted" => 0
  | "invalid" => 10
  | "unverifiable" => 11
  | "undecided" => 12
  | "outside the slice" => 13
  | _ => 1
/-- The exit codes for a case that is a whole method. None is one of the codes for an instruction. -/
def methodExitCode : String → UInt32
  | "certified" => 30
  | "rejected" => 31
  | "undecided" => 32
  | "not finished" => 33
  | "outside the slice" => 34
  | _ => 1
def inputError : UInt32 := 20
def useError : UInt32 := 21

def stateJson (s : State Ty) : Json :=
  Json.mkObj [("stack", .arr (s.stack.map tyJson).toArray)]

/-- Where control goes, and with what state: the fields of `Codicil.Succ`. -/
def succJson (σ : Succ Ty) : Json := Json.mkObj
  [ ("next", (σ.next.map stateJson).getD .null)
  , ("jumps", .arr (σ.jumps.map fun (target, s) => .arr #[num target, stateJson s]).toArray) ]

def strings (xs : List String) : Json := .arr (xs.map Json.str).toArray

/-- Printed beside `restsOn` and `basis` under a reading other than the working one. -/
def otherReading : String :=
  "restsOn and basis are computed against the library's working choices. The records of the \
   findings describe the working choice, not the reading that this run used."

/-- What the checker gave: the answer, and the fields that go with it. -/
def answer (reading : String) (fuel : Nat) (c : Case) : String × List (String × Json) :=
  match stepWith fuel c.method c.facts c.pc c.instr c.state with
  | .undecided f => ("undecided", [("judgment", factJson f)])
  | .found r =>
    let shape := c.instr.shape
    let grounds : List (String × Json) :=
      [ ("restsOn", strings ((r.restsOn shape).map fun f => (Findings.info f).id))
      , ("basis", (r.basis shape).describe) ]
        ++ if reading == "working" then [] else [("note", Json.str otherReading)]
    match r, r.verdict? with
    | .ok σ, _ => ("accepted", ("succ", succJson σ) :: grounds)
    | .fail cs, some .invalid => ("invalid", ("failed", strings (cs.map clauseId)) :: grounds)
    | .fail cs, _ => ("unverifiable", ("failed", strings (cs.map clauseId)) :: grounds)

/-! ### What following a method gave -/

section Whole

open Codicil.Method Codicil.Method.Joined
open Codicil.Method.Marks (Tracked Mark)

def markJson (m : Mark) : Json := Json.mkObj [("direct", .bool m.direct), ("raw", .bool m.raw)]

/-- What is kept for an instruction: the stack, whether a constructor is owed, and the marks. -/
def frameJson (f : Frame Ty Tracked) : Json := Json.mkObj
  [ ("stack", .arr (f.state.stack.map tyJson).toArray), ("owed", .bool f.more.owed)
  , ("marks", .arr (f.more.stack.map markJson).toArray) ]

/-- A clause that failed: its identifier, and its own kind, as `docs/generated/codicil.json` has
them. -/
def failedJson (c : LibraryClause) : Json :=
  Json.mkObj <| ("id", Json.str (libraryClauseId c)) :: match (Clauses.info c).kind with
    | .requires .invalid => [("kind", "requires"), ("verdict", "invalid")]
    | .requires .unverifiable => [("kind", "requires"), ("verdict", "unverifiable")]
    | .defines => [("kind", "defines")]
    | .allows => [("kind", "allows")]

/-- Printed for a method under a reading other than the working one. -/
def otherReadingOfMethod : String :=
  "The rules of the instructions take the reading of this run. The merge where paths meet reads the \
   relation on types under the library's working choices, whatever the reading."

/-- The note for a method, where the reading is not the working one. It says more where the answer
has `restsOn`. -/
def methodNote (reading : String) (fields : List (String × Json)) : List (String × Json) :=
  if reading == "working" then [] else
    let grounds := if (fields.lookup "restsOn").isSome then " " ++ otherReading else ""
    [("note", Json.str (otherReadingOfMethod ++ grounds))]

def failures (cs : List LibraryClause) : String × Json :=
  ("failed", .arr (cs.map failedJson).toArray)

/-- The clauses that a refusal names. -/
def refusalClauses : Whole.Refusal Why → List LibraryClause
  | .clauses cs => cs.map .methodFlow
  | .rule (.failed cs) => cs.map .instr
  | _ => []

/-- What a refusal says. -/
def refusalFields (r : Whole.Refusal Why) : List (String × Json) :=
  match r with
  | .clauses _ | .rule (.failed _) => [failures (refusalClauses r)]
  | .rule (.undecided j) => [("judgment", factJson j)]
  | .rule .notGiven | .noInstruction _ => [("noInstruction", true)]

def originJson : Origin → Json
  | .entry => make "entry" []
  | .instruction pc => make "instruction" [num pc]

/-- An arrival at an address, from the entry or from an instruction. -/
def arrivalFields (o : Origin) (target : Nat) (arriving : Frame Ty Tracked) :
    List (String × Json) :=
  [("at", "arrival"), ("address", num target), ("from", originJson o), ("arriving", frameJson arriving)]

def originFields : Origin → List (String × Json)
  | .entry => [("at", "entry")]
  | .instruction pc => [("at", "instruction"), ("address", num pc)]

/-- One thing that the checker finds wrong with the frames kept. -/
def faultJson : Fault (Frame Ty Tracked) (Whole.Refusal Why) → Json
  | .refused o r => Json.mkObj (("fault", Json.str "refused") :: originFields o ++ refusalFields r)
  | .noFrame o t f => Json.mkObj (("fault", Json.str "noFrame") :: arrivalFields o t f)
  | .arrivalRefused o t f k r => Json.mkObj
      (("fault", Json.str "arrivalRefused") :: arrivalFields o t f ++ ("kept", frameJson k) :: refusalFields r)
  | .wouldChange o t f k g => Json.mkObj
      (("fault", Json.str "wouldChange") :: arrivalFields o t f ++ [("kept", frameJson k), ("to", frameJson g)])

/-- What a rejection rests on: the findings that the failed clauses cite, and their weakest basis.
Nothing where no clause failed. -/
def groundsOf (cs : List LibraryClause) : List (String × Json) :=
  if cs.isEmpty then [] else
    let fs := (cs.flatMap Clauses.findingsOf).eraseDups
    [ ("restsOn", strings (fs.map fun f => (Findings.info f).id))
    , ("basis", (Basis.weakest (fs.map fun f => (Findings.info f).basis)).describe) ]

def lexicalClauses : Whole.LexicalFault → List LibraryClause
  | .notDecoded _ => []
  | .failed _ cs => cs.map .methodFlow

def lexicalJson (x : Whole.LexicalFault) : Json := Json.mkObj <| match x with
  | .notDecoded pc => [("address", num pc), ("noInstruction", true)]
  | .failed pc _ => [("address", num pc), failures (lexicalClauses x)]

/-- The frames kept, each with its address, in the order of the addresses. -/
def keptJson (k : Kept (Frame Ty Tracked)) : Json :=
  let addresses := (k.addresses.eraseDups.toArray.qsort (· < ·)).toList
  .arr (addresses.filterMap fun pc =>
    (k.frame pc).map fun f => .arr #[num pc, frameJson f]).toArray

/-- What the solver gave: the answer, and the fields that go with it. -/
def methodAnswer (x : Input) (visits : Nat) :
    Except (List Nat) (Whole.Solved Tracked Why) → String × List (String × Json)
  | .error addresses =>
    ("rejected", [("why", Json.str "below zero"), ("addresses", .arr (addresses.map num).toArray)])
  | .ok (.lexical faults) =>
    ("rejected", [("why", Json.str "lexical"), ("faults", .arr (faults.map lexicalJson).toArray)]
      ++ groundsOf (faults.flatMap lexicalClauses))
  | .ok (.checked (.kept k)) =>
    ("certified", [("kept", keptJson k), ("visited", num (visited (guarded x) visits))])
  | .ok (.checked (.unsettled _ faults)) =>
    ("not finished", [("why", Json.str "checker"), ("faults", .arr (faults.map faultJson).toArray)])
  | .ok (.checked (.outOfFuel w)) =>
    ("not finished", [("why", Json.str "visits"), ("todo", .arr (w.todo.map num).toArray)])
  | .ok (.checked (.stopped st)) =>
    let (place, r) := match st with
      | .refused o r => (originFields o, r)
      | .arrivalRefused o t f k r => (arrivalFields o t f ++ [("kept", (k.map frameJson).getD .null)], r)
    let place := ("where", Json.mkObj place)
    if unsettled st || guardAnswered (.ok (.checked (.stopped st))) then
      ("undecided", place :: refusalFields r)
    else
      ("rejected", [("why", Json.str "stopped"), place] ++ refusalFields r
        ++ groundsOf (refusalClauses r))

end Whole

/-- The commit of the checkout that the driver runs in, or `unknown` where the current folder,
which `scripts/check.sh` makes the root of the repository, is not the root of a git checkout. -/
def commit : IO String := do
  try
    let out ← IO.Process.output { cmd := "git", args := #["rev-parse", "--show-cdup", "HEAD"] }
    match out.exitCode, out.stdout.splitOn "\n" with
    | 0, "" :: hash :: _ => return hash
    | _, _ => return "unknown"
  catch _ => return "unknown"

/-- Print an object with its fields in the order given, each from a line of its own. No string
in JSON holds a line break as such, so the lines of a value can be moved to the right. -/
def print (fields : List (String × Json)) : IO Unit := do
  let line : String × Json → String := fun (name, value) =>
    s!"  \"{name}\": " ++ (value.pretty 90).replace "\n" "\n  "
  let fields := fields ++ [("commit", Json.str (← commit))]
  IO.println ("{\n" ++ ",\n".intercalate (fields.map line) ++ "\n}")

/-- An error of the input, with the path of the place in the case, or of use, with none. -/
def printError (code : UInt32) (kind : String) (path : Option String) (message : String) :
    IO UInt32 := do
  print ([("error", Json.str kind)] ++ (path.map fun p => ("path", Json.str p)).toList
    ++ [("message", .str message)])
  return code

def run (arguments : List String) : IO UInt32 := do
  let o ← match options {} arguments with
    | .ok o => pure o
    | .error e => return ← printError useError "use" none s!"{e}. {usage}"
  let some file := o.file | printError useError "use" none s!"no case is given. {usage}"
  let name := o.reading.getD "working"
  let some reading := readings.lookup name | printError useError "use" none "no such reading"
  let fuel := o.fuel.getD defaultFuel
  -- `scripts/check.sh` runs the driver from the root of the repository, and says here where the
  -- user stood, so that a relative path means what it meant there.
  let base := (← IO.getEnv "CODICIL_CHECK_FROM").getD "."
  let some text ← (some <$> IO.FS.readFile (System.FilePath.mk base / file)) <|> pure none
    | printError useError "use" none s!"\"{file}\" cannot be read as a file of UTF-8 text"
  let print (kind a : String) (fields : List (String × Json)) (visits : List (String × Json)) :=
    Tools.print ([("answer", Json.str a)] ++ fields
      ++ [("kind", .str kind), ("reading", .str name), ("fuel", num fuel)] ++ visits)
  let printInstruction (a : String) (fields : List (String × Json)) : IO UInt32 := do
    if o.visits.isSome then
      return ← printError useError "use" none
        s!"--visits is for a case of the kind \"method\", and this one is an instruction. {usage}"
    print "instruction" a fields []
    return exitCode a
  match readCase reading fuel text with
  | .error (.input path message) => printError inputError "input" (some path) message
  | .error (.outside instruction) =>
    printInstruction "outside the slice" [("instruction", .str instruction)]
  | .ok (.instruction c) =>
    let (a, fields) := answer name fuel c
    printInstruction a fields
  | .ok (.method c) =>
    let visits := o.visits.getD (defaultVisits c.starts)
    let printMethod (a : String) (fields : List (String × Json)) : IO UInt32 := do
      print "method" a fields [("visits", num visits)]
      return methodExitCode a
    match c.input with
    | .error (pc, instruction) =>
      printMethod "outside the slice" [("address", num pc), ("instruction", .str instruction)]
    | .ok x =>
      let given := follow x visits
      -- Where the guard on the arrivals did not answer, the library's own solver must agree.
      unless agrees x visits given do
        IO.eprintln "The driver is wrong: its answer is not that of Codicil.Method.Joined.solve."
        return 1
      let (a, fields) := methodAnswer x visits given
      printMethod a (fields ++ methodNote name fields)

end Codicil.Tools

def main (arguments : List String) : IO UInt32 := Codicil.Tools.run arguments
