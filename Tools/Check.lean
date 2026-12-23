import Tools.Case

/-!
# The command-line driver

Run with `scripts/check.sh CASE.json [--reading NAME] [--fuel N]`. It reads one case, runs the
library's checker on it (`Codicil.stepWith`, in `Codicil/Instr/Decide.lean`), and prints what
the checker gave, as one JSON document. `docs/driver.md` describes the input, the output and
the exit codes.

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

def usage : String := "Use: scripts/check.sh CASE.json [--reading NAME] [--fuel N]"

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
  | o, x :: rest =>
    if x == "--reading" || x == "--fuel" then .error s!"{x} needs a value"
    else if x.startsWith "-" then .error s!"there is no option {x}"
    else if o.file.isSome then .error "more than one case is given"
    else options { o with file := some x } rest

/-! ## The output -/

/-- The exit codes. Codes 1 and 2 are left alone, since a failed build and a shell give them. -/
def exitCode : String → UInt32
  | "accepted" => 0
  | "invalid" => 10
  | "unverifiable" => 11
  | "undecided" => 12
  | "outside the slice" => 13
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
  let print (a : String) (fields : List (String × Json)) : IO UInt32 := do
    Tools.print ([("answer", Json.str a)] ++ fields
      ++ [("kind", .str "instruction"), ("reading", .str name), ("fuel", num fuel)])
    return exitCode a
  match readCase reading text with
  | .error (.input path message) => printError inputError "input" (some path) message
  | .error (.outside instruction) => print "outside the slice" [("instruction", .str instruction)]
  | .ok c =>
    let (a, fields) := answer name fuel c
    print a fields

end Codicil.Tools

def main (arguments : List String) : IO UInt32 := Codicil.Tools.run arguments
