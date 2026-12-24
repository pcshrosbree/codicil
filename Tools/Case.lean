import Lean.Data.Json
import Codicil
import Tools.Ids
import Tools.Height
import Tools.Rows
import Tools.Follow

/-!
# Reading a case, and writing types

The input format of the command-line driver (`Tools/Check.lean`). `docs/driver.md` describes
it for a reader who has not seen the library; this file is what reads it.

The format follows the declarations of the library:

* a structure is a JSON object with the structure's field names;
* a value of an inductive type is the name of its constructor, as a string, or, if the
  constructor has arguments, an array of the name and the arguments in order;
* a list is an array, and an absent optional value is JSON's `null`;
* a function is a table: an array of rows, each an array of the arguments and the value.

Nothing is inferred, and nothing is repaired. A field that is missing, unknown, given twice
or malformed is a problem, reported with its path. What the rows of the tables leave out has
the default stated here and in `docs/driver.md`.

This file is part of the tools, not part of the specification.
-/

open Lean (Json)
open Codicil
open Codicil.Types (Ty Args Width TypeKind ArrayShape ConventionKey Receiver Variance Program Fact)

namespace Codicil.Tools

/-! ## Problems -/

/-- Why a case gives nothing to check. -/
inductive Problem where
  /-- The document is not a case. `path` is the place in the document; empty for the whole. -/
  | input (path message : String)
  /-- The instruction has a name that is not in the first slice. -/
  | outside (name : String)
  deriving Inhabited

abbrev Read (α : Type) := Except Problem α

def bad {α : Type} (path message : String) : Read α := .error (.input path message)

def at' (path : String) (i : Nat) : String := s!"{path}[{i}]"
def dot (path field : String) : String := if path.isEmpty then field else s!"{path}.{field}"

/-- What kind of JSON value it is, for a message. -/
def describe : Json → String
  | .null => "null" | .bool _ => "a truth value" | .num _ => "a number" | .str _ => "a string"
  | .arr _ => "an array" | .obj _ => "an object"

/-! ## The parts of a document -/

/-- A natural number, written without a sign, a point or an exponent that leaves a fraction. -/
def nat (path : String) (j : Json) : Read Nat :=
  match j.getNat? with
  | .ok n => .ok n
  | .error _ => bad path s!"a natural number is expected, and this is {describe j}\
      {if let .num _ := j then " that is not one" else ""}"

def int (path : String) (j : Json) : Read Int :=
  match j.getInt? with
  | .ok n => .ok n
  | .error _ => bad path s!"an integer is expected, and this is {describe j}\
      {if let .num _ := j then " that is not one" else ""}"

def bool (path : String) : Json → Read Bool
  | .bool b => .ok b
  | j => bad path s!"true or false is expected, and this is {describe j}"

def string (path : String) : Json → Read String
  | .str s => .ok s
  | j => bad path s!"a string is expected, and this is {describe j}"

def array (path : String) : Json → Read (List Json)
  | .arr xs => .ok xs.toList
  | j => bad path s!"an array is expected, and this is {describe j}"

/-- A list, item by item. -/
def list {α : Type} (item : String → Json → Read α) (path : String) (j : Json) : Read (List α) := do
  (← array path j).zipIdx.mapM fun (x, i) => item (at' path i) x

/-- An optional value: `null` for none. -/
def option {α : Type} (value : String → Json → Read α) (path : String) : Json → Read (Option α)
  | .null => .ok none
  | j => some <$> value path j

/-- An object whose fields are read one by one. -/
structure Object where
  path : String
  json : Json

/-- An object, whatever its fields. -/
def anyObject (path : String) (j : Json) : Read Object :=
  match j with
  | .obj _ => .ok ⟨path, j⟩
  | _ => bad path s!"an object is expected, and this is {describe j}"

/-- An object with no field but those named. -/
def object (known : List String) (path : String) (j : Json) : Read Object := do
  let .obj fields := j | anyObject path j
  for (name, _) in fields.toList do
    unless known.contains name do
      bad (dot path name) s!"there is no such field here. The fields are {", ".intercalate known}"
  return ⟨path, j⟩

/-- A field that must be there. -/
def Object.field {α : Type} (o : Object) (name : String) (value : String → Json → Read α) :
    Read α :=
  match o.json.getObjVal? name with
  | .ok j => value (dot o.path name) j
  | .error _ => bad (dot o.path name) "the field is missing"

/-- A field that may be left out, and then has the value given. -/
def Object.fieldOr {α : Type} (o : Object) (name : String) (default : α)
    (value : String → Json → Read α) : Read α :=
  match o.json.getObjVal? name with
  | .ok j => value (dot o.path name) j
  | .error _ => .ok default

/-- The constructors of an inductive type, by name, each with the names of its arguments. -/
abbrev Constructors := List (String × List String)

/-- How a constructor is written. -/
def written (name : String) (arguments : List String) : String :=
  if arguments.isEmpty then s!"\"{name}\"" else s!"[\"{name}\", {", ".intercalate arguments}]"

/-- The name of a constructor and its arguments, whatever the name is. -/
def constructorOf (path : String) : Json → Read (String × List Json)
  | .str name => .ok (name, [])
  | .arr xs => match xs.toList with
    | .str name :: arguments => .ok (name, arguments)
    | _ => bad path "the first item of the array must be the name of a constructor"
  | j => bad path s!"a constructor is expected: its name, or an array of its name and its \
      arguments. This is {describe j}"

/-- Check a constructor against its declaration: the arguments, as many as it has. -/
def checkArguments (path : String) (j : Json) (name : String) (arguments : List Json)
    (declared : List String) : Read Unit :=
  if arguments.length ≠ declared.length then
    bad path s!"{name} takes {declared.length} argument(s), and {arguments.length} are given. \
      It is written {written name declared}"
  else match j with
    | .arr _ => if declared.isEmpty then
        bad path s!"{name} takes no argument, and is written {written name []}, without an array"
      else .ok ()
    | _ => .ok ()

/-- A constructor of one of the declared ones, with its arguments, each with its path. -/
def constructor (what : String) (cs : Constructors) (path : String) (j : Json) :
    Read (String × List (String × Json)) := do
  let (name, arguments) ← constructorOf path j
  let some declared := cs.lookup name
    | bad path s!"\"{name}\" is not {what}. The constructors are {", ".intercalate (cs.map (·.1))}"
  checkArguments path j name arguments declared
  return (name, arguments.zipIdx.map fun (x, i) => (at' path (i + 1), x))

/-- A value of a type whose constructors have no arguments. -/
def oneOf {α : Type} (what : String) (values : List (String × α)) (path : String) (j : Json) :
    Read α := do
  let (name, _) ← constructor what (values.map fun (n, _) => (n, [])) path j
  match values.lookup name with
  | some v => return v
  | none => bad path s!"\"{name}\" is not {what}"

/-! ## Types -/

def widths : List (String × Width) :=
  [("w8", .w8), ("w16", .w16), ("w32", .w32), ("w64", .w64), ("native", .native)]
def typeKinds : List (String × TypeKind) :=
  [("classType", .classType), ("delegate", .delegate), ("iface", .iface), ("value", .value)]
def receivers : List (String × Receiver) :=
  [ ("staticMethod", .staticMethod), ("included", .included), ("missing", .missing)
  , ("explicitVariable", .explicitVariable) ]
def variances : List (String × Variance) :=
  [("invariant", .invariant), ("covariant", .covariant), ("contravariant", .contravariant)]

def width := oneOf "a width of an integer type" widths
def typeKind := oneOf "a kind of named type" typeKinds
def receiver := oneOf "a way to carry this" receivers
def variance := oneOf "a variance" variances

def conventionKey (path : String) (j : Json) : Read ConventionKey := do
  let o ← object ["managed", "genericArity", "varargAfter"] path j
  return { managed := ← o.field "managed" bool, genericArity := ← o.field "genericArity" nat
           varargAfter := ← o.field "varargAfter" (option nat) }

def arrayShape (path : String) (j : Json) : Read ArrayShape := do
  match ← constructor "a shape of an array" [("vector", []), ("general", ["rankMinusOne"])] path j with
  | ("general", [(p, n)]) => return .general (← nat p n)
  | _ => return .vector

def tyConstructors : Constructors :=
  [ ("integer", ["width", "unsigned"]), ("enumeration", ["name", "width", "unsigned"])
  , ("boolEnum", ["name"]), ("charEnum", ["name"]), ("boolean", []), ("character", [])
  , ("f32", []), ("f64", []), ("floating", []), ("typedref", [])
  , ("named", ["kind", "name", "args"]), ("param", ["id"]), ("array", ["shape", "elem"])
  , ("unmanaged", ["elem"]), ("byref", ["elem"]), ("controlled", ["elem"]), ("boxed", ["elem"])
  , ("null", []), ("void", []), ("method", ["key", "receiver", "params", "result"]) ]

def argsOf : List Ty → Args := List.foldr .cons .nil

partial def ty (path : String) (j : Json) : Read Ty := do
  match ← constructor "a type" tyConstructors path j with
  | ("integer", [(p, w), (q, u)]) => return .integer (← width p w) (← bool q u)
  | ("enumeration", [(p, n), (q, w), (r, u)]) =>
    return .enumeration (← nat p n) (← width q w) (← bool r u)
  | ("boolEnum", [(p, n)]) => return .boolEnum (← nat p n)
  | ("charEnum", [(p, n)]) => return .charEnum (← nat p n)
  | ("boolean", _) => return .boolean
  | ("character", _) => return .character
  | ("f32", _) => return .f32
  | ("f64", _) => return .f64
  | ("floating", _) => return .floating
  | ("typedref", _) => return .typedref
  | ("named", [(p, k), (q, n), (r, a)]) =>
    return .named (← typeKind p k) (← nat q n) (argsOf (← list ty r a))
  | ("param", [(p, n)]) => return .param (← nat p n)
  | ("array", [(p, s), (q, t)]) => return .array (← arrayShape p s) (← ty q t)
  | ("unmanaged", [(p, t)]) => return .unmanaged (← ty p t)
  | ("byref", [(p, t)]) => return .byref (← ty p t)
  | ("controlled", [(p, t)]) => return .controlled (← ty p t)
  | ("boxed", [(p, t)]) => return .boxed (← ty p t)
  | ("null", _) => return .null
  | ("void", _) => return .void
  | ("method", [(p, k), (q, r), (a, ps), (b, t)]) =>
    return .method (← conventionKey p k) (← receiver q r) (argsOf (← list ty a ps)) (← ty b t)
  | (name, _) => bad path s!"\"{name}\" is not a type"

/-! ### Writing types, in the same form -/

def nameIn {α : Type} [BEq α] (values : List (String × α)) (x : α) : Json :=
  .str (((values.find? fun (_, y) => y == x).map (·.1)).getD "")

def make (name : String) (arguments : List Json) : Json :=
  if arguments.isEmpty then .str name else .arr (.str name :: arguments).toArray

def num (n : Nat) : Json := Lean.toJson n

def conventionKeyJson (k : ConventionKey) : Json := Json.mkObj
  [ ("managed", .bool k.managed), ("genericArity", num k.genericArity)
  , ("varargAfter", (k.varargAfter.map num).getD .null) ]

mutual
partial def tyJson : Ty → Json
  | .integer w u => make "integer" [nameIn widths w, .bool u]
  | .enumeration n w u => make "enumeration" [num n, nameIn widths w, .bool u]
  | .boolEnum n => make "boolEnum" [num n]
  | .charEnum n => make "charEnum" [num n]
  | .boolean => make "boolean" []
  | .character => make "character" []
  | .f32 => make "f32" []
  | .f64 => make "f64" []
  | .floating => make "floating" []
  | .typedref => make "typedref" []
  | .named k n a => make "named" [nameIn typeKinds k, num n, argsJson a]
  | .param n => make "param" [num n]
  | .array .vector t => make "array" [make "vector" [], tyJson t]
  | .array (.general r) t => make "array" [make "general" [num r], tyJson t]
  | .unmanaged t => make "unmanaged" [tyJson t]
  | .byref t => make "byref" [tyJson t]
  | .controlled t => make "controlled" [tyJson t]
  | .boxed t => make "boxed" [tyJson t]
  | .null => make "null" []
  | .void => make "void" []
  | .method k r ps t =>
    make "method" [conventionKeyJson k, nameIn receivers r, argsJson ps, tyJson t]
partial def argsJson (a : Args) : Json :=
  let rec items : Args → List Json
    | .nil => []
    | .cons t rest => tyJson t :: items rest
  .arr (items a).toArray
end

/-- A judgment of the relations on types, by its constructor. -/
def factJson : Fact → Json
  | .sig t u => make "sig" [tyJson t, tyJson u]
  | .args ds a b =>
    make "args" [.arr (ds.map (nameIn variances)).toArray, argsJson a, argsJson b]
  | .elem t u => make "elem" [tyJson t, tyJson u]
  | .method t u => make "method" [tyJson t, tyJson u]
  | .params a b => make "params" [argsJson a, argsJson b]
  | .loc t u => make "loc" [tyJson t, tyJson u]
  | .pointer t u => make "pointer" [tyJson t, tyJson u]
  | .assign t u => make "assign" [tyJson t, tyJson u]
  | .ver t u => make "ver" [tyJson t, tyJson u]

/-! ## Functions, as tables -/

/-- The rows of a table: each the arguments, together, and the value. An argument that has two
rows is a problem, whether or not the two values agree. -/
def table {κ ν : Type} [BEq κ] (columns : List String)
    (key : List (String × Json) → Read κ) (value : String → Json → Read ν)
    (path : String) (j : Json) : Read (List (κ × ν)) := do
  let mut rows : List (κ × ν) := []
  for (row, i) in (← array path j).zipIdx do
    let p := at' path i
    let items ← array p row
    if items.length ≠ columns.length then
      bad p s!"a row has {columns.length} items: {", ".intercalate columns}. \
        This one has {items.length}"
    let placed := items.zipIdx.map fun (x, k) => (at' p k, x)
    let k ← key placed.dropLast
    if rows.any fun (k', _) => k' == k then
      bad p "an earlier row of the table has the same argument"
    if let some (q, v) := placed.getLast? then
      rows := (k, ← value q v) :: rows
  return rows.reverse

/-- The one argument of a row. -/
def one {κ : Type} (read : String → Json → Read κ) : List (String × Json) → Read κ
  | (p, x) :: _ => read p x
  | [] => bad "" "a row without an argument"

/-- A table whose argument is a number: a token, a name, an address or a generic parameter. -/
def byNat {ν : Type} (argument what : String) (value : String → Json → Read ν) :
    String → Json → Read (List (Nat × ν)) :=
  table [argument, what] (one nat) value

/-- A table whose argument is a type. -/
def byTy {ν : Type} (what : String) (value : String → Json → Read ν) :
    String → Json → Read (List (Ty × ν)) :=
  table ["type", what] (one ty) value

/-- The program; the rows of its table of base classes, which `heightOf` needs; and what the rows of its
tables show of it (`rowsOf`). -/
structure ReadProgram where
  program : Program
  bases : List ((Nat × Args) × Ty)
  fromRows : ∀ n a, program.extendsAt n a = bases.lookup (n, a)
  known : Known program

def program (path : String) (j : Json) : Read ReadProgram := do
  let o ← object [ "objectName", "arrayName", "valueName", "enumName", "listName", "extendsAt"
                 , "implementsAt", "variance", "constraints" ] path j
  let bases ← o.fieldOr "extendsAt" [] <| table ["name", "args", "type"]
    (fun
      | (p, n) :: (q, a) :: _ => return (← nat p n, argsOf (← list ty q a))
      | _ => bad path "a row without its arguments") ty
  let interfaces ← o.fieldOr "implementsAt" [] (byTy "interfaces" (list ty))
  let declared ← o.fieldOr "variance" [] (byNat "name" "variances" (list variance))
  let bounds ← o.fieldOr "constraints" [] (byNat "parameter" "types" (list ty))
  let program : Program :=
    { objectName := ← o.field "objectName" nat, arrayName := ← o.field "arrayName" nat
      valueName := ← o.field "valueName" nat, enumName := ← o.field "enumName" nat
      listName := ← o.field "listName" nat
      extendsAt := fun n a => bases.lookup (n, a)
      implementsAt := fun t => (interfaces.lookup t).getD []
      variance := fun n => (declared.lookup n).getD []
      constraints := fun x => (bounds.lookup x).getD [] }
  return { program, bases
           fromRows := fun _ _ => rfl
           known := rowsOf program bases interfaces bounds (fun _ _ => rfl) (fun _ => rfl) fun _ => rfl }

/-! ## What a token names -/

def tokenKinds : List (String × Objects.TokenKind) :=
  [ ("typeDef", .typeDef), ("typeRef", .typeRef), ("typeSpec", .typeSpec), ("fieldDef", .fieldDef)
  , ("fieldRef", .fieldRef), ("methodDef", .methodDef), ("methodRef", .methodRef)
  , ("methodSpec", .methodSpec), ("other", .other) ]
def tokenKind := oneOf "a kind of token" tokenKinds

def field (path : String) (j : Json) : Read Objects.Field := do
  let o ← object [ "owner", "type", "isStatic", "literal", "initOnly", "overlappedObjectRef"
                 , "accessible", "overlapsAccessible" ] path j
  return { owner := ← o.field "owner" ty, type := ← o.field "type" ty
           isStatic := ← o.field "isStatic" bool, literal := ← o.field "literal" bool
           initOnly := ← o.field "initOnly" bool
           overlappedObjectRef := ← o.field "overlappedObjectRef" bool
           accessible := ← o.field "accessible" bool
           overlapsAccessible := ← o.field "overlapsAccessible" bool }

def ctor (path : String) (j : Json) : Read Objects.Ctor := do
  let o ← object ["owner", "params", "isCtor", "isAbstract", "accessible"] path j
  return { owner := ← o.field "owner" ty, params := ← o.field "params" (list ty)
           isCtor := ← o.field "isCtor" bool, isAbstract := ← o.field "isAbstract" bool
           accessible := ← o.field "accessible" bool }

/-- The fields that the library's structure gives a default may be left out, and then have
that default. -/
def callee (path : String) (j : Json) : Read Calls.Callee := do
  let o ← object [ "owner", "takesThis", "explicitThis", "params", "ret", "isVirtual", "isFinal"
                 , "isAbstract", "accessible", "returnsByrefLike", "takesByrefLike"
                 , "isArrayAddress", "isBeginInvoke", "isChainConstructor" ] path j
  let least : Calls.Callee :=
    { owner := ← o.field "owner" (option ty), takesThis := ← o.field "takesThis" bool
      params := ← o.field "params" (list ty), ret := ← o.field "ret" ty }
  return { least with
           explicitThis := ← o.fieldOr "explicitThis" least.explicitThis (option ty)
           isVirtual := ← o.fieldOr "isVirtual" least.isVirtual bool
           isFinal := ← o.fieldOr "isFinal" least.isFinal bool
           isAbstract := ← o.fieldOr "isAbstract" least.isAbstract bool
           accessible := ← o.fieldOr "accessible" least.accessible bool
           returnsByrefLike := ← o.fieldOr "returnsByrefLike" least.returnsByrefLike bool
           takesByrefLike := ← o.fieldOr "takesByrefLike" least.takesByrefLike bool
           isArrayAddress := ← o.fieldOr "isArrayAddress" least.isArrayAddress bool
           isBeginInvoke := ← o.fieldOr "isBeginInvoke" least.isBeginInvoke bool
           isChainConstructor := ← o.fieldOr "isChainConstructor" least.isChainConstructor bool }

def signature (path : String) (j : Json) : Read Newobj.Signature := do
  let o ← object ["convention", "params", "result"] path j
  return { convention := ← o.field "convention" conventionKey, params := ← o.field "params" (list ty)
           result := ← o.field "result" ty }

def handles (path : String) (j : Json) : Read Ldtoken.Handles := do
  let o ← object ["method", "type", "field"] path j
  return { method := ← o.field "method" ty, type := ← o.field "type" ty
           field := ← o.field "field" ty }

/-! ## The method -/

def handler (path : String) (j : Json) : Read (Exceptions.Handler Nat) := do
  match ← constructor "a handler"
      [("catch", ["classToken"]), ("filtered", ["filterStart"]), ("finally", []), ("fault", [])]
      path j with
  | ("catch", [(p, t)]) => return .catch (← nat p t)
  | ("filtered", [(p, a)]) => return .filtered (← nat p a)
  | ("finally", _) => return .finally
  | _ => return .fault

def entry (path : String) (j : Json) : Read (Exceptions.Entry Nat) := do
  let o ← object ["tryStart", "tryLength", "handlerStart", "handlerLength", "handler"] path j
  return { tryStart := ← o.field "tryStart" nat, tryLength := ← o.field "tryLength" nat
           handlerStart := ← o.field "handlerStart" nat
           handlerLength := ← o.field "handlerLength" nat, handler := ← o.field "handler" handler }

def code (path : String) (j : Json) : Read Exceptions.Code := do
  let o ← object ["starts", "size"] path j
  return { starts := ← o.field "starts" (list nat), size := ← o.field "size" nat }

/-- The method, the rows of the two tables that have no default where a rule reads them, those of the
table of base classes, and what the rows of the program show of it. -/
structure ReadMethod where
  method : Method
  bases : List ((Nat × Args) × Ty)
  fromRows : ∀ n a, method.program.extendsAt n a = bases.lookup (n, a)
  known : Known method.program
  nextRows : List (Nat × Nat)
  invokeRows : List (Nat × Newobj.Signature)

/-- The method, under the reading given. The reading is not part of the case. In a case that is a
whole method, the library reads neither `writesArgument0` nor `interior`
(`Codicil.Method.Joined.methodOf`), and what the case has there, if anything, is not looked at. -/
def method (reading : Types.Reading) (whole : Bool) (path : String) (j : Json) :
    Read ReadMethod := do
  let o ← object [ "program", "nullable", "byrefLike", "stringName", "handles", "args", "locals"
                 , "localsInit", "returns", "returnsByrefLike", "writesArgument0", "code", "table"
                 , "interior", "nextOf", "kindOf", "typeOf", "fieldOf", "ctorOf", "invokeOf"
                 , "calleeOf", "stringLiteral", "names" ] path j
  let nullable ← o.fieldOr "nullable" [] (byTy "argument" ty)
  let byrefLike ← o.fieldOr "byrefLike" [] (byTy "true or false" bool)
  let nextOf ← o.fieldOr "nextOf" [] (byNat "address" "next address" nat)
  let kindOf ← o.fieldOr "kindOf" [] (byNat "token" "kind" tokenKind)
  let typeOf ← o.fieldOr "typeOf" [] (byNat "token" "type" ty)
  let fieldOf ← o.fieldOr "fieldOf" [] (byNat "token" "field" field)
  let ctorOf ← o.fieldOr "ctorOf" [] (byNat "token" "constructor" ctor)
  let invokeOf ← o.fieldOr "invokeOf" [] (byNat "token" "signature" signature)
  let calleeOf ← o.fieldOr "calleeOf" [] (byNat "token" "method" callee)
  let stringLiteral ← o.fieldOr "stringLiteral" [] (byNat "token" "true or false" bool)
  let names ← o.fieldOr "names" [] (byNat "token" "true or false" bool)
  let P ← o.field "program" program
  let m : Method :=
    { program := P.program
      reading
      nullable := fun t => nullable.lookup t
      byrefLike := fun t => (byrefLike.lookup t).getD false
      stringName := ← o.field "stringName" nat
      handles := ← o.field "handles" handles
      args := ← o.field "args" (list ty)
      locals := ← o.field "locals" (list ty)
      localsInit := ← o.field "localsInit" bool
      returns := ← o.field "returns" ty
      returnsByrefLike := ← o.field "returnsByrefLike" bool
      writesArgument0 := ← if whole then pure false else o.field "writesArgument0" bool
      code := ← o.field "code" code
      table := ← o.field "table" (list entry)
      interior := ← if whole then pure [] else o.field "interior" (list nat)
      -- `instruction` and `wholeMethod` below ask for the rows that are read. The value here is not.
      nextOf := fun pc => (nextOf.lookup pc).getD 0
      kindOf := fun t => (kindOf.lookup t).getD .other
      typeOf := fun t => typeOf.lookup t
      fieldOf := fun t => fieldOf.lookup t
      ctorOf := fun t => ctorOf.lookup t
      -- The same: the value here is not read.
      invokeOf := fun t => (invokeOf.lookup t).getD ⟨⟨true, 0, none⟩, [], .void⟩
      calleeOf := fun t => calleeOf.lookup t
      stringLiteral := fun t => (stringLiteral.lookup t).getD false
      names := fun t => (names.lookup t).getD false }
  return ⟨m, P.bases, P.fromRows, P.known, nextOf, invokeOf⟩

/-! ## The facts -/

def function (path : String) (j : Json) : Read Newobj.Function := do
  let o ← object ["kind", "this", "isVirtual", "isFinal", "signature"] path j
  return { kind := ← o.field "kind" tokenKind, this := ← o.field "this" (option ty)
           isVirtual := ← o.field "isVirtual" bool, isFinal := ← o.field "isFinal" bool
           signature := ← o.field "signature" signature }

def sequence (path : String) (j : Json) : Read Newobj.Sequence := do
  match ← constructor "a sequence before newobj"
      [ ("other", []), ("dupLdvirtftn", ["function", "branchInside"])
      , ("ldftn", ["function", "branchInside", "targetIsArgument0"]) ] path j with
  | ("dupLdvirtftn", [(p, f), (q, b)]) => return .dupLdvirtftn (← function p f) (← bool q b)
  | ("ldftn", [(p, f), (q, b), (r, a)]) => return .ldftn (← function p f) (← bool q b) (← bool r a)
  | _ => return .other

def facts (path : String) (j : Json) : Read Facts := do
  let o ← object [ "argument0IsUninitThis", "topIsUninitThis", "belowIsUninitThis"
                 , "thirdIsUninitThis", "argumentIsUninitThis", "receiverIsUninitThis"
                 , "receiverIsArgument0", "implementsInterface", "nextIsRet", "constructorPending"
                 , "inTypeInitializer", "inInstanceConstructor", "sequence" ] path j
  return { argument0IsUninitThis := ← o.field "argument0IsUninitThis" bool
           topIsUninitThis := ← o.field "topIsUninitThis" bool
           belowIsUninitThis := ← o.field "belowIsUninitThis" bool
           thirdIsUninitThis := ← o.field "thirdIsUninitThis" bool
           argumentIsUninitThis := ← o.field "argumentIsUninitThis" bool
           receiverIsUninitThis := ← o.field "receiverIsUninitThis" bool
           receiverIsArgument0 := ← o.field "receiverIsArgument0" bool
           implementsInterface := ← o.field "implementsInterface" bool
           nextIsRet := ← o.field "nextIsRet" bool
           constructorPending := ← o.field "constructorPending" bool
           inTypeInitializer := ← o.field "inTypeInitializer" bool
           inInstanceConstructor := ← o.field "inInstanceConstructor" bool
           sequence := ← o.field "sequence" sequence }

/-! ## The instruction -/

def slicePrefix (path : String) (j : Json) : Read Slice.Prefix := do
  match ← constructor "a prefix"
      [ ("constrained", ["thisType"]), ("no", ["flags"]), ("readonly", []), ("tail", [])
      , ("unaligned", ["alignment"]), ("volatile", []) ] path j with
  | ("constrained", [(p, t)]) => return .constrained (← nat p t)
  | ("no", [(p, n)]) => return .no (← nat p n)
  | ("readonly", _) => return .readonly
  | ("tail", _) => return .tail
  | ("unaligned", [(p, n)]) => return .unaligned (← nat p n)
  | _ => return .volatile

def opConstructors : Constructors :=
  let branch := ["form", "offset"]
  [ ("ldarg", ["num"]), ("ldarga", ["argNum"]), ("starg", ["num"]), ("ldloc", ["indx"])
  , ("ldloca", ["indx"]), ("stloc", ["indx"]), ("ldcI4", ["num"]), ("ldcI8", ["num"])
  , ("ldnull", []), ("ldstr", ["string"]), ("dup", []), ("pop", []), ("nop", [])
  , ("add", []), ("sub", []), ("mul", []), ("bitAnd", []), ("bitOr", []), ("bitXor", [])
  , ("shl", []), ("ceq", []), ("conv", ["form"])
  , ("br", branch), ("brfalse", branch), ("brtrue", branch), ("beq", branch), ("bge", branch)
  , ("bgeUn", branch), ("bgt", branch), ("bgtUn", branch), ("ble", branch), ("bleUn", branch)
  , ("blt", branch), ("bltUn", branch), ("bneUn", branch), ("switch", ["offsets"]), ("ret", [])
  , ("leave", branch), ("throw", []), ("rethrow", []), ("endfilter", []), ("endfinally", [])
  , ("box", ["typeTok"]), ("initobj", ["typeTok"]), ("isinst", ["typeTok"]), ("ldflda", ["field"])
  , ("ldsfld", ["field"]), ("stfld", ["field"]), ("ldobj", ["typeTok"]), ("ldind", ["form"])
  , ("stind", ["form"]), ("newarr", ["etype"]), ("newobj", ["ctor"]), ("stelem", [])
  , ("ldtoken", ["token"]), ("call", ["method"]), ("callvirt", ["method"]) ]

/-- The operations with no operand. -/
def bareOps : List (String × Op) :=
  [ ("ldnull", .ldnull), ("dup", .dup), ("pop", .pop), ("nop", .nop), ("add", .add), ("sub", .sub)
  , ("mul", .mul), ("bitAnd", .bitAnd), ("bitOr", .bitOr), ("bitXor", .bitXor), ("shl", .shl)
  , ("ceq", .ceq), ("ret", .ret), ("throw", .throw), ("rethrow", .rethrow)
  , ("endfilter", .endfilter), ("endfinally", .endfinally), ("stelem", .stelem) ]

/-- The operations whose operand is an index, a number of an argument or a token. -/
def natOps : List (String × (Nat → Op)) :=
  [ ("ldarg", .ldarg), ("ldarga", .ldarga), ("starg", .starg), ("ldloc", .ldloc)
  , ("ldloca", .ldloca), ("stloc", .stloc), ("ldstr", .ldstr), ("box", .box), ("initobj", .initobj)
  , ("isinst", .isinst), ("ldflda", .ldflda), ("ldsfld", .ldsfld), ("stfld", .stfld)
  , ("ldobj", .ldobj), ("newarr", .newarr), ("newobj", .newobj), ("ldtoken", .ldtoken)
  , ("call", .call), ("callvirt", .callvirt) ]

/-- The operations whose operands are a form and an offset. -/
def branchOps : List (String × (Branches.OffsetForm → Int → Op)) :=
  [ ("br", .br), ("brfalse", .brfalse), ("brtrue", .brtrue), ("beq", .beq), ("bge", .bge)
  , ("bgeUn", .bgeUn), ("bgt", .bgt), ("bgtUn", .bgtUn), ("ble", .ble), ("bleUn", .bleUn)
  , ("blt", .blt), ("bltUn", .bltUn), ("bneUn", .bneUn), ("leave", .leave) ]

def convForms : List (String × Conv.Form) :=
  [("i", .i), ("i8", .i8), ("u", .u), ("u2", .u2), ("u8", .u8)]
def ldindForms : List (String × Ldind.Form) :=
  [ ("i1", .i1), ("i2", .i2), ("i4", .i4), ("i8", .i8), ("u1", .u1), ("u2", .u2), ("u4", .u4)
  , ("r4", .r4), ("u8", .u8), ("r8", .r8), ("i", .i), ("ref", .ref) ]
def stindForms : List (String × Stind.Form) := [("i4", .i4), ("i8", .i8)]
def offsetForms : List (String × Branches.OffsetForm) := [("long", .long), ("short", .short)]

/-- The mnemonic of an instruction written as assembly code writes it, without its operands:
`br.s` for `br.s target`. The library records one form with a prefix in front, `constrained.` with
its operand, which is passed over. -/
def mnemonic (form : String) : String :=
  match (form.splitOn " ").filter (· ≠ "") with
  | "constrained." :: _ :: name :: _ => name
  | name :: _ => name
  | [] => ""

/-- The constructor of the family that has the name as its own or as one of its forms, for a
name written as assembly code writes it. -/
def constructorOfForm (name : String) : Option String :=
  let sought := mnemonic name
  (families.find? fun f => f.name == sought || f.forms.any fun form => mnemonic form == sought).map
    fun f => (moduleOfFamily f.name).decapitalize

/-- An operation. A name that is no constructor of `Op` is outside the slice, unless it is the
assembly name of an instruction that the slice has: that is a mistake in the case. -/
def op (path : String) (j : Json) : Read Op := do
  let (name, arguments) ← constructorOf path j
  let some declared := opConstructors.lookup name
    | match constructorOfForm name with
      | some c => bad path s!"\"{name}\" is the assembly name of an instruction of the slice. \
          In a case it is written {written c ((opConstructors.lookup c).getD [])}"
      | none => throw (.outside name)
  checkArguments path j name arguments declared
  let p := at' path 1
  if let some o := bareOps.lookup name then return o
  match arguments with
  | [x] =>
    if let some o := natOps.lookup name then return o (← nat p x)
    match name with
    | "ldcI4" => return .ldcI4 (← int p x)
    | "ldcI8" => return .ldcI8 (← int p x)
    | "conv" => return .conv (← oneOf "a form of conv" convForms p x)
    | "ldind" => return .ldind (← oneOf "a form of ldind" ldindForms p x)
    | "stind" => return .stind (← oneOf "a form of stind" stindForms p x)
    | "switch" => return .switch (← list int p x)
    | _ => bad path s!"the driver does not read {name}"
  | [x, y] =>
    if let some o := branchOps.lookup name then
      return o (← oneOf "a form of a branch" offsetForms p x) (← int (at' path 2) y)
    bad path s!"the driver does not read {name}"
  | _ => bad path s!"the driver does not read {name}"

/-! ## A case -/

/-- The inputs of `stepWith`, but for the fuel. -/
structure Case where
  method : Method
  facts : Facts
  pc : Nat
  instr : Instr
  state : State Ty

def state (path : String) (j : Json) : Read (State Ty) := do
  let o ← object ["stack"] path j
  return { stack := ← o.field "stack" (list ty) }

/-- An instruction, with its prefixes read and its operation not yet. -/
def prefixed (path : String) (j : Json) : Read (Object × List Slice.Prefix) := do
  let i ← object ["prefixes", "op"] path j
  return (i, ← i.field "prefixes" (list slicePrefix))

/-- A case that is one instruction. The operation is read last, so that an instruction outside
the slice is reported as such only in a case that is otherwise well written. -/
def instruction (reading : Types.Reading) (j : Json) : Read Case := do
  let o ← object ["kind", "about", "method", "facts", "pc", "instr", "state"] "" j
  let _ ← o.fieldOr "about" "" string
  let ⟨M, _, _, _, nextRows, invokeRows⟩ ← o.field "method" (method reading false)
  let F ← o.field "facts" facts
  let pc ← o.field "pc" nat
  let s ← o.field "state" state
  let (i, prefixes) ← o.field "instr" prefixed
  -- Two functions have no default that would not be a guess. A row is asked for where a rule may
  -- read one.
  if (nextRows.lookup pc).isNone then
    bad "method.nextOf" s!"there is no row for {pc}, the address of the instruction (pc)"
  let op ← i.field "op" op
  if let (.newobj t, some _) := (op, F.sequence.function) then
    if (invokeRows.lookup t).isNone then
      bad "method.invokeOf" s!"there is no row for {t}, the token of newobj. One is needed \
        where facts.sequence is not \"other\""
  return ⟨M, F, pc, ⟨prefixes, op⟩, s⟩

def declared (path : String) (j : Json) : Read Method.Declared := do
  let o ← object ["hasThis", "instanceConstructor", "declaredByValueType"] path j
  return { hasThis := ← o.field "hasThis" bool
           instanceConstructor := ← o.field "instanceConstructor" bool
           declaredByValueType := ← o.field "declaredByValueType" bool }

def standing (path : String) (j : Json) : Read Method.Standing := do
  match ← constructor "a standing of a method"
      [("constructorOfBase", []), ("constructorOfOwn", ["itself"]), ("other", [])] path j with
  | ("constructorOfBase", _) => return .constructorOfBase
  | ("constructorOfOwn", [(p, b)]) => return .constructorOfOwn (← bool p b)
  | _ => return .other

/-- An instruction of a whole method, or the name of one outside the slice. -/
def instrOrName (path : String) (j : Json) : Read (Except String Instr) := do
  let (i, prefixes) ← prefixed path j
  match i.field "op" op with
  | .ok op => return .ok ⟨prefixes, op⟩
  | .error (.outside name) => return .error name
  | .error e => throw e

/-- A case that is a whole method, with the length of its list of instruction starts. -/
structure MethodCase where
  starts : Nat
  /-- The inputs of `Codicil.Method.Joined.solve`, but for the number of visits, with what is known of the
  program; or the address and the name of the first instruction that is outside the slice. -/
  input : Except (Nat × String) Run

/-- A case that is a whole method. The driver makes two fields of the input: the measure along the
base classes (`heightOf`), and the test for the merge (`workingTest`), which depends on what the rows of
the program show (`rowsOf`). Rows that show nothing are no error. An instruction outside the
slice is reported as such only in a case that is otherwise well written. -/
def wholeMethod (reading : Types.Reading) (fuel : Nat) (j : Json) : Read MethodCase := do
  let o ← object [ "kind", "about", "method", "instrs", "declared", "maxStack", "standing"
                 , "implementsInterface", "inTypeInitializer", "inInstanceConstructor" ] "" j
  let _ ← o.fieldOr "about" "" string
  let ⟨M, bases, fromRows, known, nextRows, _⟩ ← o.field "method" (method reading true)
  let D ← o.field "declared" declared
  let maxStack ← o.field "maxStack" nat
  let standings ← o.fieldOr "standing" [] (byNat "token" "standing" standing)
  let facts (name : String) := o.fieldOr name [] (byNat "address" "true or false" bool)
  let implementsInterface ← facts "implementsInterface"
  let inTypeInitializer ← facts "inTypeInitializer"
  let inInstanceConstructor ← facts "inInstanceConstructor"
  for pc in M.code.starts do
    if (nextRows.lookup pc).isNone then
      bad "method.nextOf" s!"there is no row for {pc}, the address of an instruction (code.starts)"
  let some height := heightOf (basesOf M.program bases fromRows)
    | bad "method.program.extendsAt" "the base classes of the program do not end: from some type, \
        the chain of direct base classes comes back to a type that it has passed"
  let rows ← o.field "instrs" (byNat "address" "instruction" instrOrName)
  let input : Method.Joined.Input :=
    { method := M
      instrs := fun pc => (rows.lookup pc).bind Except.toOption
      declared := D
      maxStack
      standing := fun t => (standings.lookup t).getD .other
      implementsInterface := fun pc => (implementsInterface.lookup pc).getD false
      inTypeInitializer := fun pc => (inTypeInitializer.lookup pc).getD false
      inInstanceConstructor := fun pc => (inInstanceConstructor.lookup pc).getD false
      fuel, height, test := workingTest known fuel }
  let outside := rows.findSome? fun
    | (pc, .error name) => some (pc, name)
    | _ => none
  return ⟨M.code.starts.length, match outside with | some i => .error i | none => .ok ⟨input, known, rfl⟩⟩

/-- A case of either kind. -/
inductive AnyCase where
  | instruction (c : Case)
  | method (c : MethodCase)

/-- Read the text of a case. `Json.parse` refuses an object that gives a field twice. -/
def readCase (reading : Types.Reading) (fuel : Nat) (text : String) : Read AnyCase := do
  match Json.parse text with
  | .error e => bad "" s!"the document is not JSON: {e}"
  | .ok j =>
    match ← (← anyObject "" j).field "kind" string with
    | "instruction" => return .instruction (← instruction reading j)
    | "method" => return .method (← wholeMethod reading fuel j)
    | kind => bad "kind" s!"\"{kind}\" is not a kind of case. The kinds are \"instruction\" and \
        \"method\""

/-! ## Checks on the tables above

These are evaluated when the file is compiled. -/

/-- Each value has the name of its constructor. -/
def namedAsWritten {α : Type} [Repr α] (values : List (String × α)) : Bool :=
  values.all fun (name, value) => words value == [name]

#guard namedAsWritten widths && namedAsWritten typeKinds && namedAsWritten receivers
#guard namedAsWritten variances && namedAsWritten tokenKinds && namedAsWritten offsetForms
#guard namedAsWritten convForms && namedAsWritten stindForms && namedAsWritten ldindForms
#guard ldindForms.map (·.2) == Ldind.Form.all

-- The names of the operations are those of the families of the slice, in the same order.
#guard opConstructors.map (·.1) == Slice.Follower.all.map fun f => ".".intercalate (words f)

-- Each name gives the operation of its own family.
#guard opConstructors.all fun (name, arguments) =>
  let sample : String → Json
    | "form" => if name == "conv" || name == "ldind" || name == "stind" then "i8" else "long"
    | "offsets" => .arr #[]
    | _ => 0
  match op "" (make name (arguments.map sample)) with
  | .ok o => words o.follower == [name]
  | .error _ => false

-- Two things that no rule for one instruction tells apart or reads, so that no case can test them:
-- a finally handler from a fault handler, and the length of the code.
#guard ["finally", "fault"].all fun name => match handler "" (.str name) with
  | .ok h => words h == [name]
  | .error _ => false
#guard match code "" (Json.mkObj [("starts", .arr #[0]), ("size", 7)]) with
  | .ok c => c == ⟨[0], 7⟩
  | .error _ => false

-- Each family's name, the mnemonic of each form recorded for it, and the form as recorded give the
-- constructor of that family, which is one of `Op`.
#guard families.all fun f => (opConstructors.lookup (moduleOfFamily f.name).decapitalize).isSome &&
  (f.name :: f.forms.map mnemonic ++ f.forms).all fun name =>
    constructorOfForm name == some (moduleOfFamily f.name).decapitalize

-- No mnemonic has an operand left in it.
#guard families.all fun f => f.forms.all fun form =>
  !(mnemonic form).contains ' ' && !(mnemonic form).isEmpty

-- A prefix in front, and its operand, are passed over.
#guard mnemonic "constrained. thisType callvirt method" == "callvirt"

end Codicil.Tools
