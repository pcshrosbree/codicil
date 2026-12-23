import Codicil

/-!
# The identifiers that the tools print

The documentation generator (`Tools/GenDocs.lean`) and the command-line driver
(`Tools/Check.lean`) name a clause in the same way. The functions that give the names are
here, once, and both tools import them.

This file is part of the tools, not part of the specification. `scripts/tools.sh` compiles
it before a tool that imports it runs.
-/

open Codicil

namespace Codicil.Tools

/-- The words of a value as `Repr` prints it, each without its namespace. -/
def words {α : Type} [Repr α] (x : α) : List String :=
  let s := (reprStr x).map fun ch => if ch == '(' || ch == ')' || ch == '\n' then ' ' else ch
  ((s.splitOn " ").filter (· ≠ "")).map fun w => (w.splitOn ".").getLast!

/-- A clause's identifier, for example `callvirt.calls.method`. -/
def clauseId (c : Clause) : String := ".".intercalate (words c)

/-- The last part of the name of a family's module and namespace, from the family's name:
each part of the name between dots is capitalised, and the parts are joined. `ldloc` gives
`Ldloc`, and `ldc.i4` gives `LdcI4`. The modules of `and`, `or` and `xor` are `BitAnd`,
`BitOr` and `BitXor`. -/
def moduleOfFamily (family : String) : String :=
  match family with
  | "and" => "BitAnd"
  | "or" => "BitOr"
  | "xor" => "BitXor"
  | _ => String.join ((family.splitOn ".").map String.capitalize)

end Codicil.Tools
