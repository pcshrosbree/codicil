import Codicil.Instr.Examples.Method
import Codicil.Instr.Examples.LoadsStores
import Codicil.Instr.Examples.Numeric
import Codicil.Instr.Examples.Branches
import Codicil.Instr.Examples.Objects
import Codicil.Instr.Examples.Calls
import Codicil.Instr.Examples.Prefixes
import Codicil.Instr.Examples.Found

/-!
# Examples of the rule for an instruction with its prefixes

The examples are in the modules of `Codicil/Instr/Examples/`:

* `Method.lean`: the made-up method that they run in, and what its tokens name;
* `LoadsStores.lean`, `Numeric.lean`, `Branches.lean`, `Objects.lean` and `Calls.lean`: the 57 families, by
  group. They show that the rule for an instruction gives each family's rule its own arguments;
* `Prefixes.lean`: the lines on the prefixes, in front of the rules of several families;
* `Found.lean`: the checker with the decisions found by the procedure.

Lean's kernel checks each by evaluation. A passing example shows only that the checker agrees with what its
author expected.
-/
