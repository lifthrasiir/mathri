/-
The words of an instance of the binary64 `erf` program (`Mathri.Erf.E64Words`), apart from the
program itself so that the generated data and certificates do not depend on it.
-/
module

@[expose] public section

namespace Mathri.Erf

/-- The words of an instance: the small path's `[c1h, c1l, S₁, …]` (`S` in `w = x²`), the centers
of the cells, and the coefficient tables, one per coefficient: `c0h, c0l, c1h, c1l, q₂, q₃, …`
(indexed by `i = ⌊16|x|⌋`). -/
structure E64Words where
  S : List Nat
  C : List (BitVec 64)
  T : List (List (BitVec 64))

end Mathri.Erf
