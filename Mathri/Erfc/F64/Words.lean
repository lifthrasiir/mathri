/-
The words of an instance of the binary64 `erfc` program (`Mathri.Erfc.C64Words`), apart from the
program itself so that the generated data and certificates do not depend on it.
-/
module

@[expose] public section

namespace Mathri.Erfc

/-- The words of an instance: the centers of the `erfcx` cells, their coefficient tables, one per
coefficient (`c0h, c0l, c1h, c1l, q₂, …`, indexed by the cell), and the table of `2^(-j/256)` as
`th + tl` (`th` of 26 bits). -/
structure C64Words where
  C : List (BitVec 64)
  T : List (List (BitVec 64))
  H : List (BitVec 64)
  L : List (BitVec 64)

end Mathri.Erfc
