/-
The direct check of one input of the binary32 `log2`, for the inputs that the lane checks of
`Mathri.Log2.F32.CR.Cert` leave out: `log2 x` lies in one rounding cell of the output, with room on
both sides, by enclosures of `2^μ` at the cell's two midpoints (`Mathri.Log.F32.CR.cellOK` with
`two`).

* `hardCellOK`: a hard case of `Mathri.TMD.log2fHard`, with no room (the list is empty).
* `goodCellOK`: any other input, with room for `b(x)` (`Mathri.TMD.log2fB`).
-/
module

public import Mathri.Log.F32.CR.Cell
public import Mathri.Log2.F32.CR.TMD

@[expose] public section

namespace Mathri.Log2.F32.CR

open Mathri.F32 Mathri.Log.F32.CR

/-- A hard case `(w, neg, Ng, kk)`: `log2 x` lies in the cell of its listed result. -/
def hardCellOK (c : ℕ × Bool × ℕ × ℕ) : Bool :=
  wordOK c.1 && cellOK true c.2.1 c.2.2.1 c.2.2.2 (wordQ c.1).1 (wordQ c.1).2 0 1 &&
    Mathri.TMD.log2fHard.lookup c.1 == some (cellWord c.2.1 c.2.2.1 c.2.2.2) &&
    Mathri.F32.decodes (cellWord c.2.1 c.2.2.1 c.2.2.2) (cellQ c.2.1 c.2.2.1 c.2.2.2) &&
    Nat.ble c.2.2.2 31

/-- Any other input `(w, neg, Ng, kk, c)`: `log2 x ± b(x)` lie in one cell,
`b(x) ≤ c·2^-53·|log2 x|` and `|log2 x| < (Ng + 1)·2^(kk-47)`. -/
def goodCellOK (c : ℕ × Bool × ℕ × ℕ × ℕ) : Bool :=
  wordOK c.1 && Nat.ble c.2.2.2.1 31 && (c.2.2.2.2 == 8 || c.2.2.2.2 == 2 && Nat.ble 20 c.2.2.2.1) &&
    cellOK true c.2.1 c.2.2.1 c.2.2.2.1 (wordQ c.1).1 (wordQ c.1).2 (c.2.2.2.2 * (c.2.2.1 + 1))
      (2 ^ (100 - c.2.2.2.1))

end Mathri.Log2.F32.CR
