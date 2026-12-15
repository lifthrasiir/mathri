/-
The direct checks of the inputs of the binary32 `log2` for the CellPoly axiom
`Mathri.TMD.log2f_cell` (`Mathri.Log.F32.CR.CellPoly.gcellOK` with `two`), and what the lane checks
of `Mathri.Log2.F32.CR.CellPoly.Cert` need besides.

* `nearCellOK`, `goodCellOK`: an input of `Mathri.TMD.log2fCellNear`, in its listed cell; any other
  input near an excepted lane, with room `b(x)`.
* `intLaneC`: lane `J` of a region is an integer `μ`, where the only binary32 within its margin is
  `2^μ`.
* `pw`: the word of the power of two `2^(i-149)`.
-/
module

public import Mathri.Log.F32.CR.CellPoly.Cell
public import Mathri.Log2.F32.CR.CellPoly.TMD

@[expose] public section

namespace Mathri.Log2.F32.CR.CellPoly

open Mathri.F32 Mathri.Log.F32.CR Mathri.Log.F32.CR.CellPoly

/-- A listed input `(w, neg, N, kk)`: `log2 x` lies in its listed cell `cellN N kk`. -/
def nearCellOK (c : ℕ × Bool × ℕ × ℕ) : Bool :=
  wordOK c.1 && gcellOK true c.2.1 c.2.2.1 c.2.2.2 (wordQ c.1).1 (wordQ c.1).2 0 1 &&
    Mathri.TMD.log2fCellNear.lookup c.1 == some (cellN c.2.2.1 c.2.2.2)

/-- Any other input `(w, neg, N, kk, c)`: `|log2 x| ± b(x)` lie in the cell `cellN N kk`, with
`log 2·b(x) ≤ 0.6931471808·c·(N + 1)·2^(kk-98)`: `c = 4` (`b(x) ≤ 2^-48·|log2 x|`), or `c = 1` away
from `1`. -/
def goodCellOK (c : ℕ × Bool × ℕ × ℕ × ℕ) : Bool :=
  wordOK c.1 && Nat.ble c.2.2.2.1 98 &&
    (c.2.2.2.2 == 4 || c.2.2.2.2 == 1 && farOne (wordQ c.1).1 (wordQ c.1).2) &&
    gcellOK true c.2.1 c.2.2.1 c.2.2.2.1 (wordQ c.1).1 (wordQ c.1).2
      (c.2.2.2.2 * (c.2.2.1 + 1) * 6931471808) (10 ^ 10 * 2 ^ (98 - c.2.2.2.1))

/-- Lane `J` of a region of `±q0` in the binade `2^(k-24)` is an integer `μ = (±q0 + J)·2^(k-48)`,
at least `-149`. -/
def intLaneC (neg : Bool) (k q0 J : ℕ) : Bool :=
  (((if neg then -(q0 : ℤ) else q0) + J) * 2 ^ k) % 2 ^ 48 == 0 &&
    decide (-149 * 2 ^ 48 ≤ ((if neg then -(q0 : ℤ) else q0) + J) * 2 ^ k)

/-- The word of `2^(i-149)`, `i < 277`. -/
def pw (i : ℕ) : ℕ := if i < 23 then 2 ^ i else (i - 22) * 2 ^ 23

end Mathri.Log2.F32.CR.CellPoly
