/-
The direct check of one input of the binary32 `log` and `log2` against a cell of the 25-bit grid
(`Mathri.F32.g25`), for the CellPoly axioms `Mathri.TMD.logf_cell` and `Mathri.TMD.log2f_cell`, and
the margin of their lane checks (`Mathri.Log.F32.CR.CellPoly.Cert`,
`Mathri.Log2.F32.CR.CellPoly.Cert`).

* `gcellOK`: `|log x| ± t` (or `|log2 x| ± t`), `lam·t ≤ bn/bd`, lie strictly between `N·2^(kk-48)`
  and `(N+1)·2^(kk-48)`, by enclosures of `e^μ` (or `2^μ`) at both ends.
* `cellN`: the index of that cell, `g25 (cellN N kk) = N·2^(kk-48)`.
* `farOne`: `|x - 1| ≥ 1/32`, where the margin of the axioms is `2^-50·|f(x)|`.
* `nearCellOK`, `goodCellOK`: an input of `Mathri.TMD.logfCellNear`, in its listed cell; any other
  input near an excepted lane, with room `b(x)`.
* `logKC`: the margin of the lane checks of the binade `2^(k-24)`, `K/2^M` with `M = 82 - k`.
-/
module

public import Mathri.Log.F32.CR.Cell
public import Mathri.Log.F32.CR.CellPoly.TMD

@[expose] public section

namespace Mathri.Log.F32.CR.CellPoly

open Mathri.F32 Mathri.Log.F32.CR

/-- `log(xn/xd) ± t` (or `log2`, when `two`), with `lam·t ≤ bn/bd`, lie strictly between
`N·2^(kk-48)` and `(N+1)·2^(kk-48)`, or between their negatives when `neg`. -/
def gcellOK (two neg : Bool) (N kk xn xd bn bd : ℕ) : Bool :=
  Nat.ble (2 ^ 24) N && Nat.blt N (2 ^ 25) && Nat.ble (2 * bn) bd && Nat.blt 0 xd &&
    (if two then exp2Lt else expLt) neg (if neg then (N + 1) * 2 ^ kk else N * 2 ^ kk)
      (xn * (bd * bd)) (xd * (bd * bd + bn * bd + bn * bn)) &&
    (if two then exp2Gt else expGt) neg (if neg then N * 2 ^ kk else (N + 1) * 2 ^ kk) (xn * bd)
      (xd * (bd - bn))

/-- The index of the cell `(N·2^(kk-48), (N+1)·2^(kk-48))` of the 25-bit grid, `2^24 ≤ N < 2^25`. -/
def cellN (N kk : ℕ) : ℕ := (kk + 102) * 2 ^ 24 + N

/-- `xn/xd` lies at least `1/32` away from `1`. -/
def farOne (xn xd : ℕ) : Bool := Nat.ble (33 * xd) (32 * xn) || Nat.ble (32 * xn) (31 * xd)

/-- The margin `K` of the lane checks of the binade `2^(k-24)`, against `M = 82 - k`:
`(64c + 1)·2^(k-82)`, `c = 32` (the margin `2^-48`) up to `k = 20`, and `8` (`2^-50`) above. -/
def logKC (k : ℕ) : ℕ := if k ≤ 20 then 2049 else 513

/-- A listed input `(w, neg, N, kk)`: `log x` lies in its listed cell `cellN N kk`. -/
def nearCellOK (c : ℕ × Bool × ℕ × ℕ) : Bool :=
  wordOK c.1 && gcellOK false c.2.1 c.2.2.1 c.2.2.2 (wordQ c.1).1 (wordQ c.1).2 0 1 &&
    Mathri.TMD.logfCellNear.lookup c.1 == some (cellN c.2.2.1 c.2.2.2)

/-- Any other input `(w, neg, N, kk, c)`: `|log x| ± b(x)` lie in the cell `cellN N kk`, with
`b(x) ≤ c·(N + 1)·2^(kk-98)`: `c = 4` (`b(x) ≤ 2^-48·|log x|`), or `c = 1` away from `1`. -/
def goodCellOK (c : ℕ × Bool × ℕ × ℕ × ℕ) : Bool :=
  wordOK c.1 && Nat.ble c.2.2.2.1 98 &&
    (c.2.2.2.2 == 4 || c.2.2.2.2 == 1 && farOne (wordQ c.1).1 (wordQ c.1).2) &&
    gcellOK false c.2.1 c.2.2.1 c.2.2.2.1 (wordQ c.1).1 (wordQ c.1).2 (c.2.2.2.2 * (c.2.2.1 + 1))
      (2 ^ (98 - c.2.2.2.1))

end Mathri.Log.F32.CR.CellPoly
