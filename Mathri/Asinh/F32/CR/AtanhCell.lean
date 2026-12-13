/-
The direct check of one input of the binary32 `atanh`, for the hard cases and the inputs near the
lanes that `Mathri.Asinh.F32.CR.AtanhCert` excepts: `artanh x` lies in one rounding cell of the
output, with room on both sides, by enclosures of `e^(2μ)` at the cell's two midpoints `μ`
(`Mathri.F32.expOK`), since `tanh μ = 1 - 2/(e^(2μ) + 1)` is increasing.

* `tcellOK`: `tanh(μ_lo + t) < x < tanh(μ_hi - t)`, `0 ≤ t ≤ bn/bd`, so `artanh x ± t` lie strictly
  between the midpoints around `Ng·2^(kk-47)`.
* `hardTCellOK`: a listed hard case, with no room.
* `goodTCellOK`: any other input, with room for `16·2^-53·artanh x`.
-/
module

public import Mathri.Log.F32.CR.Cell
public import Mathri.Asinh.F32.CR.TMD

@[expose] public section

namespace Mathri.Asinh.F32.CR

open Mathri.F32
open Mathri.Log.F32.CR (wordQ cellLo cellHi cellWord cellQ wordOK)

/-- An input word `w`, the cell of its result `Ng·2^(kk-47)`, and `2^96·e^(2μ)` enclosed at the
cell's midpoints: `(el, eh)` below, `(el', eh')` above. -/
structure TCell where
  w : ℕ
  Ng : ℕ
  kk : ℕ
  el : ℕ
  eh : ℕ
  el' : ℕ
  eh' : ℕ

/-- `tanh(μ_lo + t) < xn/xd < tanh(μ_hi - t)` for `0 ≤ t ≤ bn/bd`, from `e^(2t) ≤ 1 + 2t + 4t²` and
`1 - 2t ≤ e^(-2t)`: `(1 - x)·(e^(2μ) + 1)` against `2`. -/
def tcellOK (c : TCell) (xn xd bn bd : ℕ) : Bool :=
  let D := bd * bd
  let U := bd * bd + 2 * bn * bd + 4 * bn * bn
  let Dm := bd * bd - 2 * bn * bd
  Nat.ble (2 ^ 23) c.Ng && Nat.blt c.Ng (2 ^ 24) && Nat.ble 1 c.kk && Nat.ble c.kk 30 &&
    Nat.ble (4 * bn) bd && Nat.blt xn xd && Nat.blt 0 bd &&
    expOK 96 false (2 * cellLo c.Ng c.kk) 0 0 c.el c.eh &&
    expOK 96 false (2 * cellHi c.Ng c.kk) 0 0 c.el' c.eh' &&
    Nat.blt ((xd - xn) * (c.eh * U + 2 ^ 96 * D)) (2 * 2 ^ 96 * D * xd) &&
    Nat.blt (2 * 2 ^ 96 * D * xd) ((xd - xn) * (c.el' * Dm + 2 ^ 96 * D))

/-- A hard case of `atanhfHard`: `artanh x` lies in the cell of its listed result. -/
def hardTCellOK (c : TCell) : Bool :=
  wordOK c.w && tcellOK c (wordQ c.w).1 (wordQ c.w).2 0 1 &&
    Mathri.TMD.atanhfHard.lookup c.w == some (cellWord false c.Ng c.kk) &&
    Mathri.F32.decodes (cellWord false c.Ng c.kk) (cellQ false c.Ng c.kk)

/-- Any other input: `artanh x ± b` lie in one cell, `b ≤ 16·2^-53·artanh x` and
`artanh x < μ_hi`. -/
def goodTCellOK (c : TCell) : Bool :=
  wordOK c.w && tcellOK c (wordQ c.w).1 (wordQ c.w).2 (16 * cellHi c.Ng c.kk) (2 ^ 101)

end Mathri.Asinh.F32.CR
