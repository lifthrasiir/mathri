/-
The direct check of one input of the binary32 `asinh` and `acosh`, for the inputs near the lanes that
`Mathri.Asinh.F32.CR.Cert` excepts: `F(x)` lies in one rounding cell of the output, with room on
both sides, by enclosures of `e^(±μ)` at the cell's two midpoints `μ` (`Mathri.F32.expOK`), since
`G = sinh` (`cosh`) is increasing.

* `cellOK`: `G(μ_lo + t) < x < G(μ_hi - t)`, `0 ≤ t ≤ bn/bd`, so `F(x) ± t` lie strictly between
  the midpoints around `Ng·2^(kk-47)`.
* `hardCellOK`: a listed hard case, with no room.
* `goodCellOK`: any other input, with room for `16·2^-53·F(x)`.
-/
module

public import Mathri.Log.F32.CR.Cell
public import Mathri.Asinh.F32.CR.TMD

@[expose] public section

namespace Mathri.Asinh.F32.CR

open Mathri.F32
open Mathri.Log.F32.CR (wordQ cellLo cellHi cellWord cellQ wordOK)

/-- An input word `w`, the cell of its result `Ng·2^(kk-47)`, and `2^96·e^(±μ)` enclosed at the
cell's midpoints: `(pl, ph)` of `e^μ` and `(ql, qh)` of `e^-μ` below, primed above. -/
structure HCell where
  w : ℕ
  Ng : ℕ
  kk : ℕ
  pl : ℕ
  ph : ℕ
  ql : ℕ
  qh : ℕ
  pl' : ℕ
  ph' : ℕ
  ql' : ℕ
  qh' : ℕ

/-- `G(μ_lo + t) < xn/xd < G(μ_hi - t)` for `0 ≤ t ≤ bn/bd`, `G = cosh` when `sg`, else `sinh`, from
`e^t ≤ 1 + t + t²` and `1 - t ≤ e^-t ≤ 1`. -/
def cellOK (sg : Bool) (c : HCell) (xn xd bn bd : ℕ) : Bool :=
  let D := bd * bd
  let U := bd * bd + bn * bd + bn * bn
  let Dm := bd * bd - bn * bd
  Nat.ble (2 ^ 23) c.Ng && Nat.blt c.Ng (2 ^ 24) && Nat.ble 1 c.kk && Nat.ble c.kk 30 &&
    Nat.ble (2 * bn) bd && Nat.blt 0 xd && Nat.blt 0 bd &&
    expOK 96 false (cellLo c.Ng c.kk) 0 0 c.pl c.ph && expOK 96 true (cellLo c.Ng c.kk) 0 0 c.ql c.qh &&
    expOK 96 false (cellHi c.Ng c.kk) 0 0 c.pl' c.ph' &&
    expOK 96 true (cellHi c.Ng c.kk) 0 0 c.ql' c.qh' &&
    if sg then
      Nat.blt ((c.ph * U + c.qh * D) * xd) (2 ^ 97 * xn * D) &&
        Nat.blt (2 ^ 97 * xn * D) ((c.pl' * Dm + c.ql' * D) * xd)
    else
      Nat.blt (c.ph * U * xd) (2 ^ 97 * xn * D + c.ql * Dm * xd) &&
        Nat.blt (2 ^ 97 * xn * D + c.qh' * U * xd) (c.pl' * Dm * xd)

/-- A hard case of `hard`: `F(x)` lies in the cell of its listed result. -/
def hardCellOK (sg : Bool) (hard : List (ℕ × ℕ)) (c : HCell) : Bool :=
  wordOK c.w && cellOK sg c (wordQ c.w).1 (wordQ c.w).2 0 1 &&
    hard.lookup c.w == some (cellWord false c.Ng c.kk) &&
    Mathri.F32.decodes (cellWord false c.Ng c.kk) (cellQ false c.Ng c.kk)

/-- Any other input: `F(x) ± b` lie in one cell, `b ≤ 16·2^-53·F(x)` and `F(x) < μ_hi`. -/
def goodCellOK (sg : Bool) (c : HCell) : Bool :=
  wordOK c.w && cellOK sg c (wordQ c.w).1 (wordQ c.w).2 (16 * cellHi c.Ng c.kk) (2 ^ 101)

end Mathri.Asinh.F32.CR
