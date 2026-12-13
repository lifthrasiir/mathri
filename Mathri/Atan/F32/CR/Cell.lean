/-
The direct check of one input of the binary32 `asin`, for its hard cases: `arcsin x` lies in one
rounding cell of the output, by enclosures of `sin` at the cell's two midpoints
(`Mathri.F32.trigOK`), since `sin` is increasing on `[0, π/2]`.

* `cellOK`: `sin μ_lo < x < sin μ_hi`, `μ_hi ≤ 3/2`, so `arcsin x` lies strictly between the
  midpoints around `Ng·2^(kk-47)`.
* `hardCellOK`: a listed hard case.
-/
module

public import Mathri.Log.F32.CR.Cell
public import Mathri.Atan.F32.CR.TMD
public import Mathri.F32.TrigEnc

@[expose] public section

namespace Mathri.Atan.F32.CR

open Mathri.F32 Mathri.LaneGeo
open Mathri.Log.F32.CR (wordQ cellLo cellHi cellWord cellQ wordOK)

/-- An input word `w`, the cell of its result `Ng·2^(kk-47)`, and `2^96·cos`, `2^96·sin` enclosed at
the cell's midpoints: `lo` below, `hi` above. -/
structure TCell where
  w : ℕ
  Ng : ℕ
  kk : ℕ
  lo : RQ
  hi : RQ

/-- `sin μ_lo < xn/xd < sin μ_hi`, with `μ_hi ≤ 3/2`. -/
def cellOK (c : TCell) (xn xd : ℕ) : Bool :=
  Nat.ble (2 ^ 23) c.Ng && Nat.blt c.Ng (2 ^ 24) && Nat.ble 1 c.kk && Nat.ble c.kk 30 &&
    Nat.blt 0 xd && Nat.ble (cellHi c.Ng c.kk) (3 * 2 ^ 47) &&
    trigQ 96 (cellLo c.Ng c.kk) 0 0 c.lo && trigQ 96 (cellHi c.Ng c.kk) 0 0 c.hi &&
    Nat.blt (c.lo.sHi * xd) (2 ^ 96 * xn) && Nat.blt (2 ^ 96 * xn) (c.hi.sLo * xd)

/-- A hard case of `hard`: `arcsin x` lies in the cell of its listed result. -/
def hardCellOK (hard : List (ℕ × ℕ)) (c : TCell) : Bool :=
  wordOK c.w && cellOK c (wordQ c.w).1 (wordQ c.w).2 &&
    hard.lookup c.w == some (cellWord false c.Ng c.kk) &&
    Mathri.F32.decodes (cellWord false c.Ng c.kk) (cellQ false c.Ng c.kk)

end Mathri.Atan.F32.CR
