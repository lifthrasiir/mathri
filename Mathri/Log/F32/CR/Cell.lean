/-
The direct check of one input of the binary32 `log` against one rounding cell of the output, for the
inputs that lane checks leave out (`Mathri.Log.F32.IN.Cert` and the other families' certificates):
`log x` lies in one rounding cell of the output, with room on both sides, by enclosures of `e^μ` at
the cell's two midpoints (`Mathri.F32.expLt`, `expGt`).

* `cellOK`: `log x ± t`, `0 ≤ t ≤ bn/bd`, lie strictly between the midpoints around `±Ng·2^(kk-47)`.
* `logK`: the margin of the lane checks, `K/2^M`, `M = 82 - k`.
-/
module

public import Mathri.F32.ExpEnc
public import Mathri.Sin.F32.CWFn

@[expose] public section

namespace Mathri.Log.F32.CR

open Mathri.F32

/-- The value `xn / xd` of a positive normal binary32 word. -/
def wordQ (w : ℕ) : ℕ × ℕ :=
  if w / 2 ^ 23 % 256 = 0 then (w % 2 ^ 23, 2 ^ 149)
  else if 150 ≤ w / 2 ^ 23 % 256 then ((2 ^ 23 + w % 2 ^ 23) * 2 ^ (w / 2 ^ 23 % 256 - 150), 1)
  else (2 ^ 23 + w % 2 ^ 23, 2 ^ (150 - w / 2 ^ 23 % 256))

/-- The midpoint below `Ng·2^(kk-47)`, `2^23 ≤ Ng < 2^24`, in units of `2^-48`: half an ulp below,
or a quarter of one at a power of two. -/
def cellLo (Ng kk : ℕ) : ℕ :=
  if Ng = 2 ^ 23 then (2 ^ 25 - 1) * 2 ^ (kk - 1) else (2 * Ng - 1) * 2 ^ kk

/-- The midpoint above `Ng·2^(kk-47)`, in units of `2^-48`. -/
def cellHi (Ng kk : ℕ) : ℕ := (2 * Ng + 1) * 2 ^ kk

/-- `log(xn/xd) ± t`, `0 ≤ t ≤ bn/bd`, lie strictly between the midpoints around `Ng·2^(kk-47)`,
or around `-Ng·2^(kk-47)` when `neg`; `log2` in place of `log` when `two` (used by
`Mathri.Log2.F32.CR`). -/
def cellOK (two neg : Bool) (Ng kk xn xd bn bd : ℕ) : Bool :=
  Nat.ble (2 ^ 23) Ng && Nat.blt Ng (2 ^ 24) && Nat.ble 1 kk && Nat.ble (2 * bn) bd &&
    Nat.blt 0 xd &&
    (if two then exp2Lt else expLt) neg (if neg then cellHi Ng kk else cellLo Ng kk) (xn * (bd * bd))
      (xd * (bd * bd + bn * bd + bn * bn)) &&
    (if two then exp2Gt else expGt) neg (if neg then cellLo Ng kk else cellHi Ng kk) (xn * bd)
      (xd * (bd - bn))

/-- The word of `±Ng·2^(kk-47)`. -/
def cellWord (neg : Bool) (Ng kk : ℕ) : ℕ :=
  (if neg then 2 ^ 31 else 0) + (kk + 103) * 2 ^ 23 + (Ng - 2 ^ 23)

/-- The value `±Ng·2^(kk-47)`. -/
def cellQ (neg : Bool) (Ng kk : ℕ) : ℚ := (if neg then -1 else 1) * Ng * 2 ^ kk / 2 ^ 47

/-- The word `w` is finite with the value `wordQ w`. -/
def wordOK (w : ℕ) : Bool :=
  Mathri.F32.decodes w ((wordQ w).1 / (wordQ w).2 : ℚ) && Nat.blt 0 (wordQ w).1

/-- The margin `K` of the lane checks of the output binade `2^(k-24)`, against `M = 82 - k`:
`(64c + 1)·2^(k-82)`, `c = 9` near 1 and 4 elsewhere. -/
def logK (k : ℕ) : ℕ := if k ≤ 19 then 577 else 257

end Mathri.Log.F32.CR
