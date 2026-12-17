/-
The accurate paths of the correctly rounded binary64 `log10p1` for `0 < |x| < 2^-53`, on the word
`w` of `x` (`a = |x|`, `σ` its sign, `c = 1/ln 10`; `log10p1 x = c·(x - x²/2 + x³/3 - …)`):

* `lgpTSub`, for `|x| < 3·2^-1022` (results below `2^-1020`, on the grid of `2^-1074`):
  `a = n·2^-1074` with `n < 2^54`, and `n·Cs/2^128` (`Cs = iC128s`, from below) rounded half up;
* `lgpTNorm`, for `3·2^-1022 ≤ |x| < 2^-53` (`E ∈ [3, 969]`): with `M` the significand,
  `P = M·⌊2^130/ln 10⌉`, `u = a·2^176` (`0` when `E < 899`, where it no longer matters),
  `D1 = ⌊P·u/2^177⌋ ≈ P·a/2` and `D2 = ⌊P·u²·⌊2^128/3⌋/2^480⌋ ≈ P·a²/3`, the value
  `N = P + D2 ∓ D1 ≈ |log10p1 x|·2^(1205-E)`, rounded by `c64Bits` and moved to its binade.
-/
module

public import Mathri.Atan.F64.CR.Acc
public import Mathri.Log10p1.F64.CR.Consts
public import Mathri.F64.FixOut

@[expose] public section

namespace Mathri.Log10p1

open Mathri.Atan

/-- `⌊2^128/3⌋`. -/
def iK3 : ℕ := 2 ^ 128 / 3

/-- `a·2^1074` for `a = |x| < 3·2^-1022`. -/
def lgpTn (w : ℕ) : ℕ := if w % 2 ^ 63 < 2 ^ 53 then w % 2 ^ 63 else 2 * (w % 2 ^ 63) - 2 ^ 53

/-- **The word of `RN(log10p1 x)` for `|x| < 3·2^-1022`.** -/
def lgpTSub (w : ℕ) : ℕ := (lgpTn w * iC128s + 2 ^ 127) / 2 ^ 128 + w / 2 ^ 63 * 2 ^ 63

/-- `u = a·2^176`, or `0` for `E < 899`. -/
def lgpTu (w : ℕ) : ℕ := if arcE w < 899 then 0 else arcM w * 2 ^ (arcE w - 899)

/-- `P = M·⌊2^130/ln 10⌉`. -/
def lgpTP (w : ℕ) : ℕ := arcM w * iC130

/-- `D1 = ⌊P·u/2^177⌋`. -/
def lgpTD1 (w : ℕ) : ℕ := lgpTP w * lgpTu w / 2 ^ 177

/-- `D2 = ⌊P·u²·⌊2^128/3⌋/2^480⌋`. -/
def lgpTD2 (w : ℕ) : ℕ := lgpTP w * (lgpTu w * lgpTu w) * iK3 / 2 ^ 480

/-- `N = P + D2 ∓ D1 ≈ |log10p1 x|·2^(1205-E)`. -/
def lgpTN (w : ℕ) : ℕ :=
  lgpTP w + lgpTD2 w + (if arcS w then lgpTD1 w else 0) - (if arcS w then 0 else lgpTD1 w)

/-- **The word of `RN(log10p1 x)` for `3·2^-1022 ≤ |x| < 2^-53`.** -/
def lgpTNorm (w : ℕ) : ℕ := Mathri.F64.c64Bits (lgpTN w) (arcS w) + arcE w * 2 ^ 52 - 981 * 2 ^ 52

end Mathri.Log10p1
