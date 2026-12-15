/-
**The accurate path of `powf_in` encloses `x^y`** (`pfAccIn_spec`): as for `powf_cr`
(`Mathri.Pow.pfAcc_spec`), `N` is within `2^23` units of `x^y·2^(128-ie)`, and the truncating
output gives the ends of `x^y` (`pfOutIn_spec`) where `PowNear` holds.
-/
module

public import Mathri.Pow.F32.CR.Acc
public import Mathri.Pow.F32.IN.LinAcc
import Mathri.Pow.F32.Kernel

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 Mathri.Log2 Mathri.Exp2 FloatLib.Floats

set_option exponentiation.threshold 400
set_option maxRecDepth 10000

/-- **The accurate path of `powf_in`**, on binary64 `x > 0` and `y` with `|y| ≥ 2^-149` and
`-256 ≤ t ≤ 128.9`, `t = log2 x·y`, for `x^y < 2^128 - 2^102` with `PowNear` from `2^-151` up. -/
theorem pfAccIn_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hD : L64AccOK W DL = true) {DE : A64Data} (hE : A64DataOK DE = true) {xd yd : Binary64}
    (hx : Fin64 xd) (hx0 : 0 < val xd) (hy : Fin64 yd) (hy149 : (2 : ℝ) ^ (-149 : ℤ) ≤ |val yd|)
    (ht1 : -256 ≤ Real.logb 2 (val xd) * val yd) (ht2 : Real.logb 2 (val xd) * val yd ≤ 1289 / 10)
    (hM : powR (val xd) (val yd) < 2 ^ 128 - 2 ^ 102)
    (hnear : 1 / 2 ^ 151 ≤ powR (val xd) (val yd) → PowNear (powR (val xd) (val yd))) :
    InN (pfAccIn DL DE (l64AccW xd) (ExecFloat.Binary.toNatBits yd)) (powR (val xd) (val yd)) := by
  set t := Real.logb 2 (val xd) * val yd with htd
  have hY := pfY_spec hI hD hx hx0 hy hy149 (abs_le.2 ⟨ht1, by linarith only [ht2]⟩)
  rw [← htd] at hY
  obtain ⟨hN1, hN2, hN⟩ := pf_expY hE hY
  have hv : powR (val xd) (val yd) = (2 : ℝ) ^ t := by
    rw [powR, rpow_eq_two_rpow hx0, htd, mul_comm]
  rw [hv] at hnear hM ⊢
  exact pfOutIn_spec hN1 hN2 hN (by positivity) hM hnear

end Mathri.Pow
