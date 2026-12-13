/-
**The accurate path of `powf` rounds right** (`pfAcc_spec`): `Y` is within `2^17` of
`(t + 2048)·2^128`, `t = y·log2 x` (`pfY_spec`), so `N` is within `2^23` units of `x^y·2^(128-ie)`
(`pf_expY`), and the output word is `RN(x^y)` (`pfOut_spec`) where `PowFar` holds.
-/
module

public import Mathri.Pow.F32.CR.Acc
import Mathri.Pow.F32.Kernel

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 Mathri.Log2 Mathri.Exp2 FloatLib.Floats

set_option exponentiation.threshold 400
set_option maxRecDepth 10000

/-- **The accurate path**, on binary64 `x > 0` and `y` with `|y| ≥ 2^-149` and
`-256 ≤ t ≤ 128.9`, `t = log2 x·y`, given `PowFar` for `x^y` in `[2^-151, 2^128]`. -/
theorem pfAcc_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hD : L64AccOK W DL = true) {DE : A64Data} (hE : A64DataOK DE = true) {xd yd : Binary64}
    (hx : Fin64 xd) (hx0 : 0 < val xd) (hy : Fin64 yd) (hy149 : (2 : ℝ) ^ (-149 : ℤ) ≤ |val yd|)
    (ht1 : -256 ≤ Real.logb 2 (val xd) * val yd) (ht2 : Real.logb 2 (val xd) * val yd ≤ 1289 / 10)
    (hfar : 1 / 2 ^ 151 ≤ powR (val xd) (val yd) → powR (val xd) (val yd) ≤ 2 ^ 128 →
      PowFar (powR (val xd) (val yd))) :
    pfAcc DL DE (l64AccW xd) (ExecFloat.Binary.toNatBits yd) < 2 ^ 31 ∧
      RN32 (ExecFloat.Binary.ofNatBits (pfAcc DL DE (l64AccW xd) (ExecFloat.Binary.toNatBits yd)))
        (powR (val xd) (val yd)) := by
  set t := Real.logb 2 (val xd) * val yd with htd
  have hY := pfY_spec hI hD hx hx0 hy hy149 (abs_le.2 ⟨ht1, by linarith only [ht2]⟩)
  rw [← htd] at hY
  set Y := pfY DL (l64AccW xd) (ExecFloat.Binary.toNatBits yd)
  obtain ⟨hN1, hN2, hN⟩ := pf_expY hE hY
  have hv : powR (val xd) (val yd) = (2 : ℝ) ^ t := by
    rw [powR, rpow_eq_two_rpow hx0, htd, mul_comm]
  have hie : Y / 2 ^ 128 ≤ 2176 := by
    have h1 : (Y : ℝ) < 2177 * 2 ^ 128 := by
      have := (abs_le.1 hY).2
      nlinarith only [this, ht2]
    have h2 : Y < 2177 * 2 ^ 128 := by exact_mod_cast h1
    omega
  rw [hv] at hfar ⊢
  exact pfOut_spec hN1 hN2 hie hN (by positivity) hfar

end Mathri.Pow
