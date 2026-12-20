/-
The range of the binary32 `erf` beyond the kernel: from `0x1.f64p1 = 2009/512` on, `erf x` lies in
`(1 - 2^-25, 1)`, the cell of the 25-bit grid below `1`, from `erfc x ≤ e^(-x²)/(x√π)`
(`FloatLib.Numerics.mul_erfcx_le`).
-/
module

public import Mathri.F32.Cell
public import FloatLib.Numerics.SpecialFunctions.Erf
import FloatLib.Numerics.SpecialFunctions.Erfcx
import FloatLib.Numerics.Enclosure.Elementary.LogAddExp
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Erf

open FloatLib.Numerics

/-- **The tail**: `1 - erf x ≤ e^(-x²)/(x√π)` for `x > 0`. -/
theorem one_sub_erf_le {x : ℝ} (hx : 0 < x) :
    1 - erf x ≤ Real.exp (-x ^ 2) / (x * √Real.pi) := by
  have h := mul_erfcx_le hx.le
  unfold erfcx erfc at h
  have hpi : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have he : 0 < Real.exp (x ^ 2) := Real.exp_pos _
  rw [le_div_iff₀ (by positivity)]
  have e : Real.exp (-x ^ 2) = 1 / Real.exp (x ^ 2) := by rw [Real.exp_neg]; ring
  rw [e]
  rw [le_div_iff₀ hpi] at h
  field_simp
  nlinarith [h]

private theorem expNeg_big :
    (Enclosure.expNeg ((2009 / 512) ^ 2) 40).hi * 2 ^ 25 < 2009 / 512 * (177 / 100) := by
  decide +kernel

/-- **From `2009/512` on**, `1 - 2^-25 < erf x < 1`. -/
theorem erf_big32 {x : ℝ} (hx : 2009 / 512 ≤ x) : 1 - 1 / 2 ^ 25 < erf x ∧ erf x < 1 := by
  refine ⟨?_, erf_lt_one x⟩
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have ht := one_sub_erf_le hx0
  have hd : (0 : ℚ) ≤ (2009 / 512) ^ 2 := by positivity
  have hc := ((Enclosure.converges_expNeg hd).contains 40).2
  have hb := (Rat.cast_lt (K := ℝ)).2 expNeg_big
  push_cast at hc hb
  have hpi : (177 / 100 : ℝ) < √Real.pi := by
    rw [Real.lt_sqrt (by norm_num)]; have := Real.pi_gt_d2; linarith
  have hex : Real.exp (-x ^ 2) ≤ Real.exp (-(2009 / 512) ^ 2) := by
    apply Real.exp_le_exp.2
    have : (2009 / 512 : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) hx 2
    linarith
  have hden : 2009 / 512 * (177 / 100) ≤ x * √Real.pi :=
    mul_le_mul hx hpi.le (by norm_num) hx0.le
  have hpos : (0 : ℝ) < 2009 / 512 * (177 / 100) := by norm_num
  have h1 : Real.exp (-x ^ 2) / (x * √Real.pi) ≤
      Real.exp (-(2009 / 512) ^ 2) / (2009 / 512 * (177 / 100)) :=
    div_le_div₀ (Real.exp_pos _).le hex hpos hden
  have h2 : Real.exp (-(2009 / 512) ^ 2) / (2009 / 512 * (177 / 100)) < 1 / 2 ^ 25 := by
    rw [div_lt_div_iff₀ hpos (by norm_num)]
    have : Real.exp (-(2009 / 512) ^ 2) ≤ (Enclosure.expNeg ((2009 / 512) ^ 2) 40).hi := by
      exact hc
    linarith
  linarith
end Mathri.Erf
