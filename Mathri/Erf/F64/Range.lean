/-
The range of the binary64 `erf` beyond the kernel: from `95/16` on, `erf x` lies in
`(1 - 2^-54, 1)`, from `erfc x ≤ e^(-x²)/(x√π)` (`Mathri.Erf.one_sub_erf_le`).
-/
module

public import FloatLib.Numerics.SpecialFunctions.Erf
import Mathri.Erf.F32.Range
import FloatLib.Numerics.Enclosure.Elementary.LogAddExp
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Erf

open FloatLib.Numerics

private theorem expNeg_big64 :
    (Enclosure.expNeg ((95 / 16) ^ 2) 70).hi * 2 ^ 54 < 95 / 16 * (177 / 100) := by
  decide +kernel

/-- **From `95/16` on**, `1 - 2^-54 < erf x < 1`. -/
theorem erf_big64 {x : ℝ} (hx : 95 / 16 ≤ x) : 1 - 1 / 2 ^ 54 < erf x ∧ erf x < 1 := by
  refine ⟨?_, erf_lt_one x⟩
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have ht := one_sub_erf_le hx0
  have hd : (0 : ℚ) ≤ (95 / 16) ^ 2 := by positivity
  have hc := ((Enclosure.converges_expNeg hd).contains 70).2
  have hb := (Rat.cast_lt (K := ℝ)).2 expNeg_big64
  push_cast at hc hb
  have hpi : (177 / 100 : ℝ) < √Real.pi := by
    rw [Real.lt_sqrt (by norm_num)]; have := Real.pi_gt_d2; linarith
  have hex : Real.exp (-x ^ 2) ≤ Real.exp (-(95 / 16) ^ 2) := by
    apply Real.exp_le_exp.2
    have : (95 / 16 : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) hx 2
    linarith
  have hden : 95 / 16 * (177 / 100) ≤ x * √Real.pi :=
    mul_le_mul hx hpi.le (by norm_num) hx0.le
  have hpos : (0 : ℝ) < 95 / 16 * (177 / 100) := by norm_num
  have h1 : Real.exp (-x ^ 2) / (x * √Real.pi) ≤
      Real.exp (-(95 / 16) ^ 2) / (95 / 16 * (177 / 100)) :=
    div_le_div₀ (Real.exp_pos _).le hex hpos hden
  have h2 : Real.exp (-(95 / 16) ^ 2) / (95 / 16 * (177 / 100)) < 1 / 2 ^ 54 := by
    rw [div_lt_div_iff₀ hpos (by norm_num)]
    have : Real.exp (-(95 / 16) ^ 2) ≤ (Enclosure.expNeg ((95 / 16) ^ 2) 70).hi := by
      exact hc
    linarith
  linarith

end Mathri.Erf
