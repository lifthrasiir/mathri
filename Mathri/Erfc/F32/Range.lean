/-
The range of the binary32 `erfc` beyond the kernel: from `10.0625` on, `erfc x < 2^-150`, inside the
first cell of the 25-bit grid (`erfc_tiny32`), from `erfc x ≤ e^(-x²)/(x√π)`
(`Mathri.Erf.one_sub_erf_le`).
-/
module

public import Mathri.F32.Cell
public import FloatLib.Numerics.SpecialFunctions.Erf
import Mathri.Erf.F32.Range
import FloatLib.Numerics.Enclosure.Elementary.LogAddExp
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Erfc

open FloatLib.Numerics

private theorem expNeg_tiny :
    (Enclosure.expNeg ((161 / 16) ^ 2) 200).hi * 2 ^ 150 < 161 / 16 * (177 / 100) := by
  decide +kernel

/-- **From `10.0625` on**, `0 < erfc x < 2^-150`. -/
theorem erfc_tiny32 {x : ℝ} (hx : 161 / 16 ≤ x) : 0 < erfc x ∧ erfc x < 1 / 2 ^ 150 := by
  refine ⟨by unfold erfc; linarith [erf_lt_one x], ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have ht := Erf.one_sub_erf_le hx0
  have hd : (0 : ℚ) ≤ (161 / 16) ^ 2 := by positivity
  have hc := ((Enclosure.converges_expNeg hd).contains 200).2
  have hb := (Rat.cast_lt (K := ℝ)).2 expNeg_tiny
  push_cast at hc hb
  have hpi : (177 / 100 : ℝ) < √Real.pi := by
    rw [Real.lt_sqrt (by norm_num)]; have := Real.pi_gt_d2; linarith
  have hex : Real.exp (-x ^ 2) ≤ Real.exp (-(161 / 16) ^ 2) := by
    apply Real.exp_le_exp.2
    have : (161 / 16 : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) hx 2
    linarith
  have hden : 161 / 16 * (177 / 100) ≤ x * √Real.pi :=
    mul_le_mul hx hpi.le (by norm_num) hx0.le
  have hpos : (0 : ℝ) < 161 / 16 * (177 / 100) := by norm_num
  have h1 : Real.exp (-x ^ 2) / (x * √Real.pi) ≤
      Real.exp (-(161 / 16) ^ 2) / (161 / 16 * (177 / 100)) :=
    div_le_div₀ (Real.exp_pos _).le hex hpos hden
  have h2 : Real.exp (-(161 / 16) ^ 2) / (161 / 16 * (177 / 100)) < 1 / 2 ^ 150 := by
    rw [div_lt_div_iff₀ hpos (by norm_num)]
    linarith
  unfold erfc; linarith

/-- `|erf x| < 2^-25` for `|x| < 2^-26`. -/
theorem abs_erf_near0 {x : ℝ} (hx : |x| < 1 / 2 ^ 26) : |erf x| < 1 / 2 ^ 25 := by
  have h := abs_erf_sub_erf_le x 0
  rw [erf_zero, sub_zero, sub_zero] at h
  have hpi : (177 / 100 : ℝ) < √Real.pi := by
    rw [Real.lt_sqrt (by norm_num)]; have := Real.pi_gt_d2; linarith
  have hk : 2 / √Real.pi < 2 / (177 / 100) := div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi
  have hk0 : 0 ≤ 2 / √Real.pi := by positivity
  have := mul_le_mul hk.le hx.le (abs_nonneg x) (by norm_num)
  linarith

/-- **Near `0`**: for `0 < |x| < 2^-26`, `erfc x` lies in `(1 - 2^-25, 1)` for `x > 0` and in
`(1, 1 + 2^-24)` for `x < 0`. -/
theorem erfc_near0 {x : ℝ} (hx : |x| < 1 / 2 ^ 26) :
    (0 < x → 1 - 1 / 2 ^ 25 < erfc x ∧ erfc x < 1) ∧
      (x < 0 → 1 < erfc x ∧ erfc x < 1 + 1 / 2 ^ 24) := by
  have h := abs_erf_near0 hx
  rw [abs_lt] at h
  unfold erfc
  refine ⟨fun hp => ?_, fun hn => ?_⟩
  · have := erf_pos hp; constructor <;> linarith
  · have := erf_pos (neg_pos.2 hn); rw [erf_neg] at this; constructor <;> linarith

end Mathri.Erfc
