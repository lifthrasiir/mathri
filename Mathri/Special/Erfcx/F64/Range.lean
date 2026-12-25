/-
Where the binary64 `erfcx` overflows, its values next to `0`, and a lower bound of `erfc` on
`x ≤ 26`.

`erfcx x ≈ 2·e^(x²)` below `-26`, so that the overflow comes down to `x²` against `1023·log 2` at the
two binary64 around `-√(1023·log 2)`.
-/
module

public import FloatLib.Numerics.SpecialFunctions.Erfcx
public import Mathri.F64.Ops
import Mathri.Real.Exp2
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.Erfcx

open FloatLib.Numerics Mathri.Real

private theorem lo_sq : ((7495322764862414 / 2 ^ 48) ^ 2 : ℚ) + 1 / 2 ^ 45 ≤ 1023 * ln2Lo := by
  unfold ln2Lo; norm_num
private theorem hi_sq : 1023 * ln2Hi + 1 / 2 ^ 44 ≤ ((7495322764862415 / 2 ^ 48) ^ 2 : ℚ) := by
  unfold ln2Hi; norm_num

private theorem exp_1023 : Real.exp (1023 * Real.log 2) = 2 ^ 1023 := by
  rw [show (1023 : ℝ) * Real.log 2 = Real.log 2 * (1023 : ℕ) by push_cast; ring, mul_comm,
    Real.exp_nat_mul, Real.exp_log (by norm_num)]

/-- `x²` of an input in range. -/
theorem sq_le64 {x : ℝ} (h1 : -(7495322764862414 / 2 ^ 48) ≤ x) (h2 : x ≤ 26) :
    x ^ 2 + 1 / 2 ^ 45 ≤ 1023 * Real.log 2 := by
  have h := (Rat.cast_le (K := ℝ)).2 lo_sq
  push_cast at h
  have h' : x ^ 2 ≤ (7495322764862414 / 2 ^ 48) ^ 2 :=
    sq_le_sq' h1 (h2.trans (by norm_num))
  linarith only [h, h', ln2_mem.1]

set_option exponentiation.threshold 2000 in
/-- **Overflow.** -/
theorem erfcx_over64 {x : ℝ} (hx : x ≤ -(7495322764862415 / 2 ^ 48)) : 2 ^ 1024 ≤ erfcx x := by
  have h := (Rat.cast_le (K := ℝ)).2 hi_sq
  push_cast at h
  have hc : (0 : ℝ) < 7495322764862415 / 2 ^ 48 := by norm_num
  have h' : (7495322764862415 / 2 ^ 48) ^ 2 ≤ x ^ 2 := by
    rw [← neg_sq x]; exact pow_le_pow_left₀ hc.le (by linarith only [hx]) 2
  have h1 : 1023 * Real.log 2 + 1 / 2 ^ 44 ≤ x ^ 2 := by linarith only [h, h', ln2_mem.2]
  have h2 := Real.exp_le_exp.2 h1
  rw [Real.exp_add, exp_1023] at h2
  have h3 := Real.add_one_le_exp (1 / 2 ^ 44 : ℝ)
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 ^ 1023)
  have e : erfcx x = 2 * Real.exp (x ^ 2) - erfcx (-x) := by
    have := erfcx_neg (-x); rw [neg_neg, neg_sq] at this; exact this
  have h5 := erfcx_le_one (x := -x) (by linarith only [hx, hc])
  have h6 : (2 : ℝ) ^ 1024 + 1 ≤ 2 * (2 ^ 1023 * (1 / 2 ^ 44 + 1)) := by norm_num
  rw [e]; linarith only [h2, h4, h5, h6]

set_option exponentiation.threshold 2000 in
/-- **The last results in range**, with room for the relative error of the program. -/
theorem erfcx_under64 {x : ℝ} (h1 : -(7495322764862414 / 2 ^ 48) ≤ x) (h2 : x ≤ 26) :
    erfcx x + 1 / 2 ^ 47 * erfcx x ≤
      (FloatLib.Floats.Formats.BinaryInterchange.Model.posMaxFinite F64.fmt).toReal := by
  rw [F64.posMax_eq, show (2 : ℝ) ^ (971 : ℤ) = 2 ^ 971 by norm_cast]
  have hs := sq_le64 h1 h2
  have h3 : x ^ 2 ≤ 1023 * Real.log 2 + -(1 / 2 ^ 45) := by linarith only [hs]
  have h4 := Real.exp_le_exp.2 h3
  rw [Real.exp_add, exp_1023, Real.exp_neg] at h4
  have h5 : (Real.exp (1 / 2 ^ 45))⁻¹ ≤ (1 / 2 ^ 45 + 1)⁻¹ :=
    inv_anti₀ (by positivity) (Real.add_one_le_exp _)
  have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 2 ^ 1023)
  have h7 := (erfcx_lt_two_mul_exp x).le
  have h8 : erfcx x ≤ 2 * (2 ^ 1023 * (1 / 2 ^ 45 + 1)⁻¹) := by linarith only [h4, h6, h7]
  have h9 := mul_le_mul_of_nonneg_left h8 (by positivity : (0 : ℝ) ≤ 1 + 1 / 2 ^ 47)
  have h10 : (1 + 1 / 2 ^ 47) * (2 * (2 ^ 1023 * (1 / 2 ^ 45 + 1)⁻¹)) ≤
      (9007199254740991 * 2 ^ 971 : ℝ) := by norm_num
  linarith only [h9, h10]

/-- **Next to `0`.** -/
theorem erfcx_near0_64 {x : ℝ} (hx : |x| ≤ 1 / 2 ^ 54) : |1 - erfcx x| ≤ 1 / 2 ^ 53 := by
  have h := abs_erfcx_sub_erfcx_le 0 x
  have hm0 : 0 ≤ max 0 (-min 0 x) := le_max_left _ _
  have hm : max 0 (-min 0 x) ≤ 1 / 2 ^ 54 := by
    refine max_le (by positivity) ?_
    have : -(1 / 2 ^ 54) ≤ min 0 x := le_min (by norm_num) (abs_le.1 hx).1
    linarith only [this]
  set M := max 0 (-min 0 x)
  have hpi0 : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hpi : 17 / 10 ≤ √Real.pi := by
    apply Real.le_sqrt_of_sq_le
    have := Real.pi_gt_d2; norm_num at this ⊢; linarith only [this]
  have h2 : 2 / √Real.pi ≤ 6 / 5 := by
    rw [div_le_iff₀ hpi0]; linarith only [hpi]
  have hM2 : M ^ 2 ≤ Real.log 2 := by
    have h1 : M ^ 2 ≤ 1 / 2 := by nlinarith only [hm0, hm]
    have := (Rat.cast_le (K := ℝ)).2 (show (1 / 2 : ℚ) ≤ ln2Lo by unfold ln2Lo; norm_num)
    push_cast at this
    linarith only [h1, this, ln2_mem.1]
  have he : Real.exp (M ^ 2) ≤ 2 := by
    have := Real.exp_le_exp.2 hM2
    rwa [Real.exp_log (by norm_num)] at this
  have hS : erfcxSlope M ≤ 2 := by
    unfold erfcxSlope
    have : 4 * M * Real.exp (M ^ 2) ≤ 4 * (1 / 2 ^ 54) * 2 :=
      mul_le_mul (by linarith only [hm]) he (Real.exp_pos _).le (by positivity)
    linarith only [this, h2, show (4 : ℝ) * (1 / 2 ^ 54) * 2 ≤ 1 / 2 by norm_num]
  have e0 : erfcx 0 = 1 := erfcx_zero
  rw [e0, zero_sub, abs_neg] at h
  refine h.trans ((mul_le_mul hS hx (abs_nonneg _) (by norm_num)).trans (by norm_num))

set_option exponentiation.threshold 2000 in
/-- `erfc` is far above the smallest normal number on `x ≤ 26`. -/
theorem erfc_lb {x : ℝ} (hx : x ≤ 26) : 1 / 2 ^ 985 ≤ erfc x := by
  have h0 : erfc 26 ≤ erfc x := by
    unfold erfc; linarith only [strictMono_erf.monotone hx]
  refine le_trans ?_ h0
  have hs := sum_erfcxTerm_le (x := 26) (by norm_num) 1
  have e : ∑ k ∈ Finset.range (2 * 1), erfcxTerm 26 k = 1351 / 1352 := by
    simp [Finset.sum_range_succ, erfcxTerm]; norm_num
  rw [e] at hs
  have hpi : √Real.pi ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith only [Real.pi_le_four]
  have hp := erfcx_pos 26
  have h1 : 1 / 2 ^ 6 ≤ erfcx 26 := by
    have := mul_le_mul_of_nonneg_right hpi (by positivity : (0 : ℝ) ≤ 26 * erfcx 26)
    by_contra hc
    have hc := not_le.1 hc
    nlinarith only [hs, this, hc]
  have h2 : Real.exp (26 ^ 2) ≤ 2 ^ 979 := by
    have h3 : (26 : ℝ) ^ 2 ≤ Real.log 2 * (979 : ℕ) := by
      have := (Rat.cast_le (K := ℝ)).2 (show (26 ^ 2 : ℚ) ≤ ln2Lo * 979 by
        unfold ln2Lo; norm_num)
      push_cast at this ⊢
      linarith only [this, ln2_mem.1]
    refine (Real.exp_le_exp.2 h3).trans (le_of_eq ?_)
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  unfold erfcx at h1
  have hc0 := erfc_pos 26
  have h4 := h1.trans (mul_le_mul_of_nonneg_right h2 hc0.le)
  rw [div_le_iff₀ (by positivity)] at h4 ⊢
  have e2 : (2 : ℝ) ^ 985 = 2 ^ 979 * 2 ^ 6 := by rw [← pow_add]
  rw [e2]; linarith only [h4]

end Mathri.Special.Erfcx
