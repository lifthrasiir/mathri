/-
Real-number facts for `Mathri.Log2.ddLog2`'s error: `y` in terms of the reduction (`ddl_y`),
`log2` Lipschitz near `1` (`ddl_lip`), `log2(1 + δ)` for a tiny `δ` (`ddl_small`), and `log2 z`
away from `0` for `z` away from `1` (`ddl_away`).
-/
module

public import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Real

/-- **`y` after the reduction** `ah·C = z`, `C = 2^(1024 - (K + A))`. -/
theorem ddl_y {ah al z r C : ℝ} {K A : ℤ} (hah : 0 < ah) (hal : |al| ≤ ah / 2 ^ 53) (hz : 0 < z)
    (hr : 0 < r) (hsc : ah * C = z) (hC : (2 : ℝ) ^ ((1024 : ℤ) - (K + A)) = C) :
    Real.logb 2 (ah + al) + 1024 - A =
        Real.logb 2 (1 + (z * r - 1 + al * C * r)) - Real.log r / Real.log 2 + K ∧
      Real.logb 2 (ah + al) + 1024 - A = K + Real.logb 2 z + Real.logb 2 (1 + al / ah) := by
  have hC0 : 0 < C := by rw [← hC]; positivity
  have hal' := abs_le.1 hal
  have hs : 0 < ah + al := by linarith only [hal'.1, hah]
  have hd : 0 < 1 + al / ah := by
    rw [show 1 + al / ah = (ah + al) / ah by field_simp]; positivity
  have lC : Real.logb 2 C = 1024 - (K + A) := by
    have hL0 : Real.log 2 ≠ 0 := by
      have := Real.log_two_gt_d9; intro h; rw [h] at this; norm_num at this
    rw [← hC, Real.logb, Real.log_zpow, mul_div_assoc, div_self hL0, mul_one]; push_cast; ring
  have e1 : 1 + (z * r - 1 + al * C * r) = r * C * (ah + al) := by rw [← hsc]; ring
  have e2 : ah + al = z / C * (1 + al / ah) := by rw [← hsc]; field_simp
  constructor
  · rw [e1, Real.logb_mul (by positivity) hs.ne', Real.logb_mul hr.ne' hC0.ne', lC]
    simp only [Real.logb]
    ring
  · rw [e2, Real.logb_mul (by positivity) hd.ne', Real.logb_div hz.ne' hC0.ne', lC]
    ring

/-- `log2` is `3`-Lipschitz on `[1/2, ∞)`. -/
theorem ddl_lip {a b : ℝ} (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b) :
    |Real.logb 2 a - Real.logb 2 b| ≤ 3 * |a - b| := by
  have hL1 := Real.log_two_gt_d9
  have hL0 : (0 : ℝ) < Real.log 2 := by linarith only [hL1]
  have ha0 : 0 < a := by linarith only [ha]
  have hb0 : 0 < b := by linarith only [hb]
  have h1 : Real.log a - Real.log b ≤ 2 * |a - b| := by
    rw [← Real.log_div ha0.ne' hb0.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one hb0.ne', div_le_iff₀ hb0]
    have h := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 2 * |a - b|)
    linarith only [h, le_abs_self (a - b)]
  have h2 : Real.log b - Real.log a ≤ 2 * |a - b| := by
    rw [← Real.log_div hb0.ne' ha0.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one ha0.ne', div_le_iff₀ ha0]
    have h := mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ 2 * |a - b|)
    linarith only [h, neg_abs_le (a - b)]
  rw [Real.logb, Real.logb, ← sub_div, abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
  have m : 3 * |a - b| * 0.6931471803 ≤ 3 * |a - b| * Real.log 2 :=
    mul_le_mul_of_nonneg_left hL1.le (by positivity)
  rw [abs_le]; constructor <;> linarith only [h1, h2, m, abs_nonneg (a - b)]

/-- `log2(1 + δ)` for `|δ| ≤ 2^-53`. -/
theorem ddl_small {δ : ℝ} (h : |δ| ≤ 1 / 2 ^ 53) : |Real.logb 2 (1 + δ)| ≤ 1 / 2 ^ 51 := by
  have := ddl_lip (a := 1 + δ) (b := 1) (by linarith only [(abs_le.1 h).1]) (by norm_num)
  rw [Real.logb_one, sub_zero, add_sub_cancel_left] at this
  linarith only [this, h]

/-- `log2 z` for `z` at least `1/512` from `1`. -/
theorem ddl_away {z : ℝ} (hz : 0 < z) (h : 1 / 512 ≤ |z - 1|) : 1 / 370 ≤ |Real.logb 2 z| := by
  by_cases hf : 1 / 32 ≤ |z - 1|
  · have := Mathri.Real.logb2_far hz hf
    linarith only [this]
  · rw [not_le] at hf
    have h2 : z ≤ 33 / 32 := by linarith only [(abs_lt.1 hf).2]
    have := Mathri.Real.logb2_near hz h2
    linarith only [this, h]

end Mathri.Real
