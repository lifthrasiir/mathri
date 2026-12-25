/-
`tanh` of a complex number by its parts: with `D = sinh² x + cos² y`,

  `tanh (x + iy) = (sinh x · cosh x + i · sin y · cos y) / D`,

both quotients free of cancellation; and what is left of them for a large `|x|`.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

namespace Mathri.Complex.Tanh

/-- `sinh² x + cos² y`, the square of `|cosh (x + iy)|`. -/
noncomputable def den (x y : ℝ) : ℝ := Real.sinh x ^ 2 + Real.cos y ^ 2

/-- The real part of `tanh (x + iy)`. -/
noncomputable def reT (x y : ℝ) : ℝ := Real.sinh x * Real.cosh x / den x y

/-- The imaginary part of `tanh (x + iy)`. -/
noncomputable def imT (x y : ℝ) : ℝ := Real.sin y * Real.cos y / den x y

private theorem split (x y : ℝ) : (⟨x, y⟩ : ℂ) = (x : ℂ) + (y : ℂ) * Complex.I := by
  apply Complex.ext <;> simp

private theorem sinh_parts (x y : ℝ) :
    Complex.sinh ⟨x, y⟩ = ⟨Real.sinh x * Real.cos y, Real.cosh x * Real.sin y⟩ := by
  rw [split, Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I, split]
  push_cast; ring

private theorem cosh_parts (x y : ℝ) :
    Complex.cosh ⟨x, y⟩ = ⟨Real.cosh x * Real.cos y, Real.sinh x * Real.sin y⟩ := by
  rw [split, Complex.cosh_add, Complex.sinh_mul_I, Complex.cosh_mul_I, split]
  push_cast; ring

private theorem normSq_cosh (x y : ℝ) : Complex.normSq (Complex.cosh ⟨x, y⟩) = den x y := by
  rw [cosh_parts, Complex.normSq_mk, den]
  have h1 := Real.cosh_sq x
  have h2 := Real.sin_sq_add_cos_sq y
  linear_combination (Real.cos y ^ 2) * h1 + (Real.sinh x ^ 2) * h2

/-- `tanh (x + iy)` by its parts. -/
theorem tanh_parts (x y : ℝ) : Complex.tanh ⟨x, y⟩ = ⟨reT x y, imT x y⟩ := by
  have h1 := Real.cosh_sq x
  have h2 := Real.sin_sq_add_cos_sq y
  rw [Complex.tanh_eq_sinh_div_cosh]
  apply Complex.ext
  · rw [Complex.div_re, normSq_cosh, sinh_parts, cosh_parts, reT, ← add_div]
    congr 1
    linear_combination (Real.sinh x * Real.cosh x) * h2
  · rw [Complex.div_im, normSq_cosh, sinh_parts, cosh_parts, imT, ← sub_div]
    congr 1
    linear_combination (Real.sin y * Real.cos y) * h1

theorem den_neg (x y : ℝ) : den (-x) y = den x y := by simp [den]

theorem reT_neg (x y : ℝ) : reT (-x) y = -reT x y := by
  simp only [reT, den_neg, Real.sinh_neg, Real.cosh_neg]; ring

theorem imT_neg (x y : ℝ) : imT (-x) y = imT x y := by simp only [imT, den_neg]

/-- For `x > 0` the real part is `1` within `2 / sinh² x`. -/
private theorem reT_large_pos {x : ℝ} (y : ℝ) (hx : 0 < x) :
    |reT x y - 1| ≤ 2 / Real.sinh x ^ 2 := by
  have hs : 0 < Real.sinh x := Real.sinh_pos_iff.2 hx
  have hD : Real.sinh x ^ 2 ≤ den x y := by
    unfold den; linarith only [sq_nonneg (Real.cos y)]
  have hS : 0 < Real.sinh x ^ 2 := by positivity
  have hD0 := hS.trans_le hD
  have h1 : Real.cosh x - Real.sinh x = Real.exp (-x) := Real.cosh_sub_sinh x
  have h2 : Real.sinh x * Real.exp (-x) ≤ 1 := by
    have : Real.sinh x = (Real.exp x - Real.exp (-x)) / 2 := Real.sinh_eq x
    have e : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    have : Real.sinh x * Real.exp (-x) = (1 - Real.exp (-x) ^ 2) / 2 := by
      rw [this, ← e]; ring
    rw [this]; linarith only [sq_nonneg (Real.exp (-x))]
  have h3 : 0 ≤ Real.sinh x * Real.exp (-x) := mul_nonneg hs.le (Real.exp_pos _).le
  have h4 := Real.cos_sq_le_one y
  have e : reT x y - 1 = (Real.sinh x * Real.exp (-x) - Real.cos y ^ 2) / den x y := by
    unfold reT; rw [← h1]; field_simp; unfold den; ring
  rw [e, abs_div, abs_of_pos hD0]
  refine div_le_div₀ (by norm_num) ?_ hS hD
  rw [abs_le]; constructor <;> linarith only [h2, h3, h4, sq_nonneg (Real.cos y)]

/-- For a large `|x|` the real part is `±1` within `2 / sinh² x`. -/
theorem reT_large {x : ℝ} (y : ℝ) (hx : x ≠ 0) :
    |reT x y - (if x < 0 then -1 else 1)| ≤ 2 / Real.sinh |x| ^ 2 := by
  rcases lt_or_gt_of_ne hx with h | h
  · have := reT_large_pos (x := -x) y (by linarith only [h])
    rw [reT_neg] at this
    rw [ite_eq_left h, abs_of_neg h, ← abs_neg]
    convert this using 2; ring
  · have := reT_large_pos y h
    rwa [ite_eq_right (not_lt.2 h.le), abs_of_pos h]

/-- For a large `|x|` the imaginary part is at most `1 / sinh² x`. -/
theorem imT_large {x : ℝ} (y : ℝ) (hx : x ≠ 0) : |imT x y| ≤ 1 / Real.sinh |x| ^ 2 := by
  have hs : 0 < Real.sinh |x| := Real.sinh_pos_iff.2 (abs_pos.2 hx)
  have e : den x y = den |x| y := by
    rcases abs_choice x with h | h <;> rw [h]
    exact (den_neg x y).symm
  have hD : Real.sinh |x| ^ 2 ≤ den x y := by
    rw [e]; unfold den; linarith only [sq_nonneg (Real.cos y)]
  have hS : 0 < Real.sinh |x| ^ 2 := by positivity
  unfold imT
  rw [abs_div, abs_of_pos (hS.trans_le hD)]
  refine div_le_div₀ (by norm_num) ?_ hS hD
  rw [abs_mul]
  exact (mul_le_mul (Real.abs_sin_le_one y) (Real.abs_cos_le_one y) (abs_nonneg _) zero_le_one).trans (one_mul _).le

/-- `sinh x ≥ 2^89` from `64` up. -/
theorem sinh_ge_64 {x : ℝ} (hx : 64 ≤ x) : 2 ^ 89 ≤ Real.sinh x := by
  have h1 := Real.exp_one_gt_d9
  have h2 : (2.7 : ℝ) ^ 64 ≤ Real.exp 64 := by
    have : Real.exp 64 = Real.exp 1 ^ 64 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; exact pow_le_pow_left₀ (by norm_num) (by linarith only [h1]) 64
  have h3 := Real.exp_le_exp.2 hx
  have h4 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [hx])
  rw [Real.sinh_eq]
  have : (2 : ℝ) ^ 90 + 1 ≤ 2.7 ^ 64 := by norm_num
  linarith only [this, h2, h3, h4]

end Mathri.Complex.Tanh
