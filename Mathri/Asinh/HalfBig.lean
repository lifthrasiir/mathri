/-
`arsinh a` and `arcosh a` against `log 2a` for a large `a`: the arguments that the half-angle kernel takes
without a root.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh

@[expose] public section

namespace Mathri.Asinh

/-- `arsinh a` is near `log 2a` for a large `a`. -/
theorem arsinh_two {a : ℝ} (h : 2 ^ 12 ≤ a) : |Real.log (2 * a) - Real.arsinh a| ≤ 1 / 2 ^ 24 := by
  have a0 : 0 < a := lt_of_lt_of_le (by norm_num) h
  have q0 : a ≤ √(1 + a ^ 2) := Real.le_sqrt_of_sq_le (by linarith only [])
  have q1 : √(1 + a ^ 2) ≤ a + 1 / (2 * a) := by
    rw [Real.sqrt_le_left (by positivity)]
    have e : (a + 1 / (2 * a)) ^ 2 = a ^ 2 + 1 + (1 / (2 * a)) ^ 2 := by field_simp; ring
    rw [e]; linarith only [sq_nonneg (1 / (2 * a))]
  have hs : 0 < a + √(1 + a ^ 2) := by linarith only [a0, q0]
  have hr : (a + √(1 + a ^ 2)) / (2 * a) ≤ 1 + 1 / 2 ^ 24 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 1 / (2 * a) ≤ 1 / 2 ^ 13 := one_div_le_one_div_of_le (by norm_num) (by linarith only [h])
    linarith only [q1, h1, h]
  have l1 := Real.log_le_sub_one_of_pos (div_pos hs (by positivity : 0 < 2 * a))
  rw [Real.log_div hs.ne' (by positivity)] at l1
  have l0 := Real.log_le_log (by positivity : 0 < 2 * a) (show 2 * a ≤ a + √(1 + a ^ 2) by linarith only [q0])
  rw [Real.arsinh, abs_le]
  constructor <;> linarith only [l0, l1, hr]

/-- `arcosh a` is near `log 2a` for a large `a`. -/
theorem arcosh_two {a : ℝ} (h : 2 ^ 12 ≤ a) : |Real.log (2 * a) - Real.arcosh a| ≤ 1 / 2 ^ 24 := by
  have a0 : 0 < a := lt_of_lt_of_le (by norm_num) h
  have q0 : √(a ^ 2 - 1) ≤ a := by rw [Real.sqrt_le_left a0.le]; linarith only []
  have h1 : 1 / a ≤ 1 / 2 ^ 12 := one_div_le_one_div_of_le (by norm_num) h
  have q1 : a - 1 / a ≤ √(a ^ 2 - 1) := by
    refine Real.le_sqrt_of_sq_le ?_
    have e : (a - 1 / a) ^ 2 = a ^ 2 - 2 + (1 / a) ^ 2 := by field_simp; ring
    have h2 : (1 / a) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (by linarith only [h1])
    rw [e]; linarith only [h2]
  have hs : 0 < a + √(a ^ 2 - 1) := by linarith only [a0, Real.sqrt_nonneg (a ^ 2 - 1)]
  have hr : 2 * a / (a + √(a ^ 2 - 1)) ≤ 1 + 1 / 2 ^ 24 := by
    rw [div_le_iff₀ hs]
    linarith only [q1, h1, h]
  have l1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < 2 * a) hs)
  rw [Real.log_div (by positivity) hs.ne'] at l1
  have l0 := Real.log_le_log hs (show a + √(a ^ 2 - 1) ≤ 2 * a by linarith only [q0])
  rw [Real.arcosh, abs_le]
  constructor <;> linarith only [l0, l1, hr]

end Mathri.Asinh
