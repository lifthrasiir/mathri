/-
The root of a rounded sum of two rounded squares, on reals: with relative errors `u` of the squares and
`u/(1 + u)` of the sum, `√r` is within `u·h` of `h = √(A + B)` (`sqrt_sum_real`).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace Mathri.Hypot

/-- **`√r` near `h`**, on reals. -/
theorem sqrt_sum_real {A B p q r u e : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hu0 : 0 < u) (hu1 : u ≤ 1 / 8)
    (he0 : 0 ≤ e) (hp : |p - A| ≤ u * A + e) (hq : |q - B| ≤ u * B + e)
    (hr : |r - (p + q)| ≤ u / (1 + u) * |p + q|) (he : 8 * e ≤ u * u * (A + B)) :
    |Real.sqrt r - Real.sqrt (A + B)| ≤ u * Real.sqrt (A + B) := by
  have hS : 0 ≤ A + B := add_nonneg hA hB
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  have hu2 : 0 < 1 + u := by linarith only [hu0]
  have huS := mul_nonneg hu0.le hS
  have huu : u * u * (A + B) ≤ 1 / 8 * (u * (A + B)) := by
    have := mul_le_mul_of_nonneg_right hu1 huS; linarith only [this]
  have h0 : 0 ≤ p + q := by
    have := mul_le_mul_of_nonneg_right hu1 hS
    linarith only [p1, q1, he, this, huu, hS, he0]
  rw [abs_of_nonneg h0] at hr
  -- `(1 + u)·|r - (p + q)| ≤ u·(p + q)`
  have hr' : (1 + u) * |r - (p + q)| ≤ u * (p + q) := by
    have := mul_le_mul_of_nonneg_left hr hu2.le
    have e1 : (1 + u) * (u / (1 + u) * (p + q)) = u * (p + q) := by field_simp
    linarith only [this, e1]
  have r1 := mul_le_mul_of_nonneg_left (neg_abs_le (r - (p + q))) hu2.le
  have r2 := mul_le_mul_of_nonneg_left (le_abs_self (r - (p + q))) hu2.le
  have hup : (A + B) * (1 + u) * (1 + u) - r ≥ 0 := by
    refine le_of_mul_le_mul_left ?_ hu2
    have k1 := mul_le_mul_of_nonneg_left (add_le_add p2 q2) (by linarith only [hu0] : 0 ≤ 1 + 2 * u)
    have k2 := mul_le_mul_of_nonneg_left hu1 (mul_nonneg hu0.le he0)
    have k3 := mul_le_mul_of_nonneg_right hu1 he0
    have k4 := mul_nonneg (mul_nonneg hu0.le hu0.le) huS
    linarith only [k1, r2, hr', he, k3, k4, he0]
  have hdn : (A + B) * (1 - u) * (1 - u) - r ≤ 0 := by
    refine le_of_mul_le_mul_left ?_ hu2
    have k3 := mul_le_mul_of_nonneg_right hu1 he0
    have k5 := mul_le_mul_of_nonneg_right hu1 (mul_nonneg hu0.le huS)
    linarith only [p1, q1, r1, hr', he, k3, k5, he0]
  have hh := Real.sqrt_nonneg (A + B)
  have hhS := Real.mul_self_sqrt hS
  set h := Real.sqrt (A + B)
  have a1 : Real.sqrt r ≤ h * (1 + u) := by
    rw [Real.sqrt_le_left (mul_nonneg hh hu2.le)]
    have : (h * (1 + u)) ^ 2 = h * h * (1 + u) * (1 + u) := by ring
    rw [this, hhS]; linarith only [hup]
  have a2 : h * (1 - u) ≤ Real.sqrt r := by
    refine Real.le_sqrt_of_sq_le ?_
    have : (h * (1 - u)) ^ 2 = h * h * (1 - u) * (1 - u) := by ring
    rw [this, hhS]; linarith only [hdn]
  rw [abs_le]; constructor <;> linarith only [a1, a2]

end Mathri.Hypot
