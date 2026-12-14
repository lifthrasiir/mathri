/-
One step of Horner's scheme on real numbers, rounded in any mode: an FMA step `m ≈ r·a + c`
(`horner_fma`) and a product `m ≈ r·a` (`horner_mul`), with `a` within `e` of the exact `A` and the
rounding within `U·|z| + H` of its exact result `z` (`U = 2u`, `H = 2η` in any mode,
`Mathri.F64.roundAtM_err`).
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Mathri.F64

/-- An FMA step `m ≈ r·a + c` with `a` within `e` of `A`. -/
theorem horner_fma {U H r a A c m R e B : ℝ} (hU : 0 ≤ U) (hr : |r| ≤ R) (ha : |a - A| ≤ e)
    (hB : |c + r * A| ≤ B) (hm : |m - (r * a + c)| ≤ U * |r * a + c| + H) :
    |m - (c + r * A)| ≤ R * e + U * (B + R * e) + H := by
  have hR : 0 ≤ R := (abs_nonneg r).trans hr
  have h1 : |r * a - r * A| ≤ R * e := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul hr ha (abs_nonneg _) hR
  have h2 : |r * a + c| ≤ B + R * e := by
    have e' : r * a + c = (c + r * A) + (r * a - r * A) := by ring
    rw [e']; exact (abs_add_le _ _).trans (by linarith only [hB, h1])
  have h3 : U * |r * a + c| ≤ U * (B + R * e) := mul_le_mul_of_nonneg_left h2 hU
  have e' : m - (c + r * A) = (m - (r * a + c)) + (r * a - r * A) := by ring
  rw [e']; refine (abs_add_le _ _).trans ?_; linarith only [hm, h1, h3]

/-- A product `m ≈ r·a` with `a` within `e` of `A`. -/
theorem horner_mul {U H r a A m R e B : ℝ} (hU : 0 ≤ U) (hr : |r| ≤ R) (ha : |a - A| ≤ e)
    (hA : |A| ≤ B) (hm : |m - r * a| ≤ U * |r * a| + H) :
    |m - r * A| ≤ R * e + U * (R * (B + e)) + H := by
  have hR : 0 ≤ R := (abs_nonneg r).trans hr
  have h1 : |r * a - r * A| ≤ R * e := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul hr ha (abs_nonneg _) hR
  have h2 : |r * a| ≤ R * (B + e) := by
    rw [abs_mul]
    have : |a| ≤ B + e := by
      have := abs_sub_abs_le_abs_sub a A; linarith only [this, ha, hA]
    exact mul_le_mul hr this (abs_nonneg _) hR
  have h3 : U * |r * a| ≤ U * (R * (B + e)) := mul_le_mul_of_nonneg_left h2 hU
  have e' : m - r * A = (m - r * a) + (r * a - r * A) := by ring
  rw [e']; refine (abs_add_le _ _).trans ?_; linarith only [hm, h1, h3]

end Mathri.F64
