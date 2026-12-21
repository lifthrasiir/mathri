/-
`erf a ≥ min(a, 1/4)` for `a ≥ 0`, so that `erf a ≥ 2^-149` from `a ≥ 2^-149`: the interval version
`mathri_erff_in` needs the result to stay above the least subnormal.
-/
module

public import FloatLib.Numerics.SpecialFunctions.Erf
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Erf

open FloatLib.Numerics

private theorem sqrt_pi_le : √Real.pi ≤ 15 / 8 := by
  rw [show (15 / 8 : ℝ) = √((15 / 8) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
  exact Real.sqrt_le_sqrt (by linarith only [Real.pi_lt_d2])

/-- `x ≤ erf x` on `[0, 1/4]`: the slope `2/√π·e^(-t²)` is at least `1` there. -/
theorem le_erf_small {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 4) : x ≤ erf x := by
  have h := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc (0 : ℝ) (1 / 4))
    (fun t _ => (hasDerivAt_erf t).continuousAt.continuousWithinAt)
    (fun t _ => (hasDerivAt_erf t).differentiableAt.differentiableWithinAt) (C := 1)
    (fun t ht => by
      rw [interior_Icc] at ht
      rw [(hasDerivAt_erf t).deriv]
      have hsq : t ^ 2 ≤ 1 / 16 := by nlinarith only [ht.1, ht.2]
      have hexp : 15 / 16 ≤ Real.exp (-t ^ 2) := by
        linarith only [Real.add_one_le_exp (-t ^ 2), hsq]
      have hpositive : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      rw [div_mul_eq_mul_div, le_div_iff₀ hpositive]
      nlinarith only [sqrt_pi_le, hexp, hpositive])
    0 ⟨le_rfl, by norm_num⟩ x ⟨h0, h1⟩ h0
  rw [erf_zero, sub_zero, sub_zero, one_mul] at h
  exact h

/-- `2^-149 ≤ erf a` from `2^-149 ≤ a`. -/
theorem erf_ge149 {a : ℝ} (ha : (2 : ℝ) ^ (-149 : ℤ) ≤ a) : (2 : ℝ) ^ (-149 : ℤ) ≤ erf a := by
  have h149 : (2 : ℝ) ^ (-149 : ℤ) ≤ 1 / 4 := by norm_num
  have h0 : 0 ≤ a := le_trans (by positivity) ha
  rcases le_total a (1 / 4) with h | h
  · exact ha.trans (le_erf_small h0 h)
  · have := strictMono_erf.monotone h
    have h2 := le_erf_small (x := 1 / 4) (by norm_num) le_rfl
    exact h149.trans (h2.trans this)

end Mathri.Erf
