/-
The normal distribution function `Φ(x) = 1/√(2π)·∫_{-∞}^x e^(-t²/2) dt` (`ndtr`) by the
complementary error function: `Φ(x) = erfc(-x/√2)/2` (`ndtr_eq_erfc`), `Φ(-x) = 1 - Φ(x)`, and
`Φ(-x) = e^(-x²/2)·erfcx(x/√2)/2`.
-/
module

public import FloatLib.Numerics.SpecialFunctions.Erfcx
import Mathri.Real.Erfcx
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

open Real MeasureTheory Filter Set FloatLib.Numerics
open scoped Topology

namespace Mathri.Special.Ndtr

/-- **The normal distribution function** `Φ`. -/
noncomputable def ndtr (x : ℝ) : ℝ := (√(2 * π))⁻¹ * ∫ t in Iic x, exp (-(t ^ 2 / 2))

/-- **`Φ(x) = erfc(-x/√2)/2`.** -/
theorem ndtr_eq_erfc (x : ℝ) : ndtr x = erfc (-(x / √2)) / 2 := by
  have h2 : 0 < √(2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hpi : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hs : √(2 * π) = √2 * √π := Real.sqrt_mul (by norm_num) _
  have h22 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set g : ℝ → ℝ := fun t => √(2 * π) * ((1 + erf (t / √2)) / 2) with hg
  have hd : ∀ t ∈ Iic x, HasDerivAt g (exp (-(t ^ 2 / 2))) t := by
    intro t _
    have h1 := (hasDerivAt_erf (t / √2)).comp t ((hasDerivAt_id t).div_const (√2))
    have h3 := ((h1.const_add 1).div_const 2).const_mul (√(2 * π))
    refine (h3.congr_deriv ?_)
    rw [div_pow, h22, hs]
    field_simp
  have hint : IntegrableOn (fun t : ℝ => exp (-(t ^ 2 / 2))) (Iic x) := by
    have := integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
    refine (this.congr (Filter.Eventually.of_forall fun t => ?_)).integrableOn
    show exp (-(1 / 2) * t ^ 2) = exp (-(t ^ 2 / 2))
    congr 1; ring
  have hlim : Tendsto g atBot (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => erf (t / √2)) atBot (𝓝 (-1)) := by
      have h0 : Tendsto (fun t : ℝ => -(t / √2)) atBot atTop :=
        tendsto_neg_atBot_atTop.comp (tendsto_id.atBot_div_const h2)
      have h3 := (tendsto_erf_atTop.comp h0).neg
      simpa [Function.comp_def, erf_neg] using h3
    have h3 := ((h1.const_add 1).div_const 2).const_mul (√(2 * π))
    simpa [hg] using h3
  have hI := integral_Iic_of_hasDerivAt_of_tendsto' hd hint hlim
  unfold ndtr
  rw [hI, sub_zero, hg]
  have hne : √(2 * π) ≠ 0 := by rw [hs]; positivity
  simp only [erfc, erf_neg]
  field_simp
  ring

theorem ndtr_neg (x : ℝ) : ndtr (-x) = 1 - ndtr x := by
  rw [ndtr_eq_erfc, ndtr_eq_erfc, erfc, erfc, neg_div, neg_neg, erf_neg]; ring

theorem ndtr_zero : ndtr 0 = 1 / 2 := by rw [ndtr_eq_erfc]; simp [erfc]

theorem ndtr_pos (x : ℝ) : 0 < ndtr x := by
  rw [ndtr_eq_erfc, erfc]; have := erf_lt_one (-(x / √2)); linarith only [this]

theorem ndtr_lt_one (x : ℝ) : ndtr x < 1 := by
  have h := ndtr_pos (-x); rw [ndtr_neg] at h; linarith only [h]

/-- `Φ(x) = 1/2 + erf(x/√2)/2`. -/
theorem ndtr_eq_erf (x : ℝ) : ndtr x = 1 / 2 + erf (x / √2) / 2 := by
  rw [ndtr_eq_erfc, erfc, erf_neg]; ring

/-- `Φ(-x) = e^(-x²/2)·erfcx(x/√2)/2`. -/
theorem ndtr_neg_eq (x : ℝ) : ndtr (-x) = exp (-(x ^ 2 / 2)) * erfcx (x / √2) / 2 := by
  rw [ndtr_eq_erfc, neg_div, neg_neg, Mathri.Real.erfc_eq_exp_mul_erfcx, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

end Mathri.Special.Ndtr
