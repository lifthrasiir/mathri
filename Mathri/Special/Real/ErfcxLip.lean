/-
`erfcx` at a perturbed argument: `erfcx (c + h)` within `4δ·erfcx c` of `erfcx c` for `|h| ≤ δ·c`,
`c ≥ 7/16` (`abs_erfcx_add_sub_le`), from Taylor's bound of degree 0
(`Mathri.Real.abs_erfcx_sub_taylor`) and the lower bound `erfcx c ≥ 2/√π·c/(1 + 2c²)`
(`erfcx_ge`), which is `I₀ = 2I₂ + 2c·I₁ ≥ 2c·I₁` for the moments `Mathri.Real.erfcxI`.
-/
module

public import Mathri.Real.ErfcxTay

@[expose] public section

open Real MeasureTheory Set FloatLib.Numerics

namespace Mathri.Real

/-- **A lower bound of `erfcx`**: `2/√π·c/(1 + 2c²)`. -/
theorem erfcx_ge {c : ℝ} (hc : 0 < c) : 2 / √π * (c / (1 + 2 * c ^ 2)) ≤ erfcx c := by
  have h1 := erfcxI_one hc
  have h2 := erfcxI_succ_succ hc 0
  have h3 : 0 ≤ erfcxI c 2 := by
    unfold erfcxI
    refine setIntegral_nonneg measurableSet_Ioi (fun s hs => ?_)
    have hs0 : (0 : ℝ) ≤ s := le_of_lt hs
    unfold erfcxW; positivity
  have e : erfcx c = 2 / √π * erfcxI c 0 := by
    rw [← erfcxA_zero, erfcxA]; simp
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  norm_num at h2
  have h4 : c * (2 * erfcxI c 1 + 2 * c * erfcxI c 0) = c := by rw [h1, mul_one]
  nlinarith only [h2, h3, h4]

/-- **`erfcx` at a perturbed argument.** -/
theorem abs_erfcx_add_sub_le {c h δ : ℝ} (hc : 7 / 16 ≤ c) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 100)
    (hh : |h| ≤ δ * c) : |erfcx (c + h) - erfcx c| ≤ 4 * δ * erfcx c := by
  have hc0 : 0 < c := by linarith only [hc]
  have hdc : δ * c ≤ 1 / 100 * c := mul_le_mul_of_nonneg_right hδ hc0.le
  have ht := abs_erfcx_sub_taylor (c := c) (r := δ * c) (by linarith only [hdc, hc0]) hh 1
  simp only [Finset.sum_range_one, pow_zero, mul_one, erfcxA_zero, pow_one] at ht
  refine ht.trans ?_
  have hpi : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hg := mul_le_mul_of_nonneg_left (erfcx_ge hc0) (by positivity : 0 ≤ 4 * δ)
  refine le_trans ?_ hg
  have e1 : c - δ * c = c * (1 - δ) := by ring
  have h1d : 0 < 1 - δ := by linarith only [hδ]
  have hsq : 99 / 100 * (99 / 100) ≤ (1 - δ) ^ 2 := by
    rw [pow_two]; exact mul_le_mul (by linarith only [hδ]) (by linarith only [hδ]) (by norm_num) h1d.le
  have hc2 : 49 / 256 ≤ c ^ 2 := by
    have := mul_le_mul hc hc (by norm_num) hc0.le
    rw [pow_two]; linarith only [this]
  have key : 1 / (c * (1 - δ) ^ 2) ≤ 8 * (c / (1 + 2 * c ^ 2)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have h8 : 8 * c ^ 2 * (99 / 100 * (99 / 100)) ≤ 8 * c ^ 2 * (1 - δ) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have e : 8 * c * (c * (1 - δ) ^ 2) = 8 * c ^ 2 * (1 - δ) ^ 2 := by ring
    rw [e]; linarith only [h8, hc2]
  have k2 := mul_le_mul_of_nonneg_left key (by positivity : 0 ≤ δ / √π)
  have e2 : 1 / √π * (δ * c / (c - δ * c) ^ (1 + 1)) = δ / √π * (1 / (c * (1 - δ) ^ 2)) := by
    rw [e1]; field_simp; ring
  have e3 : 4 * δ * (2 / √π * (c / (1 + 2 * c ^ 2))) = δ / √π * (8 * (c / (1 + 2 * c ^ 2))) := by
    ring
  rw [e2, e3]; exact k2

end Mathri.Real
