/-
`log Φ(x)` on the reals, for the kernels of `log_ndtr`.

* `ndtrR_eq`: `Φ(x) = erfc(-x/√2)/2`;
* `erfcx_ge`: `erfcx T ≥ 1/100` for `T ≤ 22`;
* `erfc_rel`: a relative error `2^-52` of the argument `T ≤ 22` moves `erfc T` by at most `2^-36`,
  relatively;
* `log_rel`, `log1p_rel`: the logarithms of an approximation of `W ≤ 1/2`;
* `logNdtr_far`: for `a ≥ 30`, `log Φ(-a) = -a²/2 + log((1 - 1/a² + 3/a⁴)/(a√(2π)))` within `10^-7`.
-/
module

public import Mathri.Special.LogNdtr.Spec
public import FloatLib.Numerics.SpecialFunctions.Erfcx
import Mathri.Real.Erf
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

namespace Mathri.Special.LogNdtr

open FloatLib.Numerics MeasureTheory Filter Set
open scoped Topology

set_option exponentiation.threshold 2000

/-! ## `Φ` as `erfc` -/

/-- **`Φ(x) = erfc(-x/√2)/2`.** -/
theorem ndtrR_eq (x : ℝ) : ndtrR x = erfc (-x / √2) / 2 := by
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have hpi : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs : √(2 * Real.pi) = √2 * √Real.pi := Real.sqrt_mul (by norm_num) _
  set g : ℝ → ℝ := fun t => √2 * √Real.pi / 2 * erfc (-t / √2) with hg
  have hd : ∀ t ∈ Iic x, HasDerivAt g (Real.exp (-t ^ 2 / 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => -t / √2) (-1 / √2) t := by
      simpa using ((hasDerivAt_id t).neg).div_const (√2)
    have h3 := (hasDerivAt_erf (-t / √2)).comp t h1
    have h4 : HasDerivAt (fun t => erfc (-t / √2))
        (-(2 / √Real.pi * Real.exp (-(-t / √2) ^ 2) * (-1 / √2))) t := by
      simpa [erfc, Function.comp_def] using h3.const_sub 1
    have h5 := h4.const_mul (√2 * √Real.pi / 2)
    convert h5 using 1
    have e : -(-t / √2) ^ 2 = -t ^ 2 / 2 := by
      rw [div_pow, pow_two (√2), hsq]; ring
    rw [e]; field_simp
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2 / 2)) (Iic x) := by
    have h := integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
    refine (h.congr (Filter.Eventually.of_forall fun t => ?_)).integrableOn
    simp only; congr 1; ring
  have hlim : Tendsto g atBot (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -t / √2) atBot atTop :=
      tendsto_neg_atBot_atTop.atTop_div_const h2
    have h3 : Tendsto (fun t : ℝ => erfc (-t / √2)) atBot (𝓝 0) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_erf_atTop.comp h1)
      simpa [erfc, Function.comp_def] using this
    have := h3.const_mul (√2 * √Real.pi / 2)
    rwa [mul_zero] at this
  have hI := integral_Iic_of_hasDerivAt_of_tendsto' hd hint hlim
  unfold ndtrR
  rw [hI, hg, hs]
  field_simp
  ring

/-! ## Bounds of `erfcx` -/

private theorem sqrt_pi_bounds : 1.77 ≤ √Real.pi ∧ √Real.pi ≤ 1.78 := by
  constructor
  · rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]
    have := Real.pi_gt_d2; norm_num at this ⊢; linarith only [this]
  · rw [Real.sqrt_le_left (by norm_num)]
    have := Real.pi_lt_d2; norm_num at this ⊢; linarith only [this]

private theorem erf_one_enc : (Enclosure.erf 1 40).hi ≤ 9 / 10 := by decide +kernel

theorem erfcx_ge {T : ℝ} (h : T ≤ 22) : 1 / 100 ≤ erfcx T := by
  rcases le_total T 1 with h1 | h1
  · have hm : erf T ≤ erf 1 := strictMono_erf.monotone h1
    have hc := ((Enclosure.converges_erf 1).contains 40).2
    have hb := (Rat.cast_le (K := ℝ)).2 erf_one_enc
    push_cast at hc hb
    have hE : 1 ≤ Real.exp (T ^ 2) := Real.one_le_exp (sq_nonneg T)
    have he : 1 / 10 ≤ erfc T := by unfold erfc; linarith only [hm, hc, hb]
    unfold erfcx
    have := mul_le_mul hE he (by norm_num) (by positivity)
    linarith only [this]
  · have hT : 0 < T := by linarith only [h1]
    have hs := sum_erfcxTerm_le hT 1
    rw [show 2 * 1 = 2 by norm_num, Finset.sum_range_succ, Finset.sum_range_one] at hs
    simp only [erfcxTerm, Finset.range_zero, Finset.prod_empty, Finset.range_one,
      Finset.prod_singleton, Nat.cast_zero, zero_add] at hs
    have hT2 : 1 ≤ T ^ 2 := by nlinarith only [h1]
    have h2 : -(1 / 2 : ℝ) ≤ -(1 / 2) / T ^ 2 := by
      rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]; linarith only [hT2]
    have hp := erfcx_pos T
    have hq := sqrt_pi_bounds.2
    have h3 : √Real.pi * T * erfcx T ≤ 1.78 * 22 * erfcx T :=
      mul_le_mul_of_nonneg_right (mul_le_mul hq h hT.le (by norm_num)) hp.le
    norm_num at h3
    linarith only [hs, h2, h3]

private theorem abs_exp_sub_one {d : ℝ} (h : |d| ≤ 1) : |Real.exp d - 1| ≤ 2 * |d| :=
  Real.abs_exp_sub_one_le h

/-- `erfc` at an approximate argument. -/
theorem erfc_rel {T t : ℝ} (h0 : 0 ≤ T) (hT : T ≤ 22) (ht0 : 0 ≤ t)
    (ht : |t - T| ≤ 1 / 2 ^ 51 * T) : |erfc t - erfc T| ≤ 1 / 2 ^ 36 * erfc T := by
  have hX := erfcx_ge hT
  have hXp := erfcx_pos T
  have hd1 : |t - T| ≤ 22 / 2 ^ 51 := by linarith only [ht, hT]
  have hk : 2 / √Real.pi ≤ 2 := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 Real.pi_pos)]
    linarith only [sqrt_pi_bounds.1]
  have hx : |erfcx t - erfcx T| ≤ 1 / 2 ^ 38 * erfcx T := by
    have h := abs_erfcx_sub_erfcx_le t T
    rw [max_eq_left (by simp only [Left.neg_nonpos_iff, le_min_iff]; exact ⟨ht0, h0⟩),
      erfcxSlope_zero] at h
    have h2 : 2 / √Real.pi * |t - T| ≤ 2 * (22 / 2 ^ 51) :=
      mul_le_mul hk hd1 (abs_nonneg _) (by norm_num)
    have h3 : 2 * (22 / 2 ^ 51) ≤ 1 / 2 ^ 38 * (1 / 100 : ℝ) := by norm_num
    linarith only [h, h2, h3, hX]
  set d := T ^ 2 - t ^ 2 with hd
  have hdb : |d| ≤ 1 / 2 ^ 41 := by
    have e : d = -(t - T) * (t + T) := by rw [hd]; ring
    have h45 : |t + T| ≤ 45 := by
      have := (abs_le.1 hd1).2
      rw [abs_of_nonneg (by linarith only [ht0, h0])]
      have : (22 : ℝ) / 2 ^ 51 ≤ 1 := by norm_num
      linarith only [this, (abs_le.1 hd1).2, hT]
    rw [e, abs_mul, abs_neg]
    exact (mul_le_mul hd1 h45 (abs_nonneg _) (by positivity)).trans (by norm_num)
  have hE := abs_exp_sub_one (hdb.trans (by norm_num))
  have hE' : |Real.exp d - 1| ≤ 1 / 2 ^ 40 := by linarith only [hE, hdb]
  have e1 : erfc t = Real.exp (-T ^ 2) * Real.exp d * erfcx t := by
    unfold erfcx
    rw [← Real.exp_add, ← mul_assoc, ← Real.exp_add, hd,
      show -T ^ 2 + (T ^ 2 - t ^ 2) + t ^ 2 = 0 by ring, Real.exp_zero, one_mul]
  have e2 : erfc T = Real.exp (-T ^ 2) * erfcx T := by
    unfold erfcx; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hq : |Real.exp d * erfcx t - erfcx T| ≤ 1 / 2 ^ 36 * erfcx T := by
    have hxt : |erfcx t| ≤ 2 * erfcx T := by
      have := abs_sub_abs_le_abs_sub (erfcx t) (erfcx T)
      rw [abs_of_pos hXp] at this
      linarith only [this, hx, hXp]
    have h1 : |(Real.exp d - 1) * erfcx t| ≤ 1 / 2 ^ 40 * (2 * erfcx T) := by
      rw [abs_mul]; exact mul_le_mul hE' hxt (abs_nonneg _) (by positivity)
    have := abs_add_le ((Real.exp d - 1) * erfcx t) (erfcx t - erfcx T)
    rw [show (Real.exp d - 1) * erfcx t + (erfcx t - erfcx T) =
      Real.exp d * erfcx t - erfcx T by ring] at this
    linarith only [this, h1, hx, hXp]
  rw [e1, e2, show Real.exp (-T ^ 2) * Real.exp d * erfcx t - Real.exp (-T ^ 2) * erfcx T =
    Real.exp (-T ^ 2) * (Real.exp d * erfcx t - erfcx T) by ring, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  have := mul_le_mul_of_nonneg_left hq (Real.exp_pos (-T ^ 2)).le
  linarith only [this]

/-- `erfc T` is far above the subnormal range for `0 ≤ T ≤ 22`. -/
theorem erfc_ge {T : ℝ} (h0 : 0 ≤ T) (h : T ≤ 22) : 1 / 2 ^ 720 ≤ erfc T := by
  have e2 : erfc T = Real.exp (-T ^ 2) * erfcx T := by
    unfold erfcx; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have h3 : Real.exp 1 ≤ 2.72 := by
    have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith only [this]
  have hb : Real.exp (T ^ 2) ≤ 2 ^ 700 := by
    calc Real.exp (T ^ 2) ≤ Real.exp ((484 : ℕ) * 1) := by
          apply Real.exp_le_exp.2; push_cast; nlinarith only [h0, h]
      _ = Real.exp 1 ^ 484 := Real.exp_nat_mul 1 484
      _ ≤ 2.72 ^ 484 := pow_le_pow_left₀ (Real.exp_pos 1).le h3 _
      _ ≤ 2 ^ 700 := by norm_num
  have h1 : 1 / 2 ^ 700 ≤ Real.exp (-T ^ 2) := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos _) hb
  rw [e2]
  calc (1 : ℝ) / 2 ^ 720 ≤ 1 / 2 ^ 700 * (1 / 100) := by norm_num
    _ ≤ _ := mul_le_mul h1 (erfcx_ge h) (by norm_num) (Real.exp_pos _).le

/-! ## The logarithms -/

/-- `|log a - log b| ≤ 2|a - b|/b` for `|a - b| ≤ b/2`. -/
theorem abs_log_sub_le {a b c : ℝ} (hb : 0 < b) (hc : c ≤ 1 / 2) (h : |a - b| ≤ c * b) :
    |Real.log a - Real.log b| ≤ 2 * c := by
  have hc0 : 0 ≤ c := by
    by_contra hn
    push Not at hn
    have := abs_nonneg (a - b)
    nlinarith only [this, h, hn, hb]
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hcb : c * b ≤ 1 / 2 * b := mul_le_mul_of_nonneg_right hc hb.le
  have ha : b / 2 ≤ a := by linarith only [h1, hcb]
  have ha0 : 0 < a := by linarith only [ha, hb]
  rw [← Real.log_div ha0.ne' hb.ne', abs_le]
  constructor
  · have := Real.one_sub_inv_le_log_of_pos (div_pos ha0 hb)
    have e : -(2 * c) ≤ 1 - (a / b)⁻¹ := by
      rw [inv_div]
      have : b / a ≤ 1 + 2 * c := by
        rw [div_le_iff₀ ha0]; nlinarith only [h1, ha, hc0, hb, mul_nonneg hc0 (by linarith only [ha] : 0 ≤ a - b / 2)]
      linarith only [this]
    exact e.trans this
  · have := Real.log_le_sub_one_of_pos (div_pos ha0 hb)
    have e : a / b - 1 ≤ 2 * c := by
      rw [div_sub_one hb.ne', div_le_iff₀ hb]
      linarith only [h2, mul_nonneg hc0 hb.le]
    exact this.trans e

/-- `log` of an approximation of `W ≤ 1/2`. -/
theorem log_rel {w W c : ℝ} (hW : 0 < W) (hW2 : W ≤ 1 / 2) (hc : c ≤ 1 / 2)
    (h : |w - W| ≤ c * W) : |Real.log w - Real.log W| ≤ 4 * c * |Real.log W| ∧
      1 / 2 ≤ |Real.log W| := by
  have h1 := abs_log_sub_le hW hc h
  have h2 : Real.log W ≤ Real.log (1 / 2) := Real.log_le_log hW hW2
  have h3 : Real.log (1 / 2) ≤ -(1 / 2) := by
    rw [one_div, Real.log_inv]; have := Real.log_two_gt_d9; norm_num at this ⊢; linarith only [this]
  have h4 : 1 / 2 ≤ |Real.log W| := by
    rw [abs_of_nonpos (by linarith only [h2, h3])]; linarith only [h2, h3]
  have hc0 : 0 ≤ c := by
    by_contra hn
    push Not at hn
    nlinarith only [abs_nonneg (w - W), h, hn, hW]
  refine ⟨h1.trans ?_, h4⟩
  have := mul_le_mul_of_nonneg_left h4 hc0
  linarith only [this]

/-- `log(1 - ·)` of an approximation of `W ≤ 1/2`. -/
theorem log1p_rel {w W c : ℝ} (hW : 0 < W) (hW2 : W ≤ 1 / 2) (hc : c ≤ 1 / 4)
    (h : |w - W| ≤ c * W) : |Real.log (1 + -w) - Real.log (1 - W)| ≤ 4 * c * |Real.log (1 - W)| ∧
      W ≤ |Real.log (1 - W)| ∧ |Real.log (1 - W)| ≤ 2 * W := by
  have hc0 : 0 ≤ c := by
    by_contra hn
    push Not at hn
    nlinarith only [abs_nonneg (w - W), h, hn, hW]
  have h1W : 0 < 1 - W := by linarith only [hW2]
  have hu : Real.log (1 - W) ≤ -W := by
    have := Real.log_le_sub_one_of_pos h1W; linarith only [this]
  have hl : -(2 * W) ≤ Real.log (1 - W) := by
    have := Real.one_sub_inv_le_log_of_pos h1W
    have e : (1 - W)⁻¹ ≤ 1 + 2 * W := by
      rw [inv_le_iff_one_le_mul₀ h1W]; nlinarith only [hW, hW2]
    linarith only [this, e]
  have habs : |Real.log (1 - W)| = -Real.log (1 - W) :=
    abs_of_nonpos (by linarith only [hu, hW])
  have hk : |1 + -w - (1 - W)| ≤ 2 * (c * W) * (1 - W) := by
    rw [show 1 + -w - (1 - W) = -(w - W) by ring, abs_neg]
    have h0 : 0 ≤ c * W := mul_nonneg hc0 hW.le
    have := mul_le_mul_of_nonneg_left (by linarith only [hW2] : 1 / 2 ≤ 1 - W) h0
    linarith only [h, this]
  have hcW : 2 * (c * W) ≤ 1 / 2 := by nlinarith only [hc, hW2, hc0, hW]
  have h1 := abs_log_sub_le h1W hcW hk
  refine ⟨h1.trans ?_, by rw [habs]; linarith only [hu], by rw [habs]; linarith only [hl]⟩
  rw [habs]
  have := mul_le_mul_of_nonneg_left (by linarith only [hu] : W ≤ -Real.log (1 - W)) hc0
  linarith only [this]

/-! ## Far below zero -/

/-- The first terms of the asymptotic expansion, at `u = 1/a²`. -/
noncomputable def farG (u : ℝ) : ℝ := 1 - u + 3 * u ^ 2

/-- **`log Φ(-a)` for `a ≥ 30`.** -/
theorem logNdtr_far {a : ℝ} (ha : 30 ≤ a) :
    |logNdtrR (-a) - (-(a ^ 2 / 2) + Real.log ((√(2 * Real.pi))⁻¹ / a * farG (1 / a ^ 2)))| ≤
      1 / 10 ^ 7 := by
  have ha0 : 0 < a := by linarith only [ha]
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have hpi : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : √(2 * Real.pi) = √2 * √Real.pi := Real.sqrt_mul (by norm_num) _
  set T := a / √2 with hTd
  have hT : 0 < T := div_pos ha0 h2
  have hT2 : T ^ 2 = a ^ 2 / 2 := by rw [hTd, div_pow, hsq]
  set v := 1 / a ^ 2 with hv
  have hv0 : 0 < v := by positivity
  have hv1 : v ≤ 1 / 900 := by
    rw [hv]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith only [ha])
  have t0 : erfcxTerm T 0 = 1 := by simp [erfcxTerm]
  have t1 : erfcxTerm T 1 = -v := by
    simp only [erfcxTerm, Finset.range_one, Finset.prod_singleton, hT2, hv]; push_cast; field_simp
    norm_num
  have t2 : erfcxTerm T 2 = 3 * v ^ 2 := by
    simp only [erfcxTerm, Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, hT2, hv]
    push_cast; field_simp; norm_num
  have t3 : erfcxTerm T 3 = -15 * v ^ 3 := by
    simp only [erfcxTerm, Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, hT2, hv]
    push_cast; field_simp; norm_num
  have hu := le_sum_erfcxTerm hT 1
  have hl := sum_erfcxTerm_le hT 2
  rw [show 2 * 1 + 1 = 3 by norm_num] at hu
  rw [show 2 * 2 = 4 by norm_num] at hl
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, t0, t1, t2, t3] at hu hl
  set G := √Real.pi * T * erfcx T with hG
  have hv3 : v ^ 3 ≤ 1 / 900 ^ 3 := by
    exact (pow_le_pow_left₀ hv0.le hv1 3).trans (by norm_num)
  have hv2 : 0 ≤ v ^ 2 := sq_nonneg v
  have hfar : farG v = 1 - v + 3 * v ^ 2 := rfl
  have hF1 : 99 / 100 ≤ farG v := by rw [hfar]; linarith only [hv1, hv2]
  have hGF : |G - farG v| ≤ 1 / 45000000 * farG v := by
    rw [hfar, abs_le]
    have e : (15 : ℝ) * (1 / 900 ^ 3) ≤ 1 / 45000000 * (99 / 100) := by norm_num
    rw [hfar] at hF1
    constructor <;> linarith only [hu, hl, hv3, e, hF1]
  have hG0 : 0 < G := by
    have := (abs_le.1 hGF).1; linarith only [this, hF1]
  -- `Φ(-a) = e^(-a²/2)·G/(a√(2π))`
  have hP : ndtrR (-a) = Real.exp (-(a ^ 2 / 2)) * ((√(2 * Real.pi))⁻¹ / a * G) := by
    rw [ndtrR_eq, neg_neg, ← hTd]
    have e2 : erfc T = Real.exp (-T ^ 2) * erfcx T := by
      unfold erfcx; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have e3 : (√(2 * Real.pi))⁻¹ / a * G = erfcx T / 2 := by
      rw [hG, hs, hTd]; field_simp; rw [hsq]; ring
    rw [e2, e3, hT2]; ring
  have hK : 0 < (√(2 * Real.pi))⁻¹ / a := by positivity
  have hF0 : 0 < farG v := by linarith only [hF1]
  unfold logNdtrR
  rw [hP, Real.log_mul (Real.exp_pos _).ne' (mul_pos hK hG0).ne', Real.log_exp,
    Real.log_mul hK.ne' hG0.ne', Real.log_mul hK.ne' hF0.ne']
  have h := abs_log_sub_le hF0 (by norm_num) hGF
  rw [show -(a ^ 2 / 2) + (Real.log ((√(2 * Real.pi))⁻¹ / a) + Real.log G) -
    (-(a ^ 2 / 2) + (Real.log ((√(2 * Real.pi))⁻¹ / a) + Real.log (farG v))) =
    Real.log G - Real.log (farG v) by ring]
  exact h.trans (by norm_num)

end Mathri.Special.LogNdtr
