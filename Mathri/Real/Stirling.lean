/-
Stirling's series of `log Γ` with four corrections, for every real `y > 0`:

    log Γ(y) = (y - 1/2) log y - y + log(2π)/2
               + 1/(12y) - 1/(360y³) + 1/(1260y⁵) - 1/(1680y⁷) + E(y),
    |E(y)| ≤ 4·7!/(2π)^8 / (7 y⁷)                                  (`abs_stirE_le`)

The derivative of `E` is FloatLib's digamma function minus its own asymptotic series, within
`4·7!/(2π)^8 / t⁸` (`FloatLib.Numerics.abs_digamma_sub_le`, four Bernoulli terms). So `E - G` rises
and `E + G` falls for `G(t) = 4·7!/(2π)^8 / (7t⁷)`, and both tend to `0` along the integers, where
`E(n + 1) → 0` is Mathlib's Stirling formula (`Stirling.tendsto_stirlingSeq_sqrt_pi`).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import FloatLib.Numerics.SpecialFunctions.Digamma
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import FloatLib.Numerics.Enclosure.Special.Bernoulli

@[expose] public section

namespace Mathri.Real

open _root_.Real Filter Topology

/-- Stirling's main term. -/
noncomputable def stirMain (y : ℝ) : ℝ := (y - 1 / 2) * Real.log y - y + Real.log (2 * π) / 2

/-- The four corrections. -/
noncomputable def stirCorr (y : ℝ) : ℝ :=
  1 / (12 * y) - 1 / (360 * y ^ 3) + 1 / (1260 * y ^ 5) - 1 / (1680 * y ^ 7)

/-- The remainder. -/
noncomputable def stirE (y : ℝ) : ℝ := Real.log (Real.Gamma y) - stirMain y - stirCorr y

/-- The constant of the derivative's bound, `4·7!/(2π)^8`. -/
noncomputable def stirD : ℝ := 4 * 5040 / (2 * π) ^ 8

private theorem bern (j : ℕ) (hj : j < 9) (h1 : j ≠ 1) :
    (bernoulli j : ℝ) = ((FloatLib.Numerics.bernoulliTable 9).getD j 0 : ℚ) := by
  rw [FloatLib.Numerics.getD_bernoulliTable hj, bernoulli_eq_bernoulli'_of_ne_one h1]

private theorem bvals : (FloatLib.Numerics.bernoulliTable 9).getD 2 0 = 1 / 6 ∧
    (FloatLib.Numerics.bernoulliTable 9).getD 3 0 = 0 ∧
    (FloatLib.Numerics.bernoulliTable 9).getD 4 0 = -1 / 30 ∧
    (FloatLib.Numerics.bernoulliTable 9).getD 5 0 = 0 ∧
    (FloatLib.Numerics.bernoulliTable 9).getD 6 0 = 1 / 42 ∧
    (FloatLib.Numerics.bernoulliTable 9).getD 7 0 = 0 ∧
    (FloatLib.Numerics.bernoulliTable 9).getD 8 0 = -1 / 30 := by decide +kernel

/-- The digamma function's asymptotic series to the term in `c⁻⁸`. -/
private theorem series_eq (c : ℝ) :
    Real.log c - 1 / (2 * c) -
        ∑ j ∈ Finset.range (2 * 4 - 1), (bernoulli (j + 2) : ℝ) / ((j : ℝ) + 2) / c ^ (j + 2) =
      Real.log c - 1 / (2 * c) - 1 / (12 * c ^ 2) + 1 / (120 * c ^ 4) - 1 / (252 * c ^ 6) +
        1 / (240 * c ^ 8) := by
  obtain ⟨h2, h3, h4, h5, h6, h7, h8⟩ := bvals
  simp only [show 2 * 4 - 1 = 7 from rfl, Finset.sum_range_succ, Finset.sum_range_zero]
  rw [bern 2 (by norm_num) (by norm_num), bern 3 (by norm_num) (by norm_num),
    bern 4 (by norm_num) (by norm_num), bern 5 (by norm_num) (by norm_num),
    bern 6 (by norm_num) (by norm_num), bern 7 (by norm_num) (by norm_num),
    bern 8 (by norm_num) (by norm_num), h2, h3, h4, h5, h6, h7, h8]
  push_cast
  ring

/-- The derivative of the remainder. -/
noncomputable def stirE' (t : ℝ) : ℝ :=
  FloatLib.Numerics.digamma t - (Real.log t - 1 / (2 * t) - 1 / (12 * t ^ 2) +
    1 / (120 * t ^ 4) - 1 / (252 * t ^ 6) + 1 / (240 * t ^ 8))

theorem abs_stirE'_le {t : ℝ} (ht : 0 < t) : |stirE' t| ≤ stirD / t ^ 8 := by
  have h := FloatLib.Numerics.abs_digamma_sub_le ht (k := 4) (by norm_num)
  rw [series_eq] at h
  unfold stirE' stirD
  convert h using 2
  norm_num [Nat.factorial]

private theorem hasDerivAt_logGamma {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => Real.log (Real.Gamma s)) (FloatLib.Numerics.digamma t) t := by
  have hg : DifferentiableAt ℝ Real.Gamma t :=
    Real.differentiableAt_Gamma fun m h => by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd : DifferentiableAt ℝ (fun s => Real.log (Real.Gamma s)) t :=
    hg.log (Real.Gamma_pos_of_pos ht).ne'
  rw [FloatLib.Numerics.digamma_eq_deriv_log_gamma ht]
  exact hd.hasDerivAt

private theorem hasDerivAt_stirMain {t : ℝ} (ht : 0 < t) :
    HasDerivAt stirMain (Real.log t - 1 / (2 * t)) t := by
  have h0 : t ≠ 0 := ht.ne'
  have h1 := ((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).mul (Real.hasDerivAt_log h0)
  have h2 := (h1.sub (hasDerivAt_id t)).add_const (Real.log (2 * π) / 2)
  convert h2 using 1
  · funext y; simp [stirMain]
  · simp only [id]; field_simp; ring

private theorem hasDerivAt_stirCorr {t : ℝ} (ht : 0 < t) :
    HasDerivAt stirCorr (-1 / (12 * t ^ 2) + 1 / (120 * t ^ 4) - 1 / (252 * t ^ 6) +
      1 / (240 * t ^ 8)) t := by
  have h0 : t ≠ 0 := ht.ne'
  have e : stirCorr = fun y => (1 / 12) * y⁻¹ - (1 / 360) * (y ^ 3)⁻¹ +
      (1 / 1260) * (y ^ 5)⁻¹ - (1 / 1680) * (y ^ 7)⁻¹ := by
    funext y; unfold stirCorr; field_simp
  rw [e]
  have d1 := (hasDerivAt_inv h0).const_mul (1 / 12 : ℝ)
  have d3 := ((hasDerivAt_pow 3 t).inv (pow_ne_zero 3 h0)).const_mul (1 / 360 : ℝ)
  have d5 := ((hasDerivAt_pow 5 t).inv (pow_ne_zero 5 h0)).const_mul (1 / 1260 : ℝ)
  have d7 := ((hasDerivAt_pow 7 t).inv (pow_ne_zero 7 h0)).const_mul (1 / 1680 : ℝ)
  convert ((d1.sub d3).add d5).sub d7 using 1
  field_simp
  ring

theorem hasDerivAt_stirE {t : ℝ} (ht : 0 < t) : HasDerivAt stirE (stirE' t) t := by
  have h : HasDerivAt (fun s => Real.log (Real.Gamma s) - stirMain s - stirCorr s) _ t :=
    ((hasDerivAt_logGamma ht).sub (hasDerivAt_stirMain ht)).sub (hasDerivAt_stirCorr ht)
  exact h.congr_deriv (by unfold stirE'; ring)

private theorem tendsto_inv_succ :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

/-- `(n + 1/2) log(1 + 1/n) → 1`. -/
private theorem tendsto_halfLog :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1 / 2) * Real.log (1 + 1 / (n : ℝ))) atTop (𝓝 1) := by
  have a := (Real.tendsto_mul_log_one_add_div_atTop 1).comp tendsto_natCast_atTop_atTop
  have b : Tendsto (fun n : ℕ => Real.log (1 + 1 / (n : ℝ))) atTop (𝓝 0) := by
    have := (Real.continuousAt_log (by norm_num : (1 : ℝ) + 0 ≠ 0)).tendsto.comp
      (tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat)
    simpa [Function.comp_def] using this
  have := a.add (b.const_mul (1 / 2))
  simp only [mul_zero, add_zero] at this
  refine this.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp]
  ring

private theorem tendsto_stirCorr : Tendsto (fun n : ℕ => stirCorr ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have hi := tendsto_inv_succ
  have := (((hi.const_mul (1 / 12)).sub ((hi.pow 3).const_mul (1 / 360))).add
    ((hi.pow 5).const_mul (1 / 1260))).sub ((hi.pow 7).const_mul (1 / 1680))
  simp only [mul_zero, sub_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at this
  refine this.congr' (Eventually.of_forall fun n => ?_)
  unfold stirCorr
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- `E(n + 1) + corrections`, written with Mathlib's Stirling sequence. -/
private theorem stirE_add_corr (n : ℕ) (hn : 0 < n) :
    stirE ((n : ℝ) + 1) + stirCorr ((n : ℝ) + 1) =
      Real.log (Stirling.stirlingSeq n) -
        ((n : ℝ) + 1 / 2) * Real.log (1 + 1 / (n : ℝ)) + 1 - Real.log (√π) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hG : Real.Gamma ((n : ℝ) + 1) = (Nat.factorial n : ℝ) := by
    have := Real.Gamma_nat_eq_factorial n
    simpa using this
  have e1 : Real.log (1 + 1 / (n : ℝ)) = Real.log ((n : ℝ) + 1) - Real.log n := by
    rw [← Real.log_div (by positivity) hn'.ne']
    congr 1
    field_simp
  rw [Stirling.log_stirlingSeq_formula, stirE, stirMain, hG, e1,
    Real.log_mul (by norm_num) hn'.ne', Real.log_div hn'.ne' (by positivity), Real.log_exp,
    Real.log_sqrt pi_pos.le, Real.log_mul (by norm_num) pi_pos.ne']
  ring

/-- `E(n + 1) → 0`: Stirling's formula. -/
theorem tendsto_stirE_nat : Tendsto (fun n : ℕ => stirE ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have hS := (Real.continuousAt_log (by positivity : √π ≠ 0)).tendsto.comp
    Stirling.tendsto_stirlingSeq_sqrt_pi
  have key : Tendsto (fun n : ℕ => stirE ((n : ℝ) + 1) + stirCorr ((n : ℝ) + 1)) atTop
      (𝓝 (Real.log (√π) - 1 + 1 - Real.log (√π))) := by
    refine (((hS.sub tendsto_halfLog).add_const 1).sub_const (Real.log (√π))).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [stirE_add_corr n hn]
    rfl
  have := key.sub tendsto_stirCorr
  simpa using this

/-- **Stirling's series**: `|E(y)| ≤ 4·7!/(2π)^8/(7y⁷)` for `y > 0`. -/
theorem abs_stirE_le {y : ℝ} (hy : 0 < y) : |stirE y| ≤ stirD / (7 * y ^ 7) := by
  set G : ℝ → ℝ := fun t => stirD / (7 * t ^ 7) with hG
  have hGd : ∀ t : ℝ, 0 < t → HasDerivAt G (-(stirD / t ^ 8)) t := fun t ht => by
    have := ((hasDerivAt_pow 7 t).inv (pow_ne_zero 7 ht.ne')).const_mul (stirD / 7)
    convert this using 1
    · funext s; simp only [hG, Pi.inv_apply]; field_simp
    · field_simp; ring
  have dS : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t => stirE t - G t) (stirE' t - -(stirD / t ^ 8)) t :=
    fun t ht => (hasDerivAt_stirE ht).sub (hGd t ht)
  have dA : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t => stirE t + G t) (stirE' t + -(stirD / t ^ 8)) t :=
    fun t ht => (hasDerivAt_stirE ht).add (hGd t ht)
  have mono : MonotoneOn (fun t => stirE t - G t) (Set.Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun t ht => (dS t ht).continuousAt.continuousWithinAt) ?_ ?_ <;> rw [interior_Ioi]
    · exact fun t ht => (dS t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(dS t ht).deriv]
      have := abs_stirE'_le (Set.mem_Ioi.1 ht)
      linarith only [this, neg_abs_le (stirE' t)]
  have anti : AntitoneOn (fun t => stirE t + G t) (Set.Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun t ht => (dA t ht).continuousAt.continuousWithinAt) ?_ ?_ <;> rw [interior_Ioi]
    · exact fun t ht => (dA t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(dA t ht).deriv]
      have := abs_stirE'_le (Set.mem_Ioi.1 ht)
      linarith only [this, le_abs_self (stirE' t)]
  have hGn : Tendsto (fun n : ℕ => G ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have := (tendsto_inv_succ.pow 7).const_mul (stirD / 7)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this
    refine this.congr' (Eventually.of_forall fun n => ?_)
    simp only [hG]
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have ev : ∀ᶠ n : ℕ in atTop, y ≤ (n : ℝ) + 1 := by
    obtain ⟨N, hN⟩ := exists_nat_ge y
    filter_upwards [eventually_ge_atTop N] with n hn
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith only [hN, this]
  have up : stirE y - G y ≤ 0 := by
    have := tendsto_stirE_nat.sub hGn
    rw [sub_zero] at this
    refine ge_of_tendsto this ?_
    filter_upwards [ev] with n hn
    exact mono (Set.mem_Ioi.2 hy) (Set.mem_Ioi.2 (by positivity)) hn
  have lo : 0 ≤ stirE y + G y := by
    have := tendsto_stirE_nat.add hGn
    rw [add_zero] at this
    refine le_of_tendsto this ?_
    filter_upwards [ev] with n hn
    exact anti (Set.mem_Ioi.2 hy) (Set.mem_Ioi.2 (by positivity)) hn
  rw [abs_le]
  exact ⟨by linarith only [lo], by linarith only [up]⟩

end Mathri.Real
