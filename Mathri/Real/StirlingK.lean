/-
Stirling's series of `log Γ` with `K` corrections, for every `K ≥ 1` and every real `y > 0`:

    log Γ(y) = (y - 1/2) log y - y + log(2π)/2 + Σ_{i<K} B_{2i+2}/((2i+2)(2i+1)·y^(2i+1)) + E(y),
    |E(y)| ≤ 4·(2K-1)!/(2π)^(2K) / ((2K-1)·y^(2K-1))                  (`abs_stirEK_le`)

as `Mathri.Real.abs_stirE_le` (`K = 4`), from FloatLib's bound on the digamma function's
asymptotic series to any order (`FloatLib.Numerics.abs_digamma_sub_le`): the derivative of `E`
is within `4·(2K-1)!/(2π)^(2K)/t^(2K)`, so `E - G` rises and `E + G` falls for the bound `G`, and
both tend to `0` along the integers (`Mathri.Real.tendsto_stirE_nat`).
-/
module

public import Mathri.Real.Stirling

@[expose] public section

namespace Mathri.Real

open _root_.Real Filter Topology Finset

/-- The coefficient of `y^-(2i+1)`: `B_{2i+2}/((2i+2)(2i+1))`. -/
noncomputable def stirA (i : ℕ) : ℝ := (bernoulli (2 * i + 2) : ℝ) / ((2 * i + 2) * (2 * i + 1))

/-- The `K` corrections. -/
noncomputable def stirCorrK (K : ℕ) (y : ℝ) : ℝ := ∑ i ∈ range K, stirA i / y ^ (2 * i + 1)

/-- The remainder after `K` corrections. -/
noncomputable def stirEK (K : ℕ) (y : ℝ) : ℝ := Real.log (Real.Gamma y) - stirMain y - stirCorrK K y

/-- The constant of the bound, `4·(2K-1)!/(2π)^(2K)`. -/
noncomputable def stirDK (K : ℕ) : ℝ := 4 * ((2 * K - 1).factorial : ℝ) / (2 * π) ^ (2 * K)

private theorem hasDerivAt_div_pow (a : ℝ) (n : ℕ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun y => a / y ^ (n + 1)) (-(a * (n + 1)) / t ^ (n + 2)) t := by
  have h := ((hasDerivAt_pow (n + 1) t).inv (pow_ne_zero (n + 1) ht)).const_mul a
  have e : (fun y => a / y ^ (n + 1)) = fun y => a * (y ^ (n + 1))⁻¹ := by
    funext y; rw [div_eq_mul_inv]
  rw [e]
  convert h using 1
  push_cast
  field_simp
  ring

/-- The digamma function's series in FloatLib's form, its odd terms dropped. -/
private theorem series_even (c : ℝ) : ∀ K : ℕ,
    ∑ j ∈ range (2 * (K + 1) - 1), (bernoulli (j + 2) : ℝ) / ((j : ℝ) + 2) / c ^ (j + 2) =
      ∑ i ∈ range (K + 1), (bernoulli (2 * i + 2) : ℝ) / (2 * i + 2) / c ^ (2 * i + 2)
  | 0 => by simp
  | K + 1 => by
    have e : 2 * (K + 1 + 1) - 1 = (2 * (K + 1) - 1) + 1 + 1 := by omega
    rw [e, sum_range_succ, sum_range_succ, series_even c K, sum_range_succ (n := K + 1)]
    have h0 : bernoulli (2 * (K + 1) - 1 + 2) = 0 :=
      bernoulli_eq_zero_of_odd ⟨K + 1, by omega⟩ (by omega)
    have h1 : 2 * (K + 1) - 1 + 1 + 2 = 2 * (K + 1) + 2 := by omega
    rw [h0, show 2 * (K + 1) - 1 + 1 = 2 * (K + 1) by omega]
    push_cast
    ring

/-- The derivative of the remainder. -/
noncomputable def stirEK' (K : ℕ) (t : ℝ) : ℝ :=
  FloatLib.Numerics.digamma t - (Real.log t - 1 / (2 * t) -
    ∑ i ∈ range K, (bernoulli (2 * i + 2) : ℝ) / (2 * i + 2) / t ^ (2 * i + 2))

theorem abs_stirEK'_le {K : ℕ} (hK : K ≠ 0) {t : ℝ} (ht : 0 < t) :
    |stirEK' K t| ≤ stirDK K / t ^ (2 * K) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK
  have h := FloatLib.Numerics.abs_digamma_sub_le ht (k := k + 1) (by omega)
  rw [series_even t k] at h
  unfold stirEK' stirDK
  rw [← Nat.succ_eq_add_one] at h
  convert h using 2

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

private theorem hasDerivAt_stirCorrK (K : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (stirCorrK K)
      (-∑ i ∈ range K, (bernoulli (2 * i + 2) : ℝ) / (2 * i + 2) / t ^ (2 * i + 2)) t := by
  have h := HasDerivAt.fun_sum (u := range K) (A := fun i y => stirA i / y ^ (2 * i + 1))
    (A' := fun i => -(stirA i * ((2 * i : ℕ) + 1)) / t ^ (2 * i + 2))
    (fun i _ => hasDerivAt_div_pow (stirA i) (2 * i) ht.ne')
  have e : (fun y => ∑ i ∈ range K, stirA i / y ^ (2 * i + 1)) = stirCorrK K := by
    funext y; rfl
  rw [e] at h
  convert h using 1
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold stirA
  push_cast
  have : (2 * (i : ℝ) + 1) ≠ 0 := by positivity
  have : (2 * (i : ℝ) + 2) ≠ 0 := by positivity
  have : t ≠ 0 := ht.ne'
  field_simp

theorem hasDerivAt_stirEK (K : ℕ) {t : ℝ} (ht : 0 < t) : HasDerivAt (stirEK K) (stirEK' K t) t := by
  have h : HasDerivAt (fun s => Real.log (Real.Gamma s) - stirMain s - stirCorrK K s) _ t :=
    ((hasDerivAt_logGamma ht).sub (hasDerivAt_stirMain ht)).sub (hasDerivAt_stirCorrK K ht)
  exact h.congr_deriv (by unfold stirEK'; ring)

private theorem tendsto_inv_succ :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

private theorem tendsto_div_pow (a : ℝ) (n : ℕ) :
    Tendsto (fun m : ℕ => a / ((m : ℝ) + 1) ^ (n + 1)) atTop (𝓝 0) := by
  have := (tendsto_inv_succ.pow (n + 1)).const_mul a
  simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
    mul_zero] at this
  refine this.congr' (Eventually.of_forall fun m => ?_)
  simp only [inv_pow, div_eq_mul_inv]

private theorem tendsto_stirCorrK (K : ℕ) :
    Tendsto (fun n : ℕ => stirCorrK K ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have h := tendsto_finsetSum (range K) fun i _ => tendsto_div_pow (stirA i) (2 * i)
  simp only [sum_const_zero] at h
  exact h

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

theorem tendsto_stirEK_nat (K : ℕ) : Tendsto (fun n : ℕ => stirEK K ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have h := (tendsto_stirE_nat.add tendsto_stirCorr).sub (tendsto_stirCorrK K)
  simp only [add_zero, sub_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  unfold stirEK stirE
  ring

/-- **Stirling's series with `K` corrections**: `|E(y)| ≤ 4·(2K-1)!/(2π)^(2K)/((2K-1)y^(2K-1))`
for `y > 0`. -/
theorem abs_stirEK_le {K : ℕ} (hK : K ≠ 0) {y : ℝ} (hy : 0 < y) :
    |stirEK K y| ≤ stirDK K / ((2 * K - 1 : ℕ) * y ^ (2 * K - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK
  have e1 : 2 * k.succ - 1 = 2 * k + 1 := by omega
  have e2 : 2 * k.succ = 2 * k + 2 := by omega
  rw [e1]
  set D := stirDK k.succ with hD
  set G : ℝ → ℝ := fun t => (D / ((2 * k + 1 : ℕ) : ℝ)) / t ^ (2 * k + 1) with hG
  have hGd : ∀ t : ℝ, 0 < t → HasDerivAt G (-(D / t ^ (2 * k.succ))) t := fun t ht => by
    have := hasDerivAt_div_pow (D / ((2 * k + 1 : ℕ) : ℝ)) (2 * k) ht.ne'
    rw [e2]
    convert this using 1
    have : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at this ⊢
    field_simp
  have dS : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t => stirEK k.succ t - G t)
      (stirEK' k.succ t - -(D / t ^ (2 * k.succ))) t :=
    fun t ht => (hasDerivAt_stirEK _ ht).sub (hGd t ht)
  have dA : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t => stirEK k.succ t + G t)
      (stirEK' k.succ t + -(D / t ^ (2 * k.succ))) t :=
    fun t ht => (hasDerivAt_stirEK _ ht).add (hGd t ht)
  have mono : MonotoneOn (fun t => stirEK k.succ t - G t) (Set.Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun t ht => (dS t ht).continuousAt.continuousWithinAt) ?_ ?_ <;> rw [interior_Ioi]
    · exact fun t ht => (dS t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(dS t ht).deriv]
      have := abs_stirEK'_le hK (Set.mem_Ioi.1 ht)
      linarith only [this, neg_abs_le (stirEK' k.succ t)]
  have anti : AntitoneOn (fun t => stirEK k.succ t + G t) (Set.Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun t ht => (dA t ht).continuousAt.continuousWithinAt) ?_ ?_ <;> rw [interior_Ioi]
    · exact fun t ht => (dA t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(dA t ht).deriv]
      have := abs_stirEK'_le hK (Set.mem_Ioi.1 ht)
      linarith only [this, le_abs_self (stirEK' k.succ t)]
  have hGn : Tendsto (fun n : ℕ => G ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_div_pow _ (2 * k)
  have ev : ∀ᶠ n : ℕ in atTop, y ≤ (n : ℝ) + 1 := by
    obtain ⟨N, hN⟩ := exists_nat_ge y
    filter_upwards [eventually_ge_atTop N] with n hn
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith only [hN, this]
  have up : stirEK k.succ y - G y ≤ 0 := by
    have := (tendsto_stirEK_nat k.succ).sub hGn
    rw [sub_zero] at this
    refine ge_of_tendsto this ?_
    filter_upwards [ev] with n hn
    exact mono (Set.mem_Ioi.2 hy) (Set.mem_Ioi.2 (by positivity)) hn
  have lo : 0 ≤ stirEK k.succ y + G y := by
    have := (tendsto_stirEK_nat k.succ).add hGn
    rw [add_zero] at this
    refine le_of_tendsto this ?_
    filter_upwards [ev] with n hn
    exact anti (Set.mem_Ioi.2 hy) (Set.mem_Ioi.2 (by positivity)) hn
  have eG : G y = D / (((2 * k + 1 : ℕ) : ℝ) * y ^ (2 * k + 1)) := by
    simp only [hG]; rw [div_div]
  rw [abs_le, ← eG]
  exact ⟨by linarith only [lo], by linarith only [up]⟩

end Mathri.Real
