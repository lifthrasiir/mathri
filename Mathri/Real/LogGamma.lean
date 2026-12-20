/-
The logarithm of the gamma function around a point `c > 0`, for the polynomial kernels of `tgamma`
and `lgamma`:

    log Γ(c + h) = log Γ(c) + ψ(c)·h + Σ_{j<N} (-1)^j ζ(j+2, c)/(j+2)·h^(j+2) + E,
    |E| ≤ r^(N+2)·ζ(N+2, c)/(1 - r/c)        for |h| ≤ r < c

(`abs_logGamma_expand_le`), where `ψ` is FloatLib's digamma function and `ζ(k, c) = Σ 1/(c+m)^k`
the Hurwitz zeta function (`hz`, equal to FloatLib's `zeta` at integers, `hz_eq_zeta`). The proof
is Euler's limit of `log Γ` (Mathlib's `Real.BohrMollerup.tendsto_log_gamma`): each factor
`log(1 + h/(c+m))` is expanded with Mathlib's bound on the logarithm's series, and the linear terms
sum to `ψ(c)·h` (FloatLib's `tendsto_log_sub_harmonic_digamma`).
-/
module

public import FloatLib.Numerics.SpecialFunctions.Digamma
public import FloatLib.Numerics.SpecialFunctions.Zeta
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

namespace Mathri.Real

open Filter Topology Finset

/-- The Hurwitz zeta function at an integer: `ζ(k, c) = Σ 1/(c + m)^k`. -/
noncomputable def hz (k : ℕ) (c : ℝ) : ℝ := ∑' m : ℕ, 1 / (c + m) ^ k

private theorem term_eq_rpow (k : ℕ) {c : ℝ} (hc : 0 < c) (m : ℕ) :
    1 / (c + m) ^ k = ((m : ℝ) + c) ^ (-(k : ℝ)) := by
  have hb : (0 : ℝ) < (m : ℝ) + c := by positivity
  rw [Real.rpow_neg hb.le, Real.rpow_natCast, add_comm, one_div]

theorem summable_hz {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc : 0 < c) :
    Summable fun m : ℕ => 1 / (c + m) ^ k := by
  have hs : (1 : ℝ) < k := by exact_mod_cast hk
  exact (FloatLib.Numerics.summable_zeta hs hc).congr fun m => (term_eq_rpow k hc m).symm

/-- `hz` is FloatLib's Hurwitz zeta function at an integer. -/
theorem hz_eq_zeta (k : ℕ) {c : ℝ} (hc : 0 < c) : hz k c = FloatLib.Numerics.zeta k c := by
  unfold hz FloatLib.Numerics.zeta
  exact tsum_congr fun m => term_eq_rpow k hc m

theorem hz_nonneg (k : ℕ) {c : ℝ} (hc : 0 < c) : 0 ≤ hz k c :=
  tsum_nonneg fun m => by positivity

/-- The partial sums of `hz`. -/
private theorem tendsto_hz {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => ∑ m ∈ range (n + 1), 1 / (c + m) ^ k) atTop (𝓝 (hz k c)) :=
  ((summable_hz hk hc).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)

/-- `log n - Σ_{m ≤ n} 1/(c + m) → ψ(c)`. -/
private theorem tendsto_log_sub_harm {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.log n - ∑ m ∈ range (n + 1), 1 / (c + m)) atTop
      (𝓝 (FloatLib.Numerics.digamma c)) := by
  have h1 := (FloatLib.Numerics.tendsto_log_sub_harmonic_digamma hc).comp (tendsto_add_atTop_nat 1)
  -- log n - log (n + 1 + c) → 0
  have h2 : Tendsto (fun n : ℕ => Real.log n - Real.log (((n + 1 : ℕ) : ℝ) + c)) atTop (𝓝 0) := by
    have hq : Tendsto (fun n : ℕ => ((n : ℝ) + (1 + c)) / n) atTop (𝓝 1) := by
      have : Tendsto (fun n : ℕ => 1 + (1 + c) / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (1 + c))
      rw [add_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
    have hl := (Real.continuousAt_log one_ne_zero).tendsto.comp hq
    rw [Real.log_one] at hl
    have hl' := hl.neg
    rw [neg_zero] at hl'
    refine hl'.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hp : (0 : ℝ) < (n : ℝ) + (1 + c) := by linarith
    simp only [Function.comp_apply]
    rw [Real.log_div hp.ne' hn0.ne']
    push_cast
    ring_nf
  have := h1.add h2
  rw [add_zero] at this
  refine this.congr fun n => ?_
  simp only [Function.comp_apply]
  have hs : ∑ i ∈ range (n + 1), 1 / ((i : ℝ) + c) = ∑ m ∈ range (n + 1), 1 / (c + m) :=
    sum_congr rfl fun i _ => by rw [add_comm]
  rw [hs]
  ring

/-- The remainder of the logarithm's series at `u = h/(c + m)`. -/
private noncomputable def lrem (N : ℕ) (u : ℝ) : ℝ :=
  Real.log (1 + u) - u + ∑ j ∈ range N, (-1) ^ j * u ^ (j + 2) / (j + 2)

private theorem abs_lrem_le (N : ℕ) {u : ℝ} (hu : |u| < 1) :
    |lrem N u| ≤ |u| ^ (N + 2) / (1 - |u|) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -u) (by rwa [abs_neg]) (N + 1)
  rw [abs_neg, sub_neg_eq_add, add_comm 1 u] at h
  have e : (∑ i ∈ range (N + 1), (-u) ^ (i + 1) / (i + 1 : ℝ)) + Real.log (u + 1) =
      lrem N u := by
    unfold lrem
    rw [sum_range_succ', add_comm 1 u]
    have : ∀ j ∈ range N, (-u) ^ (j + 1 + 1) / ((j + 1 : ℕ) + 1 : ℝ) =
        (-1) ^ j * u ^ (j + 2) / (j + 2) := by
      intro j _
      rw [show j + 1 + 1 = j + 2 by ring, neg_pow]
      push_cast
      rw [show (-1 : ℝ) ^ (j + 2) = (-1) ^ j by rw [pow_add]; norm_num]
      ring
    rw [sum_congr rfl this]
    simp only [zero_add, pow_one, Nat.cast_zero]
    ring
  rwa [e] at h

/-- **The expansion of `log Γ` around `c`.** -/
theorem abs_logGamma_expand_le {c h r : ℝ} (hc : 0 < c) (hr : |h| ≤ r) (hrc : r < c) (N : ℕ) :
    |Real.log (Real.Gamma (c + h)) - Real.log (Real.Gamma c) - FloatLib.Numerics.digamma c * h -
        ∑ j ∈ range N, (-1) ^ j * hz (j + 2) c / (j + 2) * h ^ (j + 2)| ≤
      r ^ (N + 2) * hz (N + 2) c / (1 - r / c) := by
  have hr0 : 0 ≤ r := (abs_nonneg h).trans hr
  have hch : 0 < c + h := by have := neg_abs_le h; linarith
  have hrc1 : r / c < 1 := (div_lt_one hc).2 hrc
  have hden : 0 < 1 - r / c := by linarith
  -- u_m = h/(c + m)
  have hcm : ∀ m : ℕ, 0 < c + m := fun m => by positivity
  have hu : ∀ m : ℕ, |h / (c + m)| ≤ r / c := by
    intro m
    rw [abs_div, abs_of_pos (hcm m)]
    have : c ≤ c + m := by have := Nat.cast_nonneg (α := ℝ) m; linarith
    calc |h| / (c + m) ≤ r / (c + m) := div_le_div_of_nonneg_right hr (hcm m).le
      _ ≤ r / c := div_le_div_of_nonneg_left hr0 hc this
  have hu1 : ∀ m : ℕ, |h / (c + m)| < 1 := fun m => (hu m).trans_lt hrc1
  -- the bound on each remainder
  have hR : ∀ m : ℕ, |lrem N (h / (c + m))| ≤ r ^ (N + 2) / (1 - r / c) * (1 / (c + m) ^ (N + 2)) := by
    intro m
    refine (abs_lrem_le N (hu1 m)).trans ?_
    have hpow : |h / (c + m)| ^ (N + 2) ≤ r ^ (N + 2) * (1 / (c + m) ^ (N + 2)) := by
      rw [abs_div, abs_of_pos (hcm m), div_pow, ← div_eq_mul_one_div]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg h) hr _) (by positivity)
    have hd : 1 - r / c ≤ 1 - |h / (c + m)| := by linarith [hu m]
    calc |h / (c + m)| ^ (N + 2) / (1 - |h / (c + m)|)
        ≤ r ^ (N + 2) * (1 / (c + m) ^ (N + 2)) / (1 - r / c) :=
          div_le_div₀ (by positivity) hpow hden hd
      _ = _ := by ring
  set B := r ^ (N + 2) / (1 - r / c) with hB
  have hB0 : 0 ≤ B := by positivity
  -- T n: the sum of the remainders
  set T : ℕ → ℝ := fun n => ∑ m ∈ range (n + 1), lrem N (h / (c + m)) with hT
  have hTb : ∀ n, |T n| ≤ B * hz (N + 2) c := by
    intro n
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun m _ => hR m).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hB0
    exact (summable_hz (by omega) hc).sum_le_tsum _ (fun m _ => by positivity)
  -- T n in terms of Euler's sequence
  have hTe : ∀ n : ℕ, T n = h * (Real.log n - ∑ m ∈ range (n + 1), 1 / (c + m)) +
      ∑ j ∈ range N, (-1) ^ j * h ^ (j + 2) / (j + 2) *
        ∑ m ∈ range (n + 1), 1 / (c + m) ^ (j + 2) -
      (Real.BohrMollerup.logGammaSeq (c + h) n - Real.BohrMollerup.logGammaSeq c n) := by
    intro n
    simp only [hT, lrem, Real.BohrMollerup.logGammaSeq]
    have hlog : ∀ m : ℕ, Real.log (1 + h / (c + m)) = Real.log (c + h + m) - Real.log (c + m) := by
      intro m
      have e1 : 1 + h / (c + m) = (c + h + m) / (c + m) := by field_simp [(hcm m).ne']; ring
      have e2 : 0 < c + h + m := by have := Nat.cast_nonneg (α := ℝ) m; linarith
      rw [e1, Real.log_div e2.ne' (hcm m).ne']
    simp only [hlog, sum_add_distrib, sum_sub_distrib]
    rw [sum_comm (s := range (n + 1)) (t := range N)]
    have e1 : ∀ j ∈ range N, ∑ m ∈ range (n + 1), (-1) ^ j * (h / (c + m)) ^ (j + 2) / (j + 2 : ℝ) =
        (-1) ^ j * h ^ (j + 2) / (j + 2) * ∑ m ∈ range (n + 1), 1 / (c + m) ^ (j + 2) := by
      intro j _
      rw [mul_sum]
      refine sum_congr rfl fun m _ => ?_
      rw [div_pow]; field_simp
    rw [sum_congr rfl e1]
    have e2 : ∑ m ∈ range (n + 1), h / (c + m) = h * ∑ m ∈ range (n + 1), 1 / (c + m) := by
      rw [mul_sum]; exact sum_congr rfl fun m _ => by ring
    rw [e2]
    have e3 : ∀ m : ℕ, Real.log (c + h + m) = Real.log (c + h + (m : ℝ)) := fun _ => rfl
    ring
  -- the limit of T
  have hlim : Tendsto T atTop (𝓝 (h * FloatLib.Numerics.digamma c +
      ∑ j ∈ range N, (-1) ^ j * h ^ (j + 2) / (j + 2) * hz (j + 2) c -
      (Real.log (Real.Gamma (c + h)) - Real.log (Real.Gamma c)))) := by
    have a1 := (tendsto_log_sub_harm hc).const_mul h
    have a2 : Tendsto (fun n : ℕ => ∑ j ∈ range N, (-1) ^ j * h ^ (j + 2) / (j + 2) *
        ∑ m ∈ range (n + 1), 1 / (c + m) ^ (j + 2)) atTop
        (𝓝 (∑ j ∈ range N, (-1) ^ j * h ^ (j + 2) / (j + 2) * hz (j + 2) c)) :=
      tendsto_finsetSum _ fun j _ => (tendsto_hz (by omega) hc).const_mul _
    have a3 := (Real.BohrMollerup.tendsto_log_gamma hch).sub (Real.BohrMollerup.tendsto_log_gamma hc)
    exact ((a1.add a2).sub a3).congr fun n => (hTe n).symm
  have hlb := le_of_tendsto' (hlim.abs) hTb
  calc _ = |h * FloatLib.Numerics.digamma c +
        ∑ j ∈ range N, (-1) ^ j * h ^ (j + 2) / (j + 2) * hz (j + 2) c -
        (Real.log (Real.Gamma (c + h)) - Real.log (Real.Gamma c))| := by
          rw [← abs_neg]; congr 1
          have : ∀ j ∈ range N, (-1) ^ j * hz (j + 2) c / (j + 2) * h ^ (j + 2) =
              (-1) ^ j * h ^ (j + 2) / (j + 2) * hz (j + 2) c := fun j _ => by ring
          rw [sum_congr rfl this]; ring
    _ ≤ B * hz (N + 2) c := hlb
    _ = _ := by rw [hB]; ring

end Mathri.Real
