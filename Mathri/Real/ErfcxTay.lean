/-
The Taylor polynomial of `erfcx` at `c` and its remainder.

* `abs_exp_sub_sum_le`: `|e^t - Σ_(k<n) t^k/k!| ≤ |t|^n/n!·e^|t|`.
* `abs_erfcx_sub_taylor`: for `|h| ≤ r < c`, the first `n` Taylor coefficients `erfcxA c j` of
  `erfcx` at `c` give `erfcx (c + h)` within `(1/√π)·r^n/(c - r)^(n+1)`: under the integral
  `erfcx x = 2/√π·∫₀^∞ e^(-s²-2xs) ds` (`Mathri.Real.erfcx_eq_integral`), `e^(-2hs)` is expanded
  to its Taylor polynomial, and the remainder `(2rs)^n/n!·e^(2rs)` integrates against
  `e^(-s²-2cs) ≤ e^(-2cs)` to `(2r)^n/(2(c - r))^(n+1)` (`integral_pow_mul_exp_neg_mul`).
-/
module

public import Mathri.Real.ErfcxInt
import FloatLib.Numerics.SpecialFunctions.ExponentialRemainder

@[expose] public section

open Real MeasureTheory Filter Set FloatLib.Numerics

namespace Mathri.Real

/-! ## The remainder of the exponential series -/

private theorem hasDerivAt_expSum (m : ℕ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ∑ k ∈ Finset.range (m + 1), t ^ k / (k.factorial : ℝ))
      (∑ k ∈ Finset.range m, t ^ k / (k.factorial : ℝ)) t := by
  induction m with
  | zero => simpa using hasDerivAt_const t (1 : ℝ)
  | succ m ih =>
    have h1 : HasDerivAt (fun t : ℝ => t ^ (m + 1) / ((m + 1).factorial : ℝ))
        (t ^ m / (m.factorial : ℝ)) t := by
      have := (hasDerivAt_pow (m + 1) t).div_const ((m + 1).factorial : ℝ)
      convert this using 1
      rw [Nat.factorial_succ]; push_cast
      have : (m.factorial : ℝ) ≠ 0 := by positivity
      field_simp
    have := ih.add h1
    simp only [Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ _ m] at this ⊢
    exact this

private theorem exp_sub_sum_nonneg_le {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    exp t - ∑ k ∈ Finset.range n, t ^ k / (k.factorial : ℝ) ≤ t ^ n / n.factorial * exp t ∧
      0 ≤ exp t - ∑ k ∈ Finset.range n, t ^ k / (k.factorial : ℝ) := by
  rcases n with _ | m
  · simp [(exp_pos t).le]
  -- `φ(t) = 1 - e^(-t)·Σ_(k ≤ m) t^k/k!` has derivative `e^(-t)·t^m/m!`
  set S : ℝ → ℝ := fun t => ∑ k ∈ Finset.range (m + 1), t ^ k / (k.factorial : ℝ) with hS
  have hd : ∀ x, 0 ≤ x → HasDerivAt (fun x => 1 - exp (-x) * S x)
      (exp (-x) * (x ^ m / m.factorial)) x := by
    intro x _
    have he : HasDerivAt (fun x : ℝ => exp (-x)) (-exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    have := (he.mul (hasDerivAt_expSum m x)).const_sub 1
    convert this using 1
    simp only [Finset.sum_range_succ]
    ring
  have hb := nonneg_and_le_of_hasDerivAt (c := 1 / (m.factorial : ℝ)) (m := m)
    (f := fun x => 1 - exp (-x) * S x) (by simp [hS, Finset.sum_range_succ'])
    hd (fun x hx => ⟨by positivity, by
      have : exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h0 : 0 ≤ x ^ m / (m.factorial : ℝ) := by positivity
      calc exp (-x) * (x ^ m / m.factorial) ≤ 1 * (x ^ m / m.factorial) :=
            mul_le_mul_of_nonneg_right this h0
        _ = 1 / m.factorial * x ^ m := by ring⟩) ht
  have hx : exp t - S t = exp t * (1 - exp (-t) * S t) := by
    rw [mul_sub, ← mul_assoc, ← Real.exp_add]; simp
  rw [hx]
  refine ⟨?_, mul_nonneg (exp_pos t).le hb.1⟩
  have e : 1 / (m.factorial : ℝ) * t ^ (m + 1) / (m + 1) = t ^ (m + 1) / (m + 1).factorial := by
    rw [Nat.factorial_succ]; push_cast; field_simp
  rw [e] at hb
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hb.2 (exp_pos t).le

/-- **The remainder of the exponential series.** -/
theorem abs_exp_sub_sum_le (t : ℝ) (n : ℕ) :
    |exp t - ∑ k ∈ Finset.range n, t ^ k / (k.factorial : ℝ)| ≤
      |t| ^ n / n.factorial * exp |t| := by
  rcases le_or_gt 0 t with ht | ht
  · obtain ⟨h1, h2⟩ := exp_sub_sum_nonneg_le ht n
    rw [abs_of_nonneg h2, abs_of_nonneg ht]; exact h1
  · obtain ⟨h1, h2⟩ := exp_neg_sub_sum_bounds n (u := -t) (by linarith)
    simp only [neg_neg] at h1 h2
    have e : |exp t - ∑ k ∈ Finset.range n, t ^ k / (k.factorial : ℝ)| =
        (-1) ^ n * (exp t - ∑ k ∈ Finset.range n, t ^ k / (k.factorial : ℝ)) := by
      rw [← abs_of_nonneg h1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [e, abs_of_neg ht]
    refine h2.trans ?_
    have : 0 ≤ (-t) ^ n / (n.factorial : ℝ) := by
      have : 0 ≤ -t := by linarith
      positivity
    exact le_mul_of_one_le_right this (Real.one_le_exp (by linarith))

/-! ## The remainder of the Taylor polynomial of `erfcx` -/

/-- **The Taylor polynomial of `erfcx` at `c`.** -/
theorem abs_erfcx_sub_taylor {c r h : ℝ} (hcr : 0 < c - r) (hh : |h| ≤ r) (n : ℕ) :
    |erfcx (c + h) - ∑ j ∈ Finset.range n, erfcxA c j * h ^ j| ≤
      1 / √π * (r ^ n / (c - r) ^ (n + 1)) := by
  have hr : 0 ≤ r := (abs_nonneg h).trans hh
  have hc : 0 < c := by linarith
  have hch : 0 < c + h := by linarith [neg_abs_le h]
  have hpi : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  set E : ℝ → ℝ := fun s => exp (-s ^ 2 - 2 * c * s) with hE
  set R : ℝ → ℝ := fun s => exp (-2 * h * s) -
    ∑ j ∈ Finset.range n, (-2 * h * s) ^ j / (j.factorial : ℝ) with hR
  -- the two integrals
  have i1 : IntegrableOn (erfcxW (c + h) 0) (Ioi 0) := integrableOn_erfcxW hch 0
  have i2 : ∀ j ∈ Finset.range n, IntegrableOn
      (fun s => (-2 * h) ^ j / (j.factorial : ℝ) * erfcxW c j s) (Ioi 0) :=
    fun j _ => (integrableOn_erfcxW hc j).const_mul _
  have hsum : ∑ j ∈ Finset.range n, erfcxA c j * h ^ j = 2 / √π *
      ∫ s in Ioi (0 : ℝ), ∑ j ∈ Finset.range n, (-2 * h) ^ j / (j.factorial : ℝ) * erfcxW c j s := by
    rw [integral_finsetSum _ i2, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [integral_const_mul, erfcxA, erfcxI, mul_pow]
    ring
  have hval : erfcx (c + h) = 2 / √π * ∫ s in Ioi (0 : ℝ), erfcxW (c + h) 0 s := by
    rw [erfcx_eq_integral]; simp [erfcxW]
  have hdiff : erfcx (c + h) - ∑ j ∈ Finset.range n, erfcxA c j * h ^ j =
      2 / √π * ∫ s in Ioi (0 : ℝ), E s * R s := by
    rw [hval, hsum, ← mul_sub, ← integral_sub i1 (integrable_finsetSum _ i2)]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
    simp only [hE, hR, erfcxW, pow_zero, one_mul, mul_sub, Finset.mul_sum]
    congr 1
    · rw [← Real.exp_add]; congr 1; ring
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [mul_pow]; ring
  -- the bound on the integrand
  set b := 2 * (c - r) with hb
  have hb0 : 0 < b := by rw [hb]; linarith
  set K := (2 * r) ^ n / (n.factorial : ℝ) with hK
  have hbound : ∀ s ∈ Ioi (0 : ℝ), ‖E s * R s‖ ≤ K * (s ^ n * exp (-(b * s))) := by
    intro s hs
    have hs0 : (0 : ℝ) ≤ s := le_of_lt hs
    have ha := abs_exp_sub_sum_le (-2 * h * s) n
    have habs : |-2 * h * s| ≤ 2 * r * s := by
      rw [abs_mul, abs_mul, abs_of_nonneg hs0]; norm_num
      exact mul_le_mul_of_nonneg_right (by linarith) hs0
    have h2rs : 0 ≤ 2 * r * s := by positivity
    have hR' : |R s| ≤ (2 * r * s) ^ n / n.factorial * exp (2 * r * s) := by
      refine ha.trans ?_
      gcongr
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    calc exp (-s ^ 2 - 2 * c * s) * |R s|
        ≤ exp (-s ^ 2 - 2 * c * s) * ((2 * r * s) ^ n / n.factorial * exp (2 * r * s)) :=
          mul_le_mul_of_nonneg_left hR' (exp_pos _).le
      _ = K * (s ^ n * exp (-s ^ 2 - b * s)) := by
          rw [hK, hb, mul_pow, mul_comm (exp _), ← mul_assoc]
          have : exp (2 * r * s) * exp (-s ^ 2 - 2 * c * s) = exp (-s ^ 2 - 2 * (c - r) * s) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [mul_assoc _ (exp _), this]; ring
      _ ≤ K * (s ^ n * exp (-(b * s))) := by
          gcongr; nlinarith
  have hint := (integrableOn_pow_mul_exp_neg_mul n hb0).const_mul K
  have hle := norm_integral_le_of_norm_le hint (ae_restrict_of_forall_mem measurableSet_Ioi hbound)
  rw [integral_const_mul, integral_pow_mul_exp_neg_mul n hb0] at hle
  rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / √π)]
  rw [Real.norm_eq_abs] at hle
  calc 2 / √π * |∫ s in Ioi (0 : ℝ), E s * R s|
      ≤ 2 / √π * (K * (n.factorial / b ^ (n + 1))) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 1 / √π * (r ^ n / (c - r) ^ (n + 1)) := by
        rw [hK, hb]
        simp only [mul_pow]
        have : (n.factorial : ℝ) ≠ 0 := by positivity
        have : c - r ≠ 0 := hcr.ne'
        field_simp
        ring

end Mathri.Real
