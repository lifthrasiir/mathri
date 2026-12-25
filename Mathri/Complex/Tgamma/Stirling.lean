/-
Stirling's formula for the complex Gamma function, with six terms of the Bernoulli series and a bound
of the error in the exponent: for `Re z ≥ 1/2` and `‖z‖ ≥ 12`,

    Γ(z) = exp((z - 1/2)·log z - z + log(2π)/2 + stirP z + r),   ‖r‖ ≤ 2^-48.

With `q = Γ/exp(stirM)`, `q(z) = q(z + n)·exp(∑_{k<n} stirD(z + k))`; `q(z + n) → 1` (`StirLim`), and
the sum is at most `2^-48` (`StirStep`, `StirSum`).
-/
module

public import Mathri.Complex.Tgamma.StirStep
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathri.Complex.Tgamma.StirLim
import Mathri.Complex.Tgamma.StirSum

@[expose] public section

open Filter Topology

namespace Mathri.Complex.Tgamma

private theorem re_add {z : ℂ} (hre : 0 < z.re) (n : ℕ) : 0 < (z + n).re := by
  rw [Complex.add_re, Complex.natCast_re]; positivity

/-- `n` steps. -/
private theorem steps {z : ℂ} (hre : 0 < z.re) (n : ℕ) :
    Complex.Gamma z * Complex.exp (-stirM z) =
      Complex.Gamma (z + n) * Complex.exp (-stirM (z + n)) *
        Complex.exp (∑ k ∈ Finset.range n, stirD (z + k)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := re_add hre n
    have h0 : z + n ≠ 0 := by intro h'; rw [h'] at h; simp at h
    rw [ih, Finset.sum_range_succ, Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ h0,
      stirM_add_one h, mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add,
      show -(stirM (z + n) + Complex.log (z + n) + stirD (z + n)) +
        (∑ k ∈ Finset.range n, stirD (z + k) + stirD (z + n)) =
        -stirM (z + n) + ∑ k ∈ Finset.range n, stirD (z + k) - Complex.log (z + n) by ring,
      Complex.exp_sub, Complex.exp_log h0]
    field_simp

private theorem Gamma_add_nat {z : ℂ} (hre : 0 < z.re) (n : ℕ) :
    Complex.Gamma (z + n) = (∏ j ∈ Finset.range n, (z + j)) * Complex.Gamma z := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := re_add hre n
    have h0 : z + n ≠ 0 := by intro h'; rw [h'] at h; simp at h
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ h0, ih, Finset.prod_range_succ]
    ring

private theorem lim {z : ℂ} (hre : 0 < z.re) : Tendsto (fun n : ℕ =>
    Complex.Gamma (z + n) * Complex.exp (-stirM (z + n))) atTop (𝓝 1) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hG := Complex.Gamma_ne_zero_of_re_pos hre
  have h := ((stirM_lim hre).div (Complex.GammaSeq_tendsto_Gamma z) hG).mul_const (Complex.Gamma z)
  rw [one_div_mul_cancel hG] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hP : ∏ j ∈ Finset.range (n + 1), (z + j) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun j _ h' => ?_
    have := re_add hre j
    rw [h'] at this; simp at this
  have h1 : (n : ℂ) ^ z ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.2 hn)]; exact Complex.exp_ne_zero _
  have h2 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  rw [Gamma_add_nat hre, Pi.div_apply, Complex.GammaSeq,
    show z + ((n + 1 : ℕ) : ℂ) = z + 1 + n by push_cast; ring]
  field_simp

private theorem sum_step_le {z : ℂ} (hre : 0 < z.re) (h : 12 ≤ ‖z‖) (n : ℕ) :
    ∑ k ∈ Finset.range n, ‖stirD (z + k)‖ ≤ 2 ^ (-48 : ℤ) := by
  have h1 : ∑ k ∈ Finset.range n, ‖stirD (z + k)‖ ≤
      ∑ k ∈ Finset.range n, 1 / 2 * (‖z + k‖ ^ 14)⁻¹ := by
    refine Finset.sum_le_sum fun k _ => step_le (re_add hre k) ?_
    have := norm_add_nat hre.le h k
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    linarith only [this, sq_nonneg (k : ℝ)]
  rw [← Finset.mul_sum] at h1
  have h2 := sum_le hre.le h n
  norm_num at h1 h2 ⊢
  linarith only [h1, h2]

/-- **Stirling's formula.** -/
theorem gamma_stirling {z : ℂ} (hre : 1 / 2 ≤ z.re) (h : 12 ≤ ‖z‖) :
    ∃ r : ℂ, ‖r‖ ≤ 2 ^ (-48 : ℤ) ∧ Complex.Gamma z =
      Complex.exp ((z - 1 / 2) * Complex.log z - z + (Real.log (2 * Real.pi) / 2 : ℝ) + stirP z + r) := by
  have h0 : 0 < z.re := by linarith only [hre]
  have hs : Summable fun k : ℕ => stirD (z + k) :=
    .of_norm (summable_of_sum_range_le (fun _ => norm_nonneg _) (sum_step_le h0 h))
  have ht := hs.hasSum.tendsto_sum_nat
  refine ⟨∑' k : ℕ, stirD (z + k), le_of_tendsto' ht.norm fun n =>
    (norm_sum_le _ _).trans (sum_step_le h0 h n), ?_⟩
  have h1 := (lim h0).mul ((Complex.continuous_exp.tendsto _).comp ht)
  have h2 := tendsto_nhds_unique (tendsto_const_nhds.congr (steps h0)) h1
  rw [one_mul, Complex.exp_neg, ← div_eq_mul_inv, div_eq_iff (Complex.exp_ne_zero _),
    ← Complex.exp_add] at h2
  rw [h2, add_comm]
  rfl

/-- **The left half plane**, by reflection: Stirling's formula at `1 - z`. Where `sin(πz) = 0`, the
poles, both sides are 0. -/
theorem gamma_reflect_stirling {z : ℂ} (hre : z.re ≤ 1 / 2) (h : 12 ≤ ‖1 - z‖) :
    ∃ r : ℂ, ‖r‖ ≤ 2 ^ (-48 : ℤ) ∧ Complex.Gamma z = Real.pi / (Complex.sin (Real.pi * z) *
      Complex.exp ((1 - z - 1 / 2) * Complex.log (1 - z) - (1 - z) +
        (Real.log (2 * Real.pi) / 2 : ℝ) + stirP (1 - z) + r)) := by
  have h1 : 1 / 2 ≤ (1 - z).re := by
    rw [Complex.sub_re, Complex.one_re]; linarith only [hre]
  obtain ⟨r, hr, e⟩ := gamma_stirling h1 h
  refine ⟨r, hr, ?_⟩
  rw [← e, ← div_div, ← Complex.Gamma_mul_Gamma_one_sub,
    mul_div_cancel_right₀ _ (Complex.Gamma_ne_zero_of_re_pos (by linarith only [h1]))]

end Mathri.Complex.Tgamma
