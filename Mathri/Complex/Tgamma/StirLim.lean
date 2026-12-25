/-
The approximation of `log Γ` and its two properties: the functional equation up to `stirD`
(`stirM_add_one`), and its limit along `z + n + 1` against Euler's sequence (`stirM_lim`), which is
Stirling's formula for `n!`.
-/
module

public import Mathri.Complex.Tgamma.StirStep
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public section

open Filter Topology

namespace Mathri.Complex.Tgamma

/-- The approximation of `log Γ`. -/
noncomputable def stirM (z : ℂ) : ℂ :=
  (z - 1 / 2) * Complex.log z - z + (Real.log (2 * Real.pi) / 2 : ℝ) + stirP z

theorem stirM_add_one {z : ℂ} (hre : 0 < z.re) :
    stirM (z + 1) = stirM z + Complex.log z + stirD z := by
  have hz : z ≠ 0 := by rintro rfl; simp at hre
  have h1 : 0 < (1 + 1 / z).re := by
    rw [Complex.add_re, Complex.one_re, one_div, Complex.inv_re]
    have := div_pos hre (Complex.normSq_pos.2 hz)
    linarith only [this]
  have a1 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))
  have a2 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h1))
  have hl : Complex.log (z + 1) = Complex.log z + Complex.log (1 + 1 / z) := by
    rw [← Complex.log_mul hz (by rintro h; rw [h] at h1; simp at h1)
      ⟨by linarith only [a1.1, a2.1], by linarith only [a1.2, a2.2]⟩]
    congr 1
    field_simp
  unfold stirM stirD
  rw [hl]
  ring

private theorem nat_inv : Tendsto (fun n : ℕ => ((n : ℂ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)

private theorem stirP_lim (z : ℂ) : Tendsto (fun n : ℕ => stirP (z + n)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (z + n)⁻¹) atTop (𝓝 0) := by
    refine tendsto_inv₀_cobounded.comp ?_
    exact (tendsto_const_add_cobounded z).comp (tendsto_norm_atTop_iff_cobounded.1 (by simpa using tendsto_natCast_atTop_atTop (R := ℝ)))
  have hc : Continuous fun w : ℂ => 1 / 12 * w - 1 / 360 * w ^ 3 + 1 / 1260 * w ^ 5 -
      1 / 1680 * w ^ 7 + 1 / 1188 * w ^ 9 - 691 / 360360 * w ^ 11 := by fun_prop
  have := (hc.tendsto 0).comp h
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
    add_zero] at this
  refine this.congr fun n => ?_
  simp only [Function.comp, stirP, inv_pow, mul_inv, div_eq_mul_inv, one_mul]
  ring

/-- `n!` by Stirling's sequence. -/
private theorem fact_eq {n : ℕ} (hn : n ≠ 0) : ((n.factorial : ℕ) : ℂ) =
    (Stirling.stirlingSeq n / √Real.pi : ℝ) * Complex.exp ((Real.log (2 * Real.pi) / 2 : ℝ) +
      1 / 2 * Complex.log n + n * Complex.log n - n) := by
  have hp : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have h : (n.factorial : ℝ) = Stirling.stirlingSeq n / √Real.pi *
      Real.exp (Real.log (2 * Real.pi) / 2 + 1 / 2 * Real.log n + n * Real.log n - n) := by
    have e1 : Real.exp (Real.log (2 * Real.pi) / 2 + 1 / 2 * Real.log n + n * Real.log n - n) =
        √Real.pi * (√(2 * n) * (n / Real.exp 1) ^ n) := by
      rw [← mul_assoc, ← Real.sqrt_mul Real.pi_pos.le, Real.sqrt_eq_rpow,
        Real.rpow_def_of_pos (by positivity), div_pow, ← Real.exp_nat_mul,
        show (n : ℝ) ^ n = Real.exp (n * Real.log n) by rw [Real.exp_nat_mul, Real.exp_log hp],
        ← Real.exp_sub, ← Real.exp_add, show Real.pi * (2 * n) = 2 * Real.pi * n by ring,
        Real.log_mul (by positivity) hp.ne']
      congr 1; ring
    rw [e1, Stirling.stirlingSeq]
    have : √Real.pi ≠ 0 := by positivity
    have : √(2 * (n : ℝ)) ≠ 0 := by positivity
    have : ((n : ℝ) / Real.exp 1) ^ n ≠ 0 := by positivity
    field_simp
  have h' := congrArg (fun x : ℝ => (x : ℂ)) h
  rw [Complex.ofReal_natCast, Complex.ofReal_mul, Complex.ofReal_exp] at h'
  rw [h']
  congr 2
  push_cast
  rfl

/-- **The limit.** -/
theorem stirM_lim {z : ℂ} (hre : 0 < z.re) : Tendsto (fun n : ℕ =>
    (n : ℂ) ^ z * n.factorial * Complex.exp (-stirM (z + 1 + n))) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℂ) * Complex.log (1 + (z + 1) / n)) atTop (𝓝 (z + 1)) :=
    Complex.tendsto_nat_mul_log_one_add_of_tendsto (g := fun n => (z + 1) / n) (by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with n hn
      field_simp)
  have h2 : Tendsto (fun n : ℕ => Complex.log (1 + (z + 1) / n)) atTop (𝓝 0) := by
    have := h1.mul nat_inv
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    field_simp
  have h3 := (((h2.const_mul (-(z + 1 / 2))).sub h1).add_const (z + 1)).sub (stirP_lim (z + 1))
  rw [show -(z + 1 / 2) * 0 - (z + 1) + (z + 1) - 0 = 0 by ring] at h3
  have h4 := (Complex.continuous_exp.tendsto 0).comp h3
  have h5 : Tendsto (fun n => ((Stirling.stirlingSeq n / √Real.pi : ℝ) : ℂ)) atTop (𝓝 ((1 : ℝ) : ℂ)) := by
    refine (Complex.continuous_ofReal.tendsto 1).comp ?_
    have := Stirling.tendsto_stirlingSeq_sqrt_pi.div_const √Real.pi
    rwa [div_self (by positivity)] at this
  have h6 := h5.mul h4
  rw [Complex.exp_zero, Complex.ofReal_one, one_mul] at h6
  refine h6.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hp : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hne : 1 + (z + 1) / n ≠ 0 := by
    intro h
    have h7 : (n : ℂ) + (z + 1) = 0 := by field_simp at h; rwa [mul_zero] at h
    have h8 := congrArg Complex.re h7
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at h8
    linarith only [h8, hp, hre]
  have hl : Complex.log (z + 1 + n) = Complex.log n + Complex.log (1 + (z + 1) / n) := by
    have := Complex.log_ofReal_mul hp hne
    rw [Complex.ofReal_natCast, Complex.ofReal_log hp.le, Complex.ofReal_natCast] at this
    rw [← this]
    congr 1
    field_simp
    ring
  rw [fact_eq hn, Complex.cpow_def_of_ne_zero hn', mul_left_comm, mul_assoc, ← Complex.exp_add,
    ← Complex.exp_add]
  simp only [Function.comp]
  congr 2
  unfold stirM
  rw [hl]
  ring

end Mathri.Complex.Tgamma
