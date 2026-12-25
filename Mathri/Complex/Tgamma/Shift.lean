/-
The formulas of the program of `ctgamma`, exactly, from Stirling's: the shift by 12
(`gamma_shift`), and the reflection in the exponent for `|Im z| ≥ 12` (`gamma_high`).
-/
module

public import Mathri.Complex.Tgamma.Stirling
import Mathri.Complex.Tgamma.Trans
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Complex.Tgamma

/-- `√(2π)·e^-12`. -/
noncomputable def shiftC : ℝ := Real.exp (Real.log (2 * Real.pi) / 2 - 12)

/-- `(w - 1/2)·log(w + 12) - w + stirP(w + 12)`, what the exponent is after `(w + 12)^12` left it. -/
noncomputable def shiftE (w : ℂ) : ℂ := (w - 1 / 2) * Complex.log (w + 12) - w + stirP (w + 12)

private theorem Gamma_add_nat {z : ℂ} (hre : 0 < z.re) (n : ℕ) :
    Complex.Gamma (z + n) = (∏ j ∈ Finset.range n, (z + j)) * Complex.Gamma z := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 : z + n ≠ 0 := by
      intro h'
      have : 0 < (z + n).re := by rw [Complex.add_re, Complex.natCast_re]; positivity
      rw [h'] at this; simp at this
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ h0, ih, Finset.prod_range_succ]
    ring

theorem gamma_shift {w : ℂ} (h : 1 / 2 ≤ w.re) : ∃ r : ℂ, ‖r‖ ≤ 2 ^ (-48 : ℤ) ∧
    Complex.Gamma w * (∏ j ∈ Finset.range 12, (w + j)) =
      (w + 12) ^ 12 * shiftC * Complex.exp (shiftE w + r) := by
  have hv : 12 ≤ (w + 12).re := by
    rw [Complex.add_re, show (12 : ℂ).re = 12 from rfl]; linarith only [h]
  have hn : 12 ≤ ‖w + 12‖ := hv.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have h0 : w + 12 ≠ 0 := by intro h'; rw [h', norm_zero] at hn; linarith only [hn]
  obtain ⟨r, hr, e⟩ := gamma_stirling (z := w + 12) (by linarith only [hv]) hn
  refine ⟨r, hr, ?_⟩
  have := Gamma_add_nat (z := w) (by linarith only [h]) 12
  rw [mul_comm, ← this, show ((12 : ℕ) : ℂ) = 12 by norm_num, e]
  unfold shiftC shiftE
  have hp : (w + 12) ^ 12 = Complex.exp (12 * Complex.log (w + 12)) := by
    rw [show (12 : ℂ) = ((12 : ℕ) : ℂ) by norm_num, Complex.exp_nat_mul,
      show ((12 : ℕ) : ℂ) = 12 by norm_num, Complex.exp_log h0]
  rw [hp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-! ## High in the plane -/

private theorem exp_sum {a b c d e : ℂ} {p : ℝ} (hp : 0 < p) :
    (p : ℂ) * Complex.exp a * Complex.exp b * Complex.exp c * Complex.exp d * Complex.exp e =
      Complex.exp ((Real.log p : ℝ) + a + b + c + d + e) := by
  rw [Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_add,
    ← Complex.ofReal_exp, Real.exp_log hp]

/-- `π/(sin(πz)·e^G)` as one exponential, for `σ·Im z ≥ 12`. -/
private theorem high {z G : ℂ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hy : 12 ≤ σ * z.im) :
    ∃ r : ℂ, ‖r‖ ≤ 1 / 2 ^ 90 ∧ Real.pi / (Complex.sin (Real.pi * z) * Complex.exp G) =
      Complex.exp ((Real.log (2 * Real.pi) - Real.pi * (σ * z.im) : ℝ) +
        (σ * Real.pi * (z.re - 1 / 2) : ℝ) * Complex.I - G + r) := by
  set q := Complex.exp (2 * Real.pi * Complex.I * σ * z) with hq
  have nq : ‖q‖ ≤ 1 / 2 ^ 100 := by
    rw [hq, Complex.norm_exp]
    have e : (2 * Real.pi * Complex.I * σ * z).re = -(2 * Real.pi * (σ * z.im)) := by
      simp [Complex.mul_re, Complex.mul_im]; ring
    rw [e]
    have a : -(2 * Real.pi * (σ * z.im)) ≤ -(100 : ℕ) * Real.log 2 := by
      have := Real.log_two_lt_d9
      have := Real.pi_gt_three
      have := mul_le_mul this.le hy (by norm_num) (by linarith only [this])
      push_cast; linarith only [this, Real.log_two_lt_d9]
    refine (Real.exp_le_exp.2 a).trans (le_of_eq ?_)
    rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div]
  have hl := log_one_small (ξ := -q) (by rw [norm_neg]; exact nq.trans (by norm_num))
  have q1 : 1 + -q ≠ 0 := by
    intro h
    have : ‖q‖ = 1 := by rw [show q = 1 by linear_combination -h, norm_one]
    rw [this] at nq; norm_num at nq
  refine ⟨-Complex.log (1 + -q), ?_, ?_⟩
  · rw [norm_neg]; rw [norm_neg] at hl; exact hl.trans (by norm_num at nq ⊢; linarith only [nq])
  have hs : Complex.sin (Real.pi * z) =
      Complex.I * σ / 2 * Complex.exp (-(Complex.I * σ * Real.pi * z)) * (1 + -q) := by
    have e : Complex.exp (-(Complex.I * σ * Real.pi * z)) * q = Complex.exp (Complex.I * σ * Real.pi * z) := by
      rw [hq, ← Complex.exp_add]; congr 1; ring
    rw [show Complex.I * σ / 2 * Complex.exp (-(Complex.I * σ * Real.pi * z)) * (1 + -q) =
      Complex.I * σ / 2 * (Complex.exp (-(Complex.I * σ * Real.pi * z)) -
        Complex.exp (-(Complex.I * σ * Real.pi * z)) * q) by ring, e, Complex.sin]
    rcases hσ with rfl | rfl
    · push_cast
      rw [show -(↑Real.pi * z) * Complex.I = -(Complex.I * 1 * Real.pi * z) by ring,
        show ↑Real.pi * z * Complex.I = Complex.I * 1 * Real.pi * z by ring]
      ring
    · push_cast
      rw [show -(↑Real.pi * z) * Complex.I = Complex.I * -1 * Real.pi * z by ring,
        show ↑Real.pi * z * Complex.I = -(Complex.I * -1 * Real.pi * z) by ring]
      ring
  have hi : Complex.exp (-(σ * (Real.pi / 2) * Complex.I)) * (Complex.I * σ) = 1 := by
    rcases hσ with rfl | rfl
    · push_cast
      rw [one_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, mul_one,
        inv_mul_cancel₀ Complex.I_ne_zero]
    · push_cast
      rw [neg_one_mul, neg_mul, neg_neg, Complex.exp_pi_div_two_mul_I, mul_neg, mul_neg, mul_one,
        Complex.I_mul_I, neg_neg]
  have hc : ((Real.log (2 * Real.pi) - Real.pi * (σ * z.im) : ℝ) : ℂ) +
      (σ * Real.pi * (z.re - 1 / 2) : ℝ) * Complex.I - G + -Complex.log (1 + -q) =
      (Real.log (2 * Real.pi) : ℝ) + -(σ * (Real.pi / 2) * Complex.I) + Complex.I * σ * Real.pi * z + -G +
        -Complex.log (1 + -q) + 0 := by
    have ez : z = z.re + z.im * Complex.I := (Complex.re_add_im z).symm
    conv_rhs => rw [ez]
    push_cast
    linear_combination (-(σ : ℂ) * Real.pi * z.im) * Complex.I_mul_I
  rw [hc, ← exp_sum (by positivity), Complex.exp_zero, Complex.exp_neg (Complex.log _),
    Complex.exp_log q1, hs]
  have x0 := Complex.exp_ne_zero (Complex.I * σ * Real.pi * z)
  have g0 := Complex.exp_ne_zero G
  have i0 : Complex.I * σ ≠ 0 := by
    intro h; rw [h, mul_zero] at hi; exact zero_ne_one hi
  have hi' : Complex.exp (-(σ * (Real.pi / 2) * Complex.I)) = (Complex.I * σ)⁻¹ :=
    eq_inv_of_mul_eq_one_left hi
  rw [hi', Complex.exp_neg, Complex.exp_neg]
  push_cast
  field_simp

/-- **The reflection for `|Im z| ≥ 12`.** -/
theorem gamma_high {z : ℂ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hy : 12 ≤ σ * z.im) (hx : z.re ≤ 1 / 2) :
    ∃ r : ℂ, ‖r‖ ≤ 2 ^ (-48 : ℤ) + 1 / 2 ^ 90 ∧ Complex.Gamma z =
      Complex.exp ((Real.log (2 * Real.pi) - Real.pi * (σ * z.im) : ℝ) +
        (σ * Real.pi * (z.re - 1 / 2) : ℝ) * Complex.I - ((1 - z - 1 / 2) * Complex.log (1 - z) - (1 - z) +
          ((Real.log (2 * Real.pi) / 2 : ℝ) + stirP (1 - z))) + r) := by
  have hn : 12 ≤ ‖1 - z‖ := by
    have a := Complex.abs_im_le_norm (1 - z)
    rw [Complex.sub_im, Complex.one_im, zero_sub, abs_neg] at a
    refine hy.trans (le_trans ?_ a)
    rcases hσ with rfl | rfl
    · rw [one_mul]; exact le_abs_self _
    · rw [neg_one_mul]; exact neg_le_abs _
  obtain ⟨r, hr, e⟩ := gamma_reflect_stirling hx hn
  obtain ⟨s, hs, e'⟩ := high (G := (1 - z - 1 / 2) * Complex.log (1 - z) - (1 - z) +
    (Real.log (2 * Real.pi) / 2 : ℝ) + stirP (1 - z) + r) hσ hy
  refine ⟨s - r, (norm_sub_le _ _).trans ((add_le_add hs hr).trans (le_of_eq (add_comm _ _))), ?_⟩
  rw [e, e']
  congr 1
  ring

end Mathri.Complex.Tgamma
