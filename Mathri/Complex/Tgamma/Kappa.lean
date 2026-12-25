/-
What `κ = |z|·|log z|` bounds: the modulus of `z` (`norm_le_one`, and `norm_le_half` left of 1/2),
and `|w|·|log w|` for `w = 1 - z` far from 0 (`reflect_le`).
-/
module

public import Mathri.Complex.Tgamma.Err
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Complex.Tgamma

theorem log_norm_le (z : ℂ) : |Real.log ‖z‖| ≤ ‖Complex.log z‖ := by
  rw [← Complex.log_re]; exact Complex.abs_re_le_norm _

theorem norm_le_one {z : ℂ} (hz : z ≠ 0) : ‖z‖ ≤ 1 + ‖z‖ * ‖Complex.log z‖ := by
  have n0 := norm_pos_iff.2 hz
  have h1 := (le_abs_self _).trans (log_norm_le z)
  have h2 := Real.one_sub_inv_le_log_of_pos n0
  have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) n0.le
  rw [mul_sub, mul_inv_cancel₀ n0.ne', mul_one] at h3
  linarith only [h3]

theorem norm_le_half {z : ℂ} (hz : z ≠ 0) (h : z.re ≤ 1 / 2) :
    ‖z‖ ≤ 1 / 2 + 28 / 10 * (‖z‖ * ‖Complex.log z‖) := by
  have n0 := norm_pos_iff.2 hz
  have ht : 5 / 14 ≤ ‖Complex.log z‖ := by
    by_contra hc
    have hc := (not_le.1 hc).le
    have h1 := Complex.norm_exp_sub_one_sub_id_le (hc.trans (by norm_num))
    rw [Complex.exp_log hz] at h1
    have h2 := norm_add_le (z - 1 - Complex.log z) (Complex.log z)
    rw [sub_add_cancel] at h2
    have h3 := mul_le_mul hc hc (norm_nonneg _) (by norm_num)
    rw [← pow_two] at h3
    have h4 := (Complex.abs_re_le_norm (z - 1))
    rw [Complex.sub_re, Complex.one_re] at h4
    linarith only [h, h1, h2, h3, (abs_le.1 h4).1, hc]
  have := mul_le_mul_of_nonneg_left ht n0.le
  linarith only [this]

theorem sub_half_le {w : ℂ} (h : 1 / 2 ≤ w.re) : ‖w - 1 / 2‖ ≤ ‖w‖ := by
  refine norm_le_of_sq (norm_nonneg w) ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  have e1 : (w - 1 / 2).re = w.re - 1 / 2 := by simp
  have e2 : (w - 1 / 2).im = w.im := by simp
  rw [e1, e2]
  linarith only [h]

private theorem log_ge {a : ℝ} (n m : ℕ) (h0 : 0 < a)
    (h : (2.7182818286 : ℝ) ^ n ≤ a ^ m) : (n : ℝ) ≤ m * Real.log a := by
  have h1 := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le n
  rw [← Real.exp_nat_mul, mul_one] at h1
  have := (Real.le_log_iff_exp_le (by positivity)).2 (h1.trans h)
  rwa [Real.log_pow] at this

theorem log_11 {r : ℝ} (h : 11 ≤ r) : 239 / 100 ≤ Real.log r := by
  have := log_ge (a := 11) 239 100 (by norm_num) (by norm_num)
  have := Real.log_le_log (by norm_num) h
  push_cast at *; linarith

theorem log_12 {r : ℝ} (h : 12 ≤ r) : 248 / 100 ≤ Real.log r := by
  have := log_ge (a := 12) 248 100 (by norm_num) (by norm_num)
  have := Real.log_le_log (by norm_num) h
  push_cast at *; linarith

/-- `|w| ≤ |w|·|log w|/2.48` for `|w| ≥ 12`. -/
theorem norm_le_12 {w : ℂ} (h : 12 ≤ ‖w‖) :
    248 / 100 ≤ ‖Complex.log w‖ ∧ 248 / 100 * ‖w‖ ≤ ‖w‖ * ‖Complex.log w‖ := by
  have h1 := (log_12 h).trans ((le_abs_self _).trans (log_norm_le w))
  have := mul_le_mul_of_nonneg_left h1 (norm_nonneg w)
  exact ⟨h1, by linarith only [this]⟩

theorem norm_le_11 {w : ℂ} (h : 11 ≤ ‖w‖) : 239 / 100 * ‖w‖ ≤ ‖w‖ * ‖Complex.log w‖ := by
  have h1 := (log_11 h).trans ((le_abs_self _).trans (log_norm_le w))
  have := mul_le_mul_of_nonneg_left h1 (norm_nonneg w)
  linarith only [this]

/-- Right of the imaginary axis a logarithm has at most the real part and `π/2`. -/
theorem log_le_right {w : ℂ} (h : 0 < w.re) (h1 : 1 ≤ ‖w‖) :
    ‖Complex.log w‖ ≤ Real.log ‖w‖ + 1571 / 1000 := by
  have a := Complex.norm_le_abs_re_add_abs_im (Complex.log w)
  rw [Complex.log_re, Complex.log_im, abs_of_nonneg (Real.log_nonneg h1)] at a
  have b := Complex.abs_arg_lt_pi_div_two_iff.2 (.inl h)
  linarith only [a, b, Real.pi_lt_d4]

theorem reflect_le {z : ℂ} (h : 11 ≤ ‖z‖) (hr : z.re ≤ 1 / 2) :
    ‖1 - z‖ * ‖Complex.log (1 - z)‖ ≤ 19 / 10 * (‖z‖ * ‖Complex.log z‖) := by
  have n0 : 0 < ‖z‖ := by linarith only [h]
  have h1 : ‖1 - z‖ ≤ 12 / 11 * ‖z‖ := by
    have := norm_sub_le 1 z
    rw [norm_one] at this; linarith only [this, h]
  have hge : 1 ≤ ‖1 - z‖ := by
    have := norm_sub_norm_le z 1
    rw [norm_one, norm_sub_rev] at this; linarith only [this, h]
  have h2 := log_le_right (w := 1 - z) (by rw [Complex.sub_re, Complex.one_re]; linarith only [hr]) hge
  have h3 := Real.log_le_log (by linarith only [hge]) h1
  rw [Real.log_mul (by norm_num) n0.ne'] at h3
  have h4 := Real.log_le_sub_one_of_pos (x := 12 / 11) (by norm_num)
  have h5 := log_11 h
  have h6 := (le_abs_self _).trans (log_norm_le z)
  have h7 : ‖Complex.log (1 - z)‖ ≤ 17 / 10 * ‖Complex.log z‖ := by linarith only [h2, h3, h4, h5, h6]
  have := mul_le_mul h1 h7 (norm_nonneg _) (by positivity)
  have p := mul_nonneg n0.le (norm_nonneg (Complex.log z))
  linarith only [this, p]

end Mathri.Complex.Tgamma
