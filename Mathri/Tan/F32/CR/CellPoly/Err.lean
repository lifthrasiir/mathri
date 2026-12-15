/-
The error of the CellPoly `tanf` on reals (docs/cellpoly.md, docs/tanf.md). With `b = πW/2`
(`W` the exact reduced argument, `|W| ≤ 65/128 + 2^-56`, `π|W|/2 ≥ 2^-30`) and `a = πu/2` (`u` the
computed one, within `(3·2^-52 + 2^-68)·|W| + 2^-88` of `W`):

* `tcp_sin_red`, `tcp_cos_red`: `|sin a - sin b| ≤ 7·2^-53·|sin b|`, `|cos a - cos b| ≤ 2^-50·cos b`;
* `tcp_quot`: numerator and denominator within `αn`, `αd` relative give the quotient within
  `(αn + αd)/(1 - αd)` relative;
* `tcp_round`: one more rounding of the quotient.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Tan

open Real

/-- The bound on `|b| = π|W|/2`. -/
theorem tcp_b_le {W : ℝ} (hW : |W| ≤ 65 / 128 + 1 / 2 ^ 56) : π / 2 * |W| ≤ 7979 / 10000 := by
  have hp := pi_lt_d4
  have h0 := abs_nonneg W
  have : π / 2 * |W| ≤ 3.1416 / 2 * (65 / 128 + 1 / 2 ^ 56) := by
    apply mul_le_mul (by linarith only [hp]) hW h0 (by norm_num)
  norm_num at this ⊢; linarith only [this]

/-- `cos b ≥ 0.68` on the range of `b`. -/
theorem tcp_cos_lo {W : ℝ} (hW : |W| ≤ 65 / 128 + 1 / 2 ^ 56) : 68 / 100 ≤ cos (π / 2 * W) := by
  have hb := tcp_b_le hW
  have h := one_sub_sq_div_two_le_cos (x := π / 2 * W)
  have e : (π / 2 * W) ^ 2 = (π / 2 * |W|) ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs]
  have h0 : 0 ≤ π / 2 * |W| := by positivity
  have : (π / 2 * |W|) ^ 2 ≤ (7979 / 10000) ^ 2 := pow_le_pow_left₀ h0 hb 2
  nlinarith

/-- `|sin b| ≥ 0.894·|b|` on the range of `b`. -/
theorem tcp_sin_lo {W : ℝ} (hW : |W| ≤ 65 / 128 + 1 / 2 ^ 56) :
    893 / 1000 * (π / 2 * |W|) ≤ |sin (π / 2 * W)| := by
  have hb := tcp_b_le hW
  set b := π / 2 * |W| with hbd
  have hb0 : 0 ≤ b := by positivity
  have e : |sin (π / 2 * W)| = sin b := by
    have e1 : |π / 2 * W| = b := by rw [abs_mul, abs_of_pos (by positivity)]
    rw [abs_sin_eq_sin_abs_of_abs_le_pi (by rw [e1]; linarith only [hb, pi_gt_three]), e1]
  rw [e]
  rcases hb0.lt_or_eq with hpos | h0
  · have hs := sin_gt_sub_cube hpos
    have : b ^ 3 ≤ b * (7979 / 10000) ^ 2 := by
      have : b ^ 2 ≤ (7979 / 10000) ^ 2 := pow_le_pow_left₀ hb0 hb 2
      have e3 : b ^ 3 = b * b ^ 2 := by ring
      rw [e3]; exact mul_le_mul_of_nonneg_left this hb0
    linarith only [hs, this, hpos]
  · rw [← h0]; simp

/-- **The reduction's error in the sine.** -/
theorem tcp_sin_red {u W : ℝ} (hW : |W| ≤ 65 / 128 + 1 / 2 ^ 56) (hlo : 1 / 2 ^ 30 ≤ π / 2 * |W|)
    (hu : |u - W| ≤ (3 / 2 ^ 52 + 1 / 2 ^ 68) * |W| + 1 / 2 ^ 88) :
    |sin (π / 2 * u) - sin (π / 2 * W)| ≤ 7 / 2 ^ 53 * |sin (π / 2 * W)| := by
  have hs := tcp_sin_lo hW
  have k := abs_sin_sub_sin_le (π / 2 * u) (π / 2 * W)
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < π / 2)] at k
  have k2 : π / 2 * |u - W| ≤ π / 2 * ((3 / 2 ^ 52 + 1 / 2 ^ 68) * |W| + 1 / 2 ^ 88) :=
    mul_le_mul_of_nonneg_left hu (by positivity)
  have e : π / 2 * ((3 / 2 ^ 52 + 1 / 2 ^ 68) * |W| + 1 / 2 ^ 88) =
      (3 / 2 ^ 52 + 1 / 2 ^ 68) * (π / 2 * |W|) + π / 2 * (1 / 2 ^ 88) := by ring
  rw [e] at k2
  have k3 : π / 2 * (1 / 2 ^ 88) ≤ 1 / 2 ^ 57 * (π / 2 * |W|) := by
    have h4 : π / 2 * (1 / 2 ^ 88) ≤ 2 * (1 / 2 ^ 88) := by
      have := pi_lt_four; nlinarith
    have h6 : 1 / 2 ^ 57 * (1 / 2 ^ 30) ≤ 1 / 2 ^ 57 * (π / 2 * |W|) :=
      mul_le_mul_of_nonneg_left hlo (by norm_num)
    have h5 : 2 * (1 / 2 ^ 88 : ℝ) ≤ 1 / 2 ^ 57 * (1 / 2 ^ 30) := by norm_num
    linarith only [h4, h5, h6]
  have k4 : (3 / 2 ^ 52 + 1 / 2 ^ 68 + 1 / 2 ^ 57) * (π / 2 * |W|) ≤
      (3 / 2 ^ 52 + 1 / 2 ^ 68 + 1 / 2 ^ 57) * (1000 / 893 * |sin (π / 2 * W)|) :=
    mul_le_mul_of_nonneg_left (by linarith only [hs]) (by norm_num)
  have k5 : (3 / 2 ^ 52 + 1 / 2 ^ 68 + 1 / 2 ^ 57 : ℝ) * (1000 / 893) ≤ 7 / 2 ^ 53 := by norm_num
  have k7 : (3 / 2 ^ 52 + 1 / 2 ^ 68 + 1 / 2 ^ 57 : ℝ) * (1000 / 893 * |sin (π / 2 * W)|) ≤
      7 / 2 ^ 53 * |sin (π / 2 * W)| := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right k5 (abs_nonneg _)
  linarith only [k, k2, k3, k4, k7]

/-- **The reduction's error in the cosine.** -/
theorem tcp_cos_red {u W : ℝ} (hW : |W| ≤ 65 / 128 + 1 / 2 ^ 56)
    (hu : |u - W| ≤ (3 / 2 ^ 52 + 1 / 2 ^ 68) * |W| + 1 / 2 ^ 88) :
    |cos (π / 2 * u) - cos (π / 2 * W)| ≤ 1 / 2 ^ 50 * cos (π / 2 * W) := by
  have hc := tcp_cos_lo hW
  have hb := tcp_b_le hW
  have k := abs_cos_sub_cos_le (π / 2 * u) (π / 2 * W)
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < π / 2)] at k
  have k2 : π / 2 * |u - W| ≤ π / 2 * ((3 / 2 ^ 52 + 1 / 2 ^ 68) * |W| + 1 / 2 ^ 88) :=
    mul_le_mul_of_nonneg_left hu (by positivity)
  have e : π / 2 * ((3 / 2 ^ 52 + 1 / 2 ^ 68) * |W| + 1 / 2 ^ 88) =
      (3 / 2 ^ 52 + 1 / 2 ^ 68) * (π / 2 * |W|) + π / 2 * (1 / 2 ^ 88) := by ring
  rw [e] at k2
  have k3 : π / 2 * (1 / 2 ^ 88) ≤ 2 * (1 / 2 ^ 88) := by
    have := pi_lt_four; nlinarith
  have k4 : (3 / 2 ^ 52 + 1 / 2 ^ 68) * (π / 2 * |W|) ≤ (3 / 2 ^ 52 + 1 / 2 ^ 68) * (7979 / 10000) :=
    mul_le_mul_of_nonneg_left hb (by norm_num)
  have k5 : (3 / 2 ^ 52 + 1 / 2 ^ 68 : ℝ) * (7979 / 10000) + 2 * (1 / 2 ^ 88) ≤
      1 / 2 ^ 50 * (68 / 100) := by norm_num
  have k6 : 1 / 2 ^ 50 * (68 / 100 : ℝ) ≤ 1 / 2 ^ 50 * cos (π / 2 * W) :=
    mul_le_mul_of_nonneg_left hc (by norm_num)
  linarith only [k, k2, k3, k4, k5, k6]

/-- **The quotient**: `n/d` against `N/D` from the relative errors of `n` and `d`. -/
theorem tcp_quot {n d N D αn αd : ℝ} (hD : D ≠ 0) (hαd : αd < 1) (hαn0 : 0 ≤ αn)
    (hn : |n - N| ≤ αn * |N|) (hd : |d - D| ≤ αd * |D|) :
    |n / d - N / D| ≤ (αn + αd) / (1 - αd) * |N / D| := by
  have hD0 : 0 < |D| := abs_pos.2 hD
  have hd0 : (1 - αd) * |D| ≤ |d| := by
    have := abs_sub_abs_le_abs_sub D d
    rw [abs_sub_comm] at this; nlinarith
  have hαd0 : 0 ≤ αd := by
    by_contra h; push Not at h
    have := abs_nonneg (d - D); nlinarith
  have hdpos : 0 < |d| := lt_of_lt_of_le (mul_pos (by linarith) hD0) hd0
  have hd' : d ≠ 0 := abs_pos.1 hdpos
  have e : n / d - N / D = ((n - N) * D - N * (d - D)) / (d * D) := by
    field_simp; ring
  rw [e, abs_div, abs_mul, abs_div]
  have h1 : |(n - N) * D - N * (d - D)| ≤ αn * |N| * |D| + |N| * (αd * |D|) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hn (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hd (abs_nonneg _))
  rw [div_le_iff₀ (mul_pos hdpos hD0)]
  have h2 : (αn + αd) / (1 - αd) * (|N| / |D|) * ((1 - αd) * |D| * |D|) =
      (αn + αd) * |N| * |D| := by
    field_simp
  have h3 : (αn + αd) / (1 - αd) * (|N| / |D|) * ((1 - αd) * |D| * |D|) ≤
      (αn + αd) / (1 - αd) * (|N| / |D|) * (|d| * |D|) := by
    apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd0 hD0.le)
    apply mul_nonneg (div_nonneg (by linarith) (by linarith)) (div_nonneg (abs_nonneg _) hD0.le)
  nlinarith

/-- **One more rounding**: `y` within `e·|q| + t` of `q`, which is within `k·|T|` of `T`. -/
theorem tcp_round {y q T k e t : ℝ} (he0 : 0 ≤ e) (hq : |q - T| ≤ k * |T|)
    (hy : |y - q| ≤ e * |q| + t) : |y - T| ≤ (k + e * (1 + k)) * |T| + t := by
  have h1 : |q| ≤ (1 + k) * |T| := by
    have := abs_sub_abs_le_abs_sub q T; linarith
  have h2 : e * |q| ≤ e * ((1 + k) * |T|) := mul_le_mul_of_nonneg_left h1 he0
  have := abs_add_le (y - q) (q - T)
  rw [show y - q + (q - T) = y - T by ring] at this
  nlinarith

end Mathri.Tan
