/-
The Taylor series of `arctan` at a point `c ≥ 0`, with a geometric bound on its remainder, from
the series of the complex logarithm:

  `arctan(c + u) - arctan c = arg(1 + z) = Im log(1 + z)`,  `z = u·(c + i)/(1 + c²)`,

so the coefficient of `u^n` is `(-1)^(n+1)·Im((c + i)^n)/(n·(1 + c²)^n)` (`atanCoef`), and the
remainder after the powers up to `u^D` is at most `2·|z|^(D+1)`, `|z|² = u²/(1 + c²)`.
-/
module

public import Mathri.Real.Atan
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public section

open _root_.Real

namespace Mathri.Real

/-- The coefficient of `u^n` in `arctan(c + u)`. -/
noncomputable def atanCoef (c : ℝ) (n : ℕ) : ℝ :=
  (-1) ^ (n + 1) * ((c + Complex.I) ^ n).im / (n * (1 + c ^ 2) ^ n)

/-- `arg w = arctan(Im w / Re w)` for `Re w > 0 ≤ Im w`. -/
private theorem arg_eq_arctan {w : ℂ} (hr : 0 < w.re) (hi : 0 ≤ w.im) :
    Complex.arg w = arctan (w.im / w.re) := by
  have hn : 0 < ‖w‖ := norm_pos_iff.2 fun h => by simp [h] at hr
  have hsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hlt : w.im < ‖w‖ := by
    have : w.im ^ 2 < ‖w‖ ^ 2 := by rw [hsq]; nlinarith only [hr]
    exact lt_of_pow_lt_pow_left₀ 2 hn.le this
  rw [Complex.arg_of_re_nonneg hr.le, arcsin_eq_atan_div (div_nonneg hi hn.le)
    ((div_lt_one hn).2 hlt)]
  congr 1
  have h1 : 1 - (w.im / ‖w‖) ^ 2 = (w.re / ‖w‖) ^ 2 := by
    field_simp; linarith only [hsq]
  rw [h1, Real.sqrt_sq (div_nonneg hr.le hn.le)]
  field_simp

/-- **The Taylor series of `arctan`** at `c ≥ 0`, for `0 ≤ u` with `u² ≤ (1 + c²)/4`. -/
theorem arctan_taylor {c u : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) (hρ : u ^ 2 ≤ (1 + c ^ 2) / 4) (D : ℕ) :
    |arctan (c + u) - arctan c - ∑ n ∈ Finset.range (D + 1), atanCoef c n * u ^ n| ≤
      2 * (u ^ 2 / (1 + c ^ 2)) ^ ((D + 1) / 2) := by
  have hs : 0 < 1 + c ^ 2 := by positivity
  set g : ℝ := u / (1 + c ^ 2) with hg
  have hg0 : 0 ≤ g := div_nonneg hu hs.le
  set z : ℂ := (g : ℂ) * (c + Complex.I) with hz
  have hnc : ‖(c : ℂ) + Complex.I‖ = √(1 + c ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; congr 1; simp; ring
  have hnz : ‖z‖ = g * √(1 + c ^ 2) := by
    rw [hz, norm_mul, hnc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hg0]
  have hnz2 : ‖z‖ ^ 2 = u ^ 2 / (1 + c ^ 2) := by
    rw [hnz, mul_pow, Real.sq_sqrt hs.le, hg]; field_simp
  have hz0 := norm_nonneg z
  have hz2 : ‖z‖ ≤ 1 / 2 := by
    have : ‖z‖ ^ 2 ≤ (1 / 2) ^ 2 := by
      rw [hnz2, div_le_iff₀ hs]; nlinarith only [hρ]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) this
  have hz1 : ‖z‖ < 1 := by linarith only [hz2]
  have hsum := Complex.hasSum_taylorSeries_log hz1
  -- the imaginary parts
  have hterm : ∀ n : ℕ, ((-1) ^ (n + 1) * z ^ n / n : ℂ).im = atanCoef c n * u ^ n := by
    intro n
    have e : ((-1) ^ (n + 1) * z ^ n / n : ℂ) =
        (((-1) ^ (n + 1) * g ^ n / n : ℝ) : ℂ) * (c + Complex.I) ^ n := by
      rw [hz, mul_pow]; push_cast; ring
    rw [e, Complex.im_ofReal_mul, atanCoef, hg]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [div_pow]; field_simp
  have hre : (1 + z).re = 1 + g * c := by simp [hz]
  have him : (1 + z).im = g := by simp [hz]
  have hre0 : 0 < (1 + z).re := by rw [hre]; positivity
  have harg : (Complex.log (1 + z)).im = arctan (c + u) - arctan c := by
    rw [Complex.log_im, arg_eq_arctan hre0 (by rw [him]; exact hg0), hre, him,
      arctan_sub_eq (by nlinarith only [hc, hu] : -1 < (c + u) * c)]
    congr 1
    rw [hg]; field_simp; ring
  -- the remainder
  have hb := norm_sub_le_of_geometric_bound_of_hasSum (C := 1) hz1 (fun n => by
    rw [one_mul, norm_div, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Complex.norm_natCast]
      exact div_le_self (pow_nonneg hz0 _) (by exact_mod_cast hn)) hsum (D + 1)
  have him_le := Complex.abs_im_le_norm
    ((∑ x ∈ Finset.range (D + 1), (-1) ^ (x + 1) * z ^ x / x) - Complex.log (1 + z))
  rw [Complex.sub_im, Complex.im_sum, harg] at him_le
  simp only [hterm] at him_le
  rw [show arctan (c + u) - arctan c - ∑ n ∈ Finset.range (D + 1), atanCoef c n * u ^ n
    = -(∑ n ∈ Finset.range (D + 1), atanCoef c n * u ^ n - (arctan (c + u) - arctan c)) by ring,
    abs_neg]
  refine le_trans (him_le.trans hb) ?_
  have h1 : 1 * ‖z‖ ^ (D + 1) / (1 - ‖z‖) ≤ 2 * ‖z‖ ^ (D + 1) := by
    rw [one_mul, div_le_iff₀ (by linarith only [hz2])]
    nlinarith only [pow_nonneg hz0 (D + 1), hz2]
  refine h1.trans ?_
  rw [← hnz2, ← pow_mul]
  have := pow_le_pow_of_le_one hz0 (by linarith only [hz2] : ‖z‖ ≤ 1)
    (show 2 * ((D + 1) / 2) ≤ D + 1 by omega)
  linarith only [this]

end Mathri.Real
