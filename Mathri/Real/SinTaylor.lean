/-
Facts about the real sine used by every kernel: the Lagrange remainder of its Taylor polynomial at
every real point, and a polynomial lower bound on `|sin x| / |x|`.
-/
module

public import FloatLib.Numerics.Enclosure.Trigonometric.SinCosProof

@[expose] public section

namespace Mathri.Real

open Finset

/-- Lagrange remainder for sine at every real `x` (FloatLib has the same lemma, private and
stated for rational arguments). -/
theorem abs_sin_sub_taylor_le (x : ℝ) (n : ℕ) :
    |Real.sin x - ∑ i ∈ range (n + 1), iteratedDeriv i Real.sin 0 * x ^ i / (i.factorial : ℝ)| ≤
      |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  by_cases hx : 0 = x
  · subst x
    simp [zero_pow_eq, ite_div, Finset.sum_ite_eq', Finset.mem_range]
  · have hf := Real.contDiff_sin (n := ⊤)
    obtain ⟨y, _, hy⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hx
      (hf.of_le (by exact_mod_cast le_top)).contDiffOn
    rw [taylor_within_apply] at hy
    have e : ∑ k ∈ range (n + 1), ((k.factorial : ℝ)⁻¹ * (x - 0) ^ k) •
        iteratedDerivWithin k Real.sin (Set.uIcc 0 x) 0 =
        ∑ i ∈ range (n + 1), iteratedDeriv i Real.sin 0 * x ^ i / (i.factorial : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx)
        (hf.of_le (by exact_mod_cast le_top)).contDiffAt Set.left_mem_uIcc]
      simp only [sub_zero, smul_eq_mul]
      ring
    rw [e] at hy
    rw [hy, abs_div, abs_mul, abs_pow, sub_zero,
      abs_of_pos (by positivity : (0 : ℝ) < (n + 1).factorial)]
    have h1 := mul_le_mul_of_nonneg_right (Real.abs_iteratedDeriv_sin_le_one (n + 1) y)
      (pow_nonneg (abs_nonneg x) (n + 1))
    exact div_le_div_of_nonneg_right (by simpa using h1) (by positivity)

/-- `|sin x| ≥ |x| · L(x²)` with `L(t) = 1 - t/6 + t²/120 - t³/5040`, for every real `x`. -/
theorem abs_sin_ge (x : ℝ) :
    |x| * (1 - x ^ 2 / 6 + (x ^ 2) ^ 2 / 120 - (x ^ 2) ^ 3 / 5040) ≤ |Real.sin x| := by
  have key : ∀ y : ℝ, 0 ≤ y →
      y * (1 - y ^ 2 / 6 + (y ^ 2) ^ 2 / 120 - (y ^ 2) ^ 3 / 5040) ≤ Real.sin y := by
    intro y hy
    have h := abs_sin_sub_taylor_le y 6
    have e : ∑ i ∈ range (6 + 1), iteratedDeriv i Real.sin 0 * y ^ i / (i.factorial : ℝ) =
        y - y ^ 3 / 6 + y ^ 5 / 120 := by
      simp only [← FloatLib.Numerics.Enclosure.cast_sinCoefficient]
      simp [Finset.sum_range_succ, FloatLib.Numerics.Enclosure.sinCoefficient, Nat.factorial]
      ring
    rw [e, abs_of_nonneg hy] at h
    have := (abs_le.mp h).1
    norm_num [Nat.factorial] at this
    nlinarith [this]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact (key x hx).trans (le_abs_self _)
  · have := key (-x) (by linarith)
    rw [Real.sin_neg, neg_sq] at this
    rw [abs_of_nonpos hx]
    exact this.trans (neg_le_abs _)

/-- The lower bound `L(t)` on `sin x / x` at `t = x²`. -/
noncomputable abbrev sinL (t : ℝ) : ℝ := 1 - t / 6 + t ^ 2 / 120 - t ^ 3 / 5040

theorem abs_sin_ge' (x : ℝ) : |x| * sinL (x ^ 2) ≤ |Real.sin x| := by
  have := abs_sin_ge x
  unfold sinL; convert this using 2

/-- `|sin x - x| ≤ |x|³/6`. -/
theorem abs_sin_sub_self_le (x : ℝ) : |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
  have h := abs_sin_sub_taylor_le x 2
  have e : ∑ i ∈ range (2 + 1), iteratedDeriv i Real.sin 0 * x ^ i / (i.factorial : ℝ) = x := by
    simp only [← FloatLib.Numerics.Enclosure.cast_sinCoefficient]
    simp [Finset.sum_range_succ, FloatLib.Numerics.Enclosure.sinCoefficient]
  rw [e] at h
  simpa [Nat.factorial] using h

end Mathri.Real
