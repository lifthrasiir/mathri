/-
Shared Layer-1 lemma: the Lagrange remainder of the sine Taylor polynomial at every real point.
-/
import FloatLib.Numerics.Enclosure.Trigonometric.SinCosProof

namespace MathriSpike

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

end MathriSpike
