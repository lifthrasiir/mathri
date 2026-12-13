/-
The cosine counterpart of `SinTaylor` and `Mathri.Sin.OddPolyApprox`: the Lagrange remainder of the Taylor
polynomial and the pointwise error of an even kernel `1 - x²/2 + x⁴·Q(x²)`.
-/
module

public import Mathri.Sin.F32.OddPoly
public import Mathri.Real.SinTaylor

@[expose] public section

namespace Mathri.Real

open Finset

/-- Lagrange remainder for cosine at every real `x`. -/
theorem abs_cos_sub_taylor_le (x : ℝ) (n : ℕ) :
    |Real.cos x - ∑ i ∈ range (n + 1), iteratedDeriv i Real.cos 0 * x ^ i / (i.factorial : ℝ)| ≤
      |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  by_cases hx : 0 = x
  · subst x
    rw [Finset.sum_range_succ']
    simp
  · have hf := Real.contDiff_cos (n := ⊤)
    obtain ⟨y, _, hy⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hx
      (hf.of_le (by exact_mod_cast le_top)).contDiffOn
    rw [taylor_within_apply] at hy
    have e : ∑ k ∈ range (n + 1), ((k.factorial : ℝ)⁻¹ * (x - 0) ^ k) •
        iteratedDerivWithin k Real.cos (Set.uIcc 0 x) 0 =
        ∑ i ∈ range (n + 1), iteratedDeriv i Real.cos 0 * x ^ i / (i.factorial : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx)
        (hf.of_le (by exact_mod_cast le_top)).contDiffAt Set.left_mem_uIcc]
      simp only [sub_zero, smul_eq_mul]
      ring
    rw [e] at hy
    rw [hy, abs_div, abs_mul, abs_pow, sub_zero,
      abs_of_pos (by positivity : (0 : ℝ) < (n + 1).factorial)]
    have h1 := mul_le_mul_of_nonneg_right (Real.abs_iteratedDeriv_cos_le_one (n + 1) y)
      (pow_nonneg (abs_nonneg x) (n + 1))
    exact div_le_div_of_nonneg_right (by simpa using h1) (by positivity)

/-- The cosine Taylor polynomial through `x^(2M)`, by its nonzero terms. -/
theorem cos_taylor_even (x : ℝ) (M : ℕ) :
    ∑ i ∈ range (2 * M + 2), iteratedDeriv i Real.cos 0 * x ^ i / (i.factorial : ℝ) =
      ∑ j ∈ range (M + 1), (-1 : ℝ) ^ j / ((2 * j).factorial : ℝ) * x ^ (2 * j) := by
  simp only [← FloatLib.Numerics.Enclosure.cast_cosCoefficient]
  induction M with
  | zero => simp [Finset.sum_range_succ, FloatLib.Numerics.Enclosure.cosCoefficient]
  | succ M ih =>
    rw [show 2 * (M + 1) + 2 = 2 * M + 2 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ _ (M + 1)]
    have h0 : FloatLib.Numerics.Enclosure.cosCoefficient (2 * M + 2) = (-1) ^ (M + 1) := by
      unfold FloatLib.Numerics.Enclosure.cosCoefficient
      rw [ite_eq_left (by omega), show (2 * M + 2) / 2 = M + 1 by omega]
    have h1 : FloatLib.Numerics.Enclosure.cosCoefficient (2 * M + 2 + 1) = 0 := by
      unfold FloatLib.Numerics.Enclosure.cosCoefficient; rw [ite_eq_right (by omega)]
    rw [h0, h1, show 2 * (M + 1) = 2 * M + 2 by ring]
    push_cast
    ring

end Mathri.Real

namespace Mathri.Kernel

open Finset

/-- The even kernel in exact arithmetic: `1 - t/2 + t²·Q(t)` at `t = x²`. -/
noncomputable def evenPolyR (c : ℝ) (cs : List ℝ) (x : ℝ) : ℝ :=
  1 - x ^ 2 / 2 + (x ^ 2) ^ 2 * hornerR (x ^ 2) c cs

/-- The residual: the kernel's `t²·Q(t)` minus the Taylor terms from `t²` on. -/
noncomputable def evenResid (c : ℝ) (cs : List ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  t ^ 2 * hornerR t c cs - ∑ j ∈ range N,
    (-1 : ℝ) ^ (j + 2) / ((2 * (j + 2)).factorial : ℝ) * t ^ (j + 2)

/-- The even kernel's approximation error at each point. -/
theorem evenPoly_approx (c : ℝ) (cs : List ℝ) (N : ℕ) {B : ℝ} (x : ℝ) (hx : |x| ≤ B) :
    |evenPolyR c cs x - Real.cos x| ≤
      |evenResid c cs N (x ^ 2)| + B ^ (2 * N + 4) / ((2 * N + 4).factorial : ℝ) := by
  have hT := Mathri.Real.abs_cos_sub_taylor_le x (2 * (N + 1) + 1)
  rw [show 2 * (N + 1) + 1 + 1 = 2 * (N + 1) + 2 by ring, Mathri.Real.cos_taylor_even] at hT
  have key : evenPolyR c cs x - Real.cos x = evenResid c cs N (x ^ 2) +
      (∑ j ∈ range (N + 1 + 1), (-1 : ℝ) ^ j / ((2 * j).factorial : ℝ) * x ^ (2 * j) -
        Real.cos x) := by
    have hs : ∑ j ∈ range (N + 1 + 1), (-1 : ℝ) ^ j / ((2 * j).factorial : ℝ) * x ^ (2 * j) =
        1 - x ^ 2 / 2 + ∑ j ∈ range N,
          (-1 : ℝ) ^ (j + 2) / ((2 * (j + 2)).factorial : ℝ) * (x ^ 2) ^ (j + 2) := by
      rw [sum_range_succ', sum_range_succ']
      simp only [pow_zero, Nat.factorial, mul_zero, Nat.cast_one, div_one,
        zero_add, mul_one]
      have : ∀ j : ℕ, (-1 : ℝ) ^ (j + 1 + 1) / ((2 * (j + 1 + 1)).factorial : ℝ) *
          x ^ (2 * (j + 1 + 1)) = (-1 : ℝ) ^ (j + 2) / ((2 * (j + 2)).factorial : ℝ) *
          (x ^ 2) ^ (j + 2) := fun j => by rw [← pow_mul]
      simp only [this]
      norm_num
      ring
    rw [hs, evenResid, evenPolyR]
    ring
  have hrem : |x| ^ (2 * (N + 1) + 1 + 1) / ((2 * (N + 1) + 1 + 1).factorial : ℝ) ≤
      B ^ (2 * N + 4) / ((2 * N + 4).factorial : ℝ) := by
    rw [show 2 * (N + 1) + 1 + 1 = 2 * N + 4 by ring]
    gcongr
  rw [key]
  calc |evenResid c cs N (x ^ 2) + _| ≤ |evenResid c cs N (x ^ 2)| + |_ - Real.cos x| :=
        abs_add_le _ _
    _ ≤ _ := by
        rw [abs_sub_comm] at hT
        rw [show 2 * (N + 1) + 1 + 1 = 2 * (N + 1) + 2 by ring] at hrem
        exact add_le_add (le_refl _) (hT.trans hrem)

end Mathri.Kernel
