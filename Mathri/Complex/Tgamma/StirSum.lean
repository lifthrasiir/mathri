/-
The sum of the steps: `∑_{k<n} ‖z + k‖^-14 ≤ 2^-47` for `Re z ≥ 0` and `‖z‖ ≥ 12`, from
`‖z + k‖² ≥ 144 + k²`: 24 terms of `(144 + k²)^-7` and a telescoping bound of the others.
-/
module

public import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section

namespace Mathri.Complex.Tgamma

/-- The terms, over the rationals. -/
private def t (k : ℕ) : ℚ := 1 / (144 + (k : ℚ) ^ 2) ^ 7

private theorem head : ∑ k ∈ Finset.range 24, t k ≤ 11 / 10 / 2 ^ 48 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, t]
  norm_num

private theorem tail (m : ℕ) : ∑ k ∈ Finset.range (24 + m), t k ≤
    11 / 10 / 2 ^ 48 + 1 / 24 ^ 12 * (1 / 23 - 1 / (23 + m)) := by
  induction m with
  | zero => simpa using head
  | succ m ih =>
    rw [← add_assoc, Finset.sum_range_succ]
    have h : t (24 + m) ≤ 1 / 24 ^ 12 * (1 / (23 + m) - 1 / (23 + (m + 1 : ℕ))) := by
      have hm : (0 : ℚ) ≤ m := Nat.cast_nonneg m
      have e : (1 : ℚ) / (23 + m) - 1 / (23 + (m + 1 : ℕ)) = 1 / ((23 + m) * (24 + m)) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_eq_div_iff (by positivity) (by positivity)]
        ring
      rw [e, ← one_div_mul_one_div_rev, mul_comm (1 / (24 + (m : ℚ)) : ℚ), one_div_mul_one_div,
        one_div_mul_one_div]
      unfold t
      refine one_div_le_one_div_of_le (by positivity) ?_
      push_cast
      have h1 : (24 : ℚ) ^ 2 ≤ 144 + (24 + m) ^ 2 := by
        have := mul_nonneg hm hm; linarith only [this, hm]
      have h2 : (23 + m) * (24 + m) ≤ 144 + (24 + (m : ℚ)) ^ 2 := by
        have := mul_nonneg hm hm; linarith only [this, hm]
      calc (24 : ℚ) ^ 12 * ((23 + m) * (24 + m)) ≤ (144 + (24 + (m : ℚ)) ^ 2) ^ 6 * (144 + (24 + (m : ℚ)) ^ 2) := by
            refine mul_le_mul ?_ h2 (by positivity) (by positivity)
            rw [show (24 : ℚ) ^ 12 = (24 ^ 2) ^ 6 by norm_num]
            exact pow_le_pow_left₀ (by norm_num) h1 6
        _ = _ := by ring
    linarith only [ih, h]

private theorem sum_t (n : ℕ) : ∑ k ∈ Finset.range n, t k ≤ 1 / 2 ^ 47 := by
  have h1 : ∑ k ∈ Finset.range n, t k ≤ ∑ k ∈ Finset.range (24 + n), t k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun k _ _ => by unfold t; positivity)
  have h2 : (0 : ℚ) ≤ (23 + (n : ℚ))⁻¹ := by positivity
  have h3 := tail n
  norm_num at h3 ⊢
  linarith only [h1, h2, h3]

theorem norm_add_nat {z : ℂ} (hre : 0 ≤ z.re) (h : 12 ≤ ‖z‖) (k : ℕ) :
    144 + (k : ℝ) ^ 2 ≤ ‖z + k‖ ^ 2 := by
  have h1 : (144 : ℝ) ≤ ‖z‖ ^ 2 := by
    have := mul_le_mul h h (by norm_num) (norm_nonneg z); linarith only [this]
  rw [Complex.sq_norm, Complex.normSq_apply] at h1 ⊢
  simp only [Complex.add_re, Complex.add_im, Complex.natCast_re, Complex.natCast_im]
  have := mul_nonneg hre (Nat.cast_nonneg (α := ℝ) k)
  linarith only [this, h1]

theorem sum_le {z : ℂ} (hre : 0 ≤ z.re) (h : 12 ≤ ‖z‖) (n : ℕ) :
    ∑ k ∈ Finset.range n, (‖z + k‖ ^ 14)⁻¹ ≤ 1 / 2 ^ 47 := by
  have h1 : ((∑ k ∈ Finset.range n, t k : ℚ) : ℝ) ≤ ((1 / 2 ^ 47 : ℚ) : ℝ) := by exact_mod_cast sum_t n
  push_cast at h1
  refine le_trans (Finset.sum_le_sum fun k _ => ?_) h1
  unfold t
  push_cast
  rw [← one_div, show ‖z + k‖ ^ 14 = (‖z + k‖ ^ 2) ^ 7 by ring]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) (norm_add_nat hre h k) 7)

end Mathri.Complex.Tgamma
