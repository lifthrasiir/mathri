/-
`Γ` shifted by integers: `Γ(y + n) = Γ(y)·y·(y + 1)⋯(y + n - 1)` away from the poles
(`gamma_shift`), and the masked products of the binary32 `tgamma` kernel: a product over `j < n` of
factors replaced by `1` from `j = k` on is the product over `j < k` (`prod_mask`).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section

namespace Mathri.Real

open Finset

theorem gamma_shift (y : ℝ) : ∀ n : ℕ, (∀ j < n, y + j ≠ 0) →
    Real.Gamma (y + n) = Real.Gamma y * ∏ j ∈ range n, (y + j)
  | 0, _ => by simp
  | n + 1, h => by
    have ih := gamma_shift y n (fun j hj => h j (by omega))
    rw [prod_range_succ, ← mul_assoc, ← ih, show y + ((n + 1 : ℕ) : ℝ) = (y + n) + 1 by push_cast; ring,
      Real.Gamma_add_one (h n (by omega))]
    ring

theorem prod_mask (f : ℕ → ℝ) {k : ℕ} : ∀ n : ℕ, k ≤ n →
    ∏ j ∈ range n, (if j < k then f j else 1) = ∏ j ∈ range k, f j
  | 0, h => by rw [Nat.le_zero.1 h]; simp
  | n + 1, h => by
    rcases Nat.lt_or_ge n k with hn | hn
    · have : k = n + 1 := by omega
      subst this
      rw [prod_range_succ, prod_range_succ, ite_eq_left_iff.2 (fun h => absurd hn h)]
      congr 1
      exact prod_congr rfl fun j hj => ite_eq_left_iff.2 (fun h => absurd (by simp at hj; omega) h)
    · rw [prod_range_succ, ite_eq_right_iff.2 (fun h => absurd h (by omega)), mul_one]; exact prod_mask f n hn

theorem list_prod_range (f : ℕ → ℝ) : ∀ n : ℕ, ((List.range n).map f).prod = ∏ j ∈ range n, f j
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.prod_append, list_prod_range f n, prod_range_succ]
    simp

end Mathri.Real
