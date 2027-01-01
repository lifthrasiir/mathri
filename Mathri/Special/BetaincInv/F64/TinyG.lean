/-
The numerator for small parameters is 0, above `2^-220`, or `-A₁ p` (`grain`): what its scaled terms leave when they cancel is on a coarse grid.
-/
module

public import Mathri.F64.EFT
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv.F64

open Mathri.F64 FloatLib.Numerics

/-- A double at least `2^k` is a multiple of `2^(k-53)`. -/
theorem grid_ge {x : ℝ} (g : OnGrid x) {k : ℤ} (h : (2 : ℝ) ^ k ≤ |x|) : ∃ n : ℤ, x = n * 2 ^ (k - 53) := by
  obtain ⟨m, e, rfl, hm, -⟩ := g
  have e0 : (0 : ℝ) < 2 ^ e := by positivity
  have m1 : |(m : ℝ)| ≤ 2 ^ (53 : ℤ) := by exact_mod_cast hm.le
  rw [abs_mul, abs_of_pos e0] at h
  have h1 := h.trans (mul_le_mul_of_nonneg_right m1 e0.le)
  rw [← zpow_add₀ (by norm_num)] at h1
  have h2 := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h1
  refine ⟨m * 2 ^ (e - (k - 53)).toNat, ?_⟩
  push_cast
  rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), mul_assoc, ← zpow_add₀ (by norm_num), sub_add_cancel]

/-- A multiple of `2^k` is 0 or at least that. -/
theorem int_ge {x : ℝ} {k : ℤ} (h : ∃ n : ℤ, x = n * 2 ^ k) : x = 0 ∨ (2 : ℝ) ^ k ≤ |x| := by
  obtain ⟨n, rfl⟩ := h
  by_cases z : n = 0
  · left; rw [z, Int.cast_zero, zero_mul]
  · right
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k)]
    have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs z
    exact le_mul_of_one_le_left (by positivity) this

private theorem mul_int {x y : ℝ} {j k : ℤ} (h : ∃ n : ℤ, x = n * 2 ^ j) (h' : ∃ n : ℤ, y = n * 2 ^ k) : ∃ n : ℤ, x * y = n * 2 ^ (j + k) := by
  obtain ⟨n, rfl⟩ := h
  obtain ⟨m, rfl⟩ := h'
  exact ⟨n * m, by rw [zpow_add₀ (by norm_num)]; push_cast; ring⟩

private theorem sub_int {x y : ℝ} {j k l : ℤ} (hj : l ≤ j) (hk : l ≤ k) (h : ∃ n : ℤ, x = n * 2 ^ j) (h' : ∃ n : ℤ, y = n * 2 ^ k) :
    ∃ n : ℤ, x - y = n * 2 ^ l := by
  have up : ∀ {z : ℝ} {i : ℤ}, l ≤ i → (∃ n : ℤ, z = n * 2 ^ i) → ∃ n : ℤ, z = n * 2 ^ l := fun {z i} hi ⟨n, e⟩ => by
    refine ⟨n * 2 ^ (i - l).toNat, ?_⟩
    push_cast
    rw [e, ← zpow_natCast, Int.toNat_of_nonneg (by omega), mul_assoc, ← zpow_add₀ (by norm_num), sub_add_cancel]
  obtain ⟨n, rfl⟩ := up hj h
  obtain ⟨m, rfl⟩ := up hk h'
  exact ⟨n - m, by push_cast; ring⟩

/-- **What is left** of `A₁ - b₁ q - A₁ p`. -/
theorem grain {A b q p : ℝ} (gA : OnGrid A) (gb : OnGrid b) (gq : OnGrid q) (gp : OnGrid p) (A0 : 1 ≤ A) (A2 : A ≤ 2) (b0 : 1 ≤ b) (q0 : 1 / 16 ≤ q)
    (p0 : 0 < p) : A - b * q - A * p = 0 ∧ 1 / 2 ^ 112 ≤ A * p ∨ 1 / 2 ^ 220 ≤ |A - b * q - A * p| ∨ A = b * q := by
  have iA := grid_ge (k := 0) gA (by rw [zpow_zero, abs_of_pos (by linarith only [A0])]; exact A0)
  have ib := grid_ge (k := 0) gb (by rw [zpow_zero, abs_of_pos (by linarith only [b0])]; exact b0)
  have iq := grid_ge (k := -4) gq (by rw [abs_of_pos (by linarith only [q0])]; exact le_trans (by norm_num) q0)
  have iD := sub_int (l := -110) (by norm_num) (by norm_num) iA (mul_int ib iq)
  rcases int_ge iD with d | d
  · exact .inr (.inr (by linarith only [d]))
  have pA : 0 < A * p := mul_pos (by linarith only [A0]) p0
  by_cases c : A * p ≤ 1 / 2 ^ 111
  · right; left
    have h := abs_sub_abs_le_abs_sub (A - b * q) (A * p)
    rw [abs_of_pos pA] at h
    norm_num at d c ⊢
    linarith only [h, d, c]
  · have c' := not_le.1 c
    have p1 : 1 / 2 ^ 112 ≤ p := by
      have := mul_le_mul_of_nonneg_right A2 p0.le
      norm_num at c' ⊢
      linarith only [this, c']
    have ip := grid_ge (k := -112) gp (by rw [abs_of_pos p0]; exact le_trans (by norm_num) p1)
    rcases int_ge (sub_int (l := -220) (by norm_num) (by norm_num) iD (mul_int iA ip)) with e | e
    · exact .inl ⟨e, le_trans (by norm_num) c'.le⟩
    · exact .inr (.inl (le_trans (by norm_num) e))

/-- The error of a sum `b + a` with `b ≥ 1` is 0 or not small unless `a` is. -/
theorem err_ge {b a r e : ℝ} (gb : OnGrid b) (ga : OnGrid a) (gr : OnGrid r) (b0 : 1 ≤ b) (a0 : 1 / 2 ^ 740 ≤ a) (r0 : 1 / 2 ≤ |r|) (h : r + e = b + a) :
    e = 0 ∨ 1 / 2 ^ 793 ≤ |e| := by
  have ib := grid_ge (k := 0) gb (by rw [zpow_zero, abs_of_pos (by linarith only [b0])]; exact b0)
  have ir := grid_ge (k := -1) gr (le_trans (by norm_num) r0)
  have ia := grid_ge (k := -740) ga (by
    rw [abs_of_pos (lt_of_lt_of_le (by positivity) a0), zpow_neg, ← one_div]; exact_mod_cast a0)
  have := int_ge (sub_int (l := -793) (by norm_num) (by norm_num) (sub_int (l := -54) (by norm_num) (by norm_num) ib ir) (by
    obtain ⟨n, hn⟩ := ia; exact ⟨-n, by rw [hn]; push_cast; ring⟩ : ∃ n : ℤ, -a = n * 2 ^ ((-740 : ℤ) - 53)))
  rw [show b - r - -a = e by linarith only [h]] at this
  refine this.imp_right fun h => le_trans ?_ h
  rw [zpow_neg, ← one_div]; exact_mod_cast le_refl _

end Mathri.Special.BetaincInv.F64
