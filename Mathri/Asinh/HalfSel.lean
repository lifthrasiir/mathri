/-
The choice of `k` in the half-angle kernel (`Mathri.Asinh.HalfReal`) from the words of the format: a
positive number is `2^e·(1 + f)`, `0 ≤ f < 1`, and its word is `e + f` in units of the exponent field.

* `sel_quot`: `k = ⌊(e₁ + f₁) - (e₂ + f₂) + 0.25⌋` leaves the quotient of the two, over `2^k`, in
  `[0.8, 1.75]`;
* `sel_one`: `k = ⌊e + f + 0.375⌋` leaves the number, over `2^k`, in `[0.8125, 1.625]`.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace Mathri.Asinh

theorem sel_quot {f g : ℝ} {e d k : ℤ} (f0 : 0 ≤ f) (f1 : f < 1) (g0 : 0 ≤ g) (g1 : g < 1)
    (h0 : (k : ℝ) ≤ e + f - (d + g) + 1 / 4)
    (h1 : (e : ℝ) + f - (d + g) + 1 / 4 < k + 1) :
    8 / 10 ≤ 2 ^ e * (1 + f) / (2 ^ k * (2 ^ d * (1 + g))) ∧
      2 ^ e * (1 + f) / (2 ^ k * (2 ^ d * (1 + g))) ≤ 175 / 100 := by
  have hg : 0 < 1 + g := by linarith only [g0]
  have hp : ∀ j : ℤ, (0 : ℝ) < 2 ^ j := fun j => zpow_pos (by norm_num) j
  have e1 : (2 : ℝ) ^ e * (1 + f) / (2 ^ k * (2 ^ d * (1 + g))) = 2 ^ (e - d - k) * ((1 + f) / (1 + g)) := by
    rw [zpow_sub₀ (by norm_num), zpow_sub₀ (by norm_num)]
    have := (hp d).ne'; have := (hp k).ne'
    field_simp
  rw [e1]
  obtain ⟨j, hj⟩ : ∃ j : ℤ, j = e - d - k := ⟨_, rfl⟩
  have hjr : (j : ℝ) = e - d - k := by rw [hj]; push_cast; ring
  have j1 : -2 < j := by
    have : (-2 : ℝ) < j := by linarith only [hjr, h1, h0, f1, g0]
    exact_mod_cast this
  have j2 : j < 2 := by
    have : (j : ℝ) < 2 := by linarith only [hjr, h1, f0, g1]
    exact_mod_cast this
  rw [← hj]
  rw [mul_div_assoc', le_div_iff₀ hg, div_le_iff₀ hg]
  rcases (by omega : j = -1 ∨ j = 0 ∨ j = 1) with h | h | h <;> rw [h] at hjr ⊢ <;> norm_num at hjr ⊢
  · constructor <;> linarith only [hjr, h0, h1, f1, g0, g1, f0]
  · constructor
    · rcases le_total g (1 / 4) with hh | hh <;>
        linarith only [hjr, h0, h1, f0, hh]
    · linarith only [hjr, h0, h1, g0, f0]
  · constructor <;> linarith only [hjr, h0, h1, f0, g0, g1]

theorem sel_one {f : ℝ} {e k : ℤ} (f0 : 0 ≤ f) (f1 : f < 1) (h0 : (k : ℝ) ≤ e + f + 3 / 8)
    (h1 : (e : ℝ) + f + 3 / 8 < k + 1) :
    8125 / 10000 ≤ 2 ^ e * (1 + f) / 2 ^ k ∧ 2 ^ e * (1 + f) / 2 ^ k ≤ 1625 / 1000 := by
  have e1 : (2 : ℝ) ^ e * (1 + f) / 2 ^ k = 2 ^ (e - k) * (1 + f) := by
    rw [zpow_sub₀ (by norm_num)]; ring
  rw [e1]
  obtain ⟨j, hj⟩ : ∃ j : ℤ, j = e - k := ⟨_, rfl⟩
  have hjr : (j : ℝ) = e - k := by rw [hj]; push_cast; ring
  have j1 : -2 < j := by
    have : (-2 : ℝ) < j := by linarith only [hjr, h1, h0, f1]
    exact_mod_cast this
  have j2 : j < 1 := by
    have : (j : ℝ) < 1 := by linarith only [hjr, h1, f0]
    exact_mod_cast this
  rw [← hj]
  rcases (by omega : j = -1 ∨ j = 0) with h | h <;> rw [h] at hjr ⊢ <;> norm_num at hjr ⊢ <;>
    constructor <;> linarith only [hjr, h0, h1, f0, f1]

end Mathri.Asinh
