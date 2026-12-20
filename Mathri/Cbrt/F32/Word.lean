/-
Normal binary64 words around the points of the 25-bit grid (binary32 values and midpoints): a
point is a word with 28 low zero bits (`g25_word`), and the words between two such points are
`ulp` apart (`wordAbs_add`, `wordAbs_next`).

`ulpW a = 2^(E - 1075)`, `E` the exponent field of the magnitude word `a`.
-/
module

public import Mathri.F64.Scale
public import Mathri.F32.Cell

@[expose] public section

namespace Mathri.Cbrt.F32

open Mathri.F64

/-- The `ulp` of the magnitude word `a`. -/
noncomputable def ulpW (a : ℕ) : ℝ := 2 ^ (((a / 2 ^ 52 : ℕ) : ℤ) - 1075)

theorem ulpW_pos (a : ℕ) : 0 < ulpW a := two_zpow_pos _

/-- `wordAbs a < 2^53·ulp`. -/
theorem wordAbs_lt_ulp (a : ℕ) : wordAbs a < 2 ^ 53 * ulpW a := by
  unfold wordAbs ulpW
  have : ((2 ^ 52 + a % 2 ^ 52 : ℕ) : ℝ) < 2 ^ 53 := by
    have : 2 ^ 52 + a % 2 ^ 52 < 2 ^ 53 := by omega
    exact_mod_cast this
  exact mul_lt_mul_of_pos_right this (two_zpow_pos _)

/-- `wordAbs a ≥ 2^52·ulp`. -/
theorem ulp_le_wordAbs (a : ℕ) : 2 ^ 52 * ulpW a ≤ wordAbs a := by
  unfold wordAbs ulpW
  have : (2 : ℝ) ^ 52 ≤ ((2 ^ 52 + a % 2 ^ 52 : ℕ) : ℝ) := by
    push_cast; linarith only [(Nat.cast_nonneg (a % 2 ^ 52) : (0 : ℝ) ≤ _)]
  exact mul_le_mul_of_nonneg_right this (two_zpow_pos _).le

/-- Words within a binade are `ulp` apart. -/
theorem wordAbs_add (a k : ℕ) (h : a % 2 ^ 52 + k < 2 ^ 52) :
    wordAbs (a + k) = wordAbs a + k * ulpW a ∧ ulpW (a + k) = ulpW a := by
  have h1 : (a + k) % 2 ^ 52 = a % 2 ^ 52 + k := by omega
  have h2 : (a + k) / 2 ^ 52 = a / 2 ^ 52 := by omega
  unfold wordAbs ulpW
  rw [h1, h2]
  exact ⟨by push_cast; ring, rfl⟩

/-- The next point of the 25-bit grid, `2^28` words above, even across a binade. -/
theorem wordAbs_next (c : ℕ) :
    wordAbs ((c + 1) * 2 ^ 28) = wordAbs (c * 2 ^ 28) + 2 ^ 28 * ulpW (c * 2 ^ 28) := by
  by_cases hc : c * 2 ^ 28 % 2 ^ 52 + 2 ^ 28 < 2 ^ 52
  · rw [show (c + 1) * 2 ^ 28 = c * 2 ^ 28 + 2 ^ 28 by ring, (wordAbs_add _ _ hc).1]; push_cast; ring
  · have h3 : c * 2 ^ 28 % 2 ^ 52 = 4503599358935040 := by omega
    have h1 : (c + 1) * 2 ^ 28 % 2 ^ 52 = 0 := by clear h3; omega
    have h2 : (c + 1) * 2 ^ 28 / 2 ^ 52 = c * 2 ^ 28 / 2 ^ 52 + 1 := by clear h1 h3; omega
    unfold wordAbs ulpW
    rw [h1, h2, h3]
    generalize c * 2 ^ 28 / 2 ^ 52 = E
    rw [show (((E + 1 : ℕ) : ℤ) - 1075) = (((E : ℕ) : ℤ) - 1075) + 1 by push_cast; ring,
      zpow_add_one₀ (by norm_num)]
    generalize (2 : ℝ) ^ (((E : ℕ) : ℤ) - 1075) = P
    norm_num
    ring

/-- The `ulp` grows with the word. -/
theorem ulpW_mono {a c : ℕ} (h : a ≤ c) : ulpW a ≤ ulpW c := by
  unfold ulpW; exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- One binade down at most: `ulp` halves. -/
theorem ulpW_half {a c : ℕ} (h : c / 2 ^ 52 ≤ a / 2 ^ 52 + 1) : ulpW c ≤ 2 * ulpW a := by
  unfold ulpW
  rw [← zpow_one_add₀ (by norm_num)]
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- **A point of the 25-bit grid** in the normal range is the word with 28 low zero bits. -/
theorem g25_word {c : ℕ} (h : 897 * 2 ^ 24 ≤ c) :
    Mathri.F32.g25 (c - 896 * 2 ^ 24) = wordAbs (c * 2 ^ 28) := by
  unfold Mathri.F32.g25 wordAbs
  rw [ite_eq_right (by omega)]
  have h1 : (c - 896 * 2 ^ 24) % 2 ^ 24 = c % 2 ^ 24 := by omega
  have h2 : (c - 896 * 2 ^ 24) / 2 ^ 24 = c / 2 ^ 24 - 896 := by omega
  have h3 : c * 2 ^ 28 % 2 ^ 52 = c % 2 ^ 24 * 2 ^ 28 := by omega
  have h4 : c * 2 ^ 28 / 2 ^ 52 = c / 2 ^ 24 := by omega
  have h5 : 896 ≤ c / 2 ^ 24 := by omega
  rw [h1, h2, h3, h4]
  have e1 : (((c / 2 ^ 24 - 896 : ℕ) : ℤ) - 151) = (((c / 2 ^ 24 : ℕ) : ℤ) - 1075) + 28 := by omega
  rw [e1, zpow_add₀ (by norm_num)]
  push_cast
  ring

end Mathri.Cbrt.F32
