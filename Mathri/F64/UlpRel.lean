/-
The ulp of a binary64 against its value, and off the subnormal range alone.
-/
module

public import Mathri.F64.EFT

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `ulp v ≤ 2^-52·|v|` from `2^-1000` up. -/
theorem ulp_le_rel_mul {v : ℝ} (h : (2 : ℝ) ^ (-1000 : ℤ) ≤ |v|) : ulp v ≤ 1 / 2 ^ 52 * |v| := by
  have hv0 : 0 < |v| := lt_of_lt_of_le (zpow_pos (by norm_num) _) h
  obtain ⟨n, h1, h2⟩ := exists_mem_Ico_zpow (x := |v|) (y := (2 : ℝ)) hv0 (by norm_num)
  have hn : -1001 ≤ n := by
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (h.trans_lt h2)
    omega
  have := ulp_le_of_lt (abs_pos.1 hv0) (by omega) h2
  refine this.trans ?_
  rw [show n + 1 - 53 = n + (-52) by ring, zpow_add₀ (by norm_num),
    show (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 by norm_num, mul_comm]
  exact mul_le_mul_of_nonneg_left h1 (by norm_num)

/-- `ulp v ≤ 2^-52·|v| + 2^-500` for every `v`. -/
theorem ulp_le_add (v : ℝ) : ulp v ≤ 1 / 2 ^ 52 * |v| + 1 / 2 ^ 500 := by
  have p5 : (0 : ℝ) < 1 / 2 ^ 500 := by positivity
  have h5 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 500 := by
    rw [show (1 : ℝ) / 2 ^ 500 = 2 ^ (-500 : ℤ) by rw [zpow_neg, one_div]; rfl]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  rcases le_total (1 / 2 ^ 500) |v| with h | h
  · linarith only [ulp_le_rel_mul (h5.trans h), p5]
  · have h1 : ulp v ≤ ulp (1 / 2 ^ 500) := Model.ulpAt_mono fmt (by rwa [abs_of_pos p5])
    have h2 := ulp_le_rel_mul (v := 1 / 2 ^ 500) (by rwa [abs_of_pos p5])
    rw [abs_of_pos p5] at h2
    linarith only [h1, h2, p5, abs_nonneg v]

end Mathri.F64
