/-
The ulp of a binary64 against its value, off the subnormal range.
-/
module

public import Mathri.F64.EFT

@[expose] public section

namespace Mathri.F64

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

end Mathri.F64
