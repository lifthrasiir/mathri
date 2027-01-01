/-
A bound of one ulp as one of `2^p` ulp, `p ≥ 0`: a faithful program keeps the promise of every `_pN`.
-/
module

public import Mathri.F64.EFT

@[expose] public section

namespace Mathri.F64

theorem ulp_le_two_pow {p : ℤ} (hp : 0 ≤ p) (v : ℝ) : ulp v ≤ 2 ^ p * ulp v := by
  have h1 : (1 : ℝ) ≤ 2 ^ p := one_le_zpow₀ (by norm_num) hp
  have h0 : 0 ≤ ulp v := le_trans (mul_nonneg (by positivity) (abs_nonneg _)) (ulp_ge _)
  nlinarith only [h1, h0]

end Mathri.F64
