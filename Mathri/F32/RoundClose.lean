/-
The last rounding of a binary32 function computed in binary64: an approximation within
`2^-26·|s| + 2^-152` of `s`, converted to binary32, is within one ulp of `s` (`rnd_close`).
-/
module

public import Mathri.F64.Cvt
import Mathri.F32.EFT
import Mathri.F32.Grid

@[expose] public section

namespace Mathri.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- Within `2^-26·|s| + 2^-152` is within half an ulp. -/
theorem half_ulp_of_close {z s : ℝ} (h : |z - s| ≤ 1 / 2 ^ 26 * |s| + 1 / 2 ^ 152) :
    |z - s| ≤ ulp s / 2 := by
  have h1 := ulp_ge s
  obtain ⟨c, hc, hu, -, -⟩ := ulp_spec s
  have h2 : (2 : ℝ) ^ (-149 : ℤ) ≤ ulp s := by
    rw [hu]; exact zpow_le_zpow_right₀ (by norm_num) hc
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num [zpow_neg]] at h1
  rw [show (2 : ℝ) ^ (-149 : ℤ) = 8 * (1 / 2 ^ 152) by norm_num [zpow_neg]] at h2
  have e : (1 : ℝ) / 2 ^ 26 = 1 / 2 ^ 24 / 4 := by norm_num
  rw [e] at h
  have h3 : (0 : ℝ) < 1 / 2 ^ 152 := by positivity
  generalize (1 : ℝ) / 2 ^ 152 = t at *
  linarith only [h, h1, h2, h3]

/-- **The last rounding.** -/
theorem rnd_close {z : Binary64} {s : ℝ} (fz : F64.Fin64 z) (hz : |F64.val z| ≤ 2 ^ (127 : ℤ))
    (h : |F64.val z - s| ≤ 1 / 2 ^ 26 * |s| + 1 / 2 ^ 152) :
    Fin32 (F64.rndF z) ∧ |val (F64.rndF z) - s| ≤ 2 ^ (0 : ℤ) * ulp s := by
  obtain ⟨f, v⟩ := F64.rnd_spec fz hz
  refine ⟨f, ?_⟩
  rw [v, zpow_zero, one_mul]
  exact faithful (half_ulp_of_close h)

/-- **The last rounding**, over the whole range: from `-maxR` to the overflow threshold. -/
theorem rnd_close_max {z : Binary64} {s : ℝ} (fz : F64.Fin64 z)
    (h1 : -(Model.posMaxFinite fmt).toReal ≤ F64.val z)
    (h2 : F64.val z < 340282356779733661637539395458142568448)
    (h : |F64.val z - s| ≤ 1 / 2 ^ 26 * |s| + 1 / 2 ^ 152) :
    Fin32 (F64.rndF z) ∧ |val (F64.rndF z) - s| ≤ 2 ^ (0 : ℤ) * ulp s := by
  have key : Fin32 (F64.rndF z) ∧ val (F64.rndF z) = Model.roundAt fmt (F64.val z) := by
    rcases le_or_gt 0 (F64.val z) with h0 | h0
    · exact F64.rnd_spec_ovf fz h0 h2
    · exact F64.rnd_spec_max fz (by rw [abs_of_neg h0]; linarith only [h1])
  refine ⟨key.1, ?_⟩
  rw [key.2, zpow_zero, one_mul]
  exact faithful (half_ulp_of_close h)

end Mathri.F32
