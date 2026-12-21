/-
Doubling a binary64 exactly: `e·2` is `2·e` when `e` is normal and far from the ends of the range
(`mul_two_val`). The bounds of the test of the binary64 `erfc_in`'s small and big paths are the
`erfc_cr`'s, doubled.
-/
module

public import Mathri.Erfc.F64.Fn
import Mathri.F64.Scale
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Erfc

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

theorem two_spec : Fin64 (d64 wTwo) ∧ val (d64 wTwo) = 2 := by
  have := of_decodes (w := wTwo) (q := 2) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- **Doubling is exact** for `2^-1000 ≤ e ≤ 2^1000`. -/
theorem mul_two_val {e : Binary64} (fe : Fin64 e) (h1 : (1 : ℝ) / 2 ^ 1000 ≤ val e)
    (h2 : val e ≤ 2 ^ 1000) : Fin64 (e * d64 wTwo) ∧ val (e * d64 wTwo) = 2 * val e := by
  obtain ⟨f2, v2⟩ := two_spec
  have he0 : 0 < val e := lt_of_lt_of_le (by positivity) h1
  have hp : (2 : ℝ) ^ 1000 * 2 ≤ 2 ^ (1023 : ℤ) := by norm_num
  have fm : Fin64 (e * d64 wTwo) := mul_fin fe f2 (by
    rw [v2, abs_of_pos (by positivity)]; linarith only [h2, hp])
  refine ⟨fm, ?_⟩
  have hr1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val e| := by
    rw [abs_of_pos he0]; exact le_trans (by norm_num) h1
  have hr2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val e * 2 ^ (1 : ℤ)| := by
    rw [abs_of_pos (by positivity)]
    calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 1000 := by norm_num
      _ ≤ val e := h1
      _ ≤ val e * 2 ^ (1 : ℤ) := by rw [zpow_one]; linarith only [he0]
  have hh := roundAt_mul_two_zpow 1 hr1 hr2
  rw [zpow_one] at hh
  rw [mul_val fm, v2, hh, roundAt_of_onGrid (onGrid_val fe)]
  ring

end Mathri.Erfc
