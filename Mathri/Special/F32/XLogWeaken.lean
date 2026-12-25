/-
How the promises of `Mathri.Special.F32.XLog` weaken: `Close` to a larger `p`, and `Round` to `Close`.
-/
module

public import Mathri.Special.F32.XLog
import Mathri.Promise

@[expose] public section

namespace Mathri.F32.XLog

open Mathri.F32 FloatLib.Floats

private theorem ulp_nonneg (v : ℝ) : 0 ≤ ulp v := by
  obtain ⟨c, -, hc, -⟩ := ulp_spec v
  exact hc ▸ (zpow_pos (by norm_num) c).le

theorem Close.mono {r : Binary32} {s : ℝ} {m n : ℤ} (h : Close r s m) (hmn : m ≤ n) :
    Close r s n := by
  have k : (2 : ℝ) ^ m * ulp s ≤ 2 ^ n * ulp s :=
    mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn) (ulp_nonneg s)
  rcases h with ⟨f, h⟩ | ⟨f, h⟩ | ⟨f, h⟩
  · exact .inl ⟨f, h.trans k⟩
  · exact .inr (.inl ⟨f, by linarith only [h, k]⟩)
  · exact .inr (.inr ⟨f, by linarith only [h, k]⟩)

theorem Round.close {r : Binary32} {s : ℝ} (h : Round r s) {n : ℤ} (hn : 0 ≤ n) : Close r s n := by
  have hm : maxR = 340282346638528859811704183484516925440 := by
    rw [maxR, posMax_eq]; norm_num
  have k : 0 ≤ (2 : ℝ) ^ n * ulp s := mul_nonneg (zpow_pos (by norm_num) n).le (ulp_nonneg s)
  by_cases h1 : |s| < 340282356779733661637539395458142568448
  · exact .inl (close_of_rn (h.1 h1) hn)
  · rcases le_abs.1 (not_lt.1 h1) with h2 | h2
    · exact .inr (.inl ⟨h.2.1 h2, by rw [hm]; linarith only [h2, k]⟩)
    · exact .inr (.inr ⟨h.2.2 (by linarith only [h2]), by rw [hm]; linarith only [h2, k]⟩)

end Mathri.F32.XLog
