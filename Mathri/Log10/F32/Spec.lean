/-
`log10` at the positive finite binary32 values (`log10_ok`): at most `46` in magnitude, `0` at `1`
and at least `2^-26` elsewhere, as the shells of the binary32 `log2` programs need it
(`Mathri.Log2.l2ShellR_faithful`).
-/
module

public import Mathri.Log10.Real
public import Mathri.F32.Grid
import Mathri.Log2.F32.Spec

@[expose] public section

namespace Mathri.Log10

open FloatLib.Floats

/-- `log10` of a positive finite binary32 is at most `46` in magnitude. -/
theorem abs_log10_le {x : Binary32} (hx : F32.Fin32 x) (hpos : 0 < F32.val x) :
    |Real.logb 10 (F32.val x)| ≤ 46 := by
  rw [logb10_eq, abs_mul, abs_of_pos lg2_pos]
  have := Mathri.Log2.abs_logb2_le hx hpos
  nlinarith only [this, abs_nonneg (Real.logb 2 (F32.val x)), lg2_pos, lg2_lt]

/-- `log10` at the positive finite binary32 values, as `Mathri.Log2.l2ShellR_faithful` needs it. -/
theorem log10_ok (x : Binary32) (hx : F32.Fin32 x) (hpos : 0 < F32.val x) :
    |Real.logb 10 (F32.val x)| ≤ 150 ∧ (F32.val x = 1 → Real.logb 10 (F32.val x) = 0) ∧
      (F32.val x ≠ 1 → 1 / 2 ^ 26 ≤ |Real.logb 10 (F32.val x)|) := by
  refine ⟨(abs_log10_le hx hpos).trans (by norm_num), fun h => by rw [h, Real.logb_one],
    fun h1 => ?_⟩
  set X := F32.val x with hXd
  have hd := Mathri.Log2.f32_sub_one (F32.onGrid_val hx) h1
  have hℓ2lo : 139 / 100 * 2 ^ (-24 : ℤ) ≤ |Real.logb 2 X| ∨ 1 / 32 ≤ |Real.logb 2 X| := by
    by_cases hn : |X - 1| < 1 / 32
    · left
      have hℓn := Mathri.Real.logb2_near hpos (by linarith [(abs_lt.1 hn).2])
      have := mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 139 / 100); linarith
    · right; exact Mathri.Real.logb2_far hpos (not_lt.1 hn)
  rw [logb10_eq, abs_mul, abs_of_pos lg2_pos]
  have h2 := lg2_gt
  have : (1 / 2 ^ 26 : ℝ) ≤ |Real.logb 2 X| * (30102 / 100000) := by
    rcases hℓ2lo with h | h
    · have : (1 / 2 ^ 26 : ℝ) ≤ 139 / 100 * 2 ^ (-24 : ℤ) * (30102 / 100000) := by norm_num
      nlinarith only [this, h]
    · nlinarith only [h]
  nlinarith only [this, h2, abs_nonneg (Real.logb 2 X)]

end Mathri.Log10
