/-
`sinc` near `0`, and the errors of a quotient of a rounded numerator by a denominator, on reals.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.Sinc

/-- `|sinc v - 1| ≤ v²/5` for `|v| ≤ 1`. -/
theorem sinc_small {v : ℝ} (h : |v| ≤ 1) : |1 - Real.sinc v| ≤ v ^ 2 / 5 := by
  by_cases h0 : v = 0
  · rw [h0, Real.sinc_zero]; norm_num
  have ha : 0 < |v| := abs_pos.2 h0
  have hb := Real.sin_bound h
  have h3 : |v ^ 3 / 6| = |v| ^ 3 / 6 := by
    rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  have h5 : |v| ^ 5 ≤ |v| ^ 3 := pow_le_pow_of_le_one ha.le h (by norm_num)
  have h1 : |v - Real.sin v| ≤ |v| ^ 3 / 5 := by
    have e : v - Real.sin v = v ^ 3 / 6 - (Real.sin v - (v - v ^ 3 / 6)) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [h3]
    linarith only [hb, h5, pow_pos ha 3]
  rw [Real.sinc_of_ne_zero h0, show 1 - Real.sin v / v = (v - Real.sin v) / v by field_simp,
    abs_div, div_le_iff₀ ha]
  refine h1.trans (le_of_eq ?_)
  rw [← sq_abs]; ring

/-- **A quotient**: a numerator `n` within `α·|s| + β` of `s` over `d`, `|d| ≥ δ`, is within
`α·|s/d| + β/δ` of `s/d`. -/
theorem quot_err {n s d α β δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ |d|) (hβ : 0 ≤ β)
    (h : |n - s| ≤ α * |s| + β) : |n / d - s / d| ≤ α * |s / d| + β / δ := by
  have hd0 : 0 < |d| := hδ.trans_le hd
  rw [← sub_div, abs_div, abs_div]
  calc |n - s| / |d| ≤ (α * |s| + β) / |d| := div_le_div_of_nonneg_right h hd0.le
    _ = α * (|s| / |d|) + β / |d| := by ring
    _ ≤ α * (|s| / |d|) + β / δ := by
        have := div_le_div_of_nonneg_left hβ hδ hd
        linarith only [this]

end Mathri.Special.Sinc
