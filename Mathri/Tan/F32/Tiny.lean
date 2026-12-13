/-
Tiny inputs of the binary32 `tan`: for a binary32 `x` with `0 < |x| < 2^-12`, `tan x` rounds to `x`
itself. `|tan x| ≥ |x|`, so `RN(tan x)` stays in the binade of `x`, and `|tan x - x| ≤ (7/20)·|x|³`
is below half its spacing there.
-/
module

public import Mathri.Tan.F64.Fn
public import Mathri.Sin.F32.CR.Tiny

@[expose] public section

namespace Mathri.Tan

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange

/-- The positive case. -/
private theorem roundAt_tan_tiny_pos {x : ℝ} (hg : OnGrid x) (hx0 : 0 < x) (hx : x < 1 / 4096) :
    Model.roundAt fmt (Real.tan x) = x := by
  have hax : |x| = x := abs_of_pos hx0
  obtain ⟨E, hE1, hE2⟩ := exists_binade hx0.ne'
  rw [hax] at hE1 hE2
  obtain ⟨ht, -⟩ := tan_sub_le (x := x) (by rw [hax]; linarith)
  rw [hax] at ht
  have hpi := Real.pi_gt_three
  have hlt : x < Real.tan x := Real.lt_tan hx0 (by linarith)
  -- `RN(tan x) ≥ RN(x) = x ≥ 2^E`
  have hmono := Model.roundAt_mono fmt hlt.le
  rw [roundAt_of_onGrid hg] at hmono
  have hr := round_nearest hg (Real.tan x)
  have hd : |Model.roundAt fmt (Real.tan x) - x| ≤ 2 * (7 / 20 * x ^ 3) := by
    have e : Model.roundAt fmt (Real.tan x) - x =
        (Model.roundAt fmt (Real.tan x) - Real.tan x) + (Real.tan x - x) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_sub_comm x] at hr
    linarith
  have hgE := two_zpow_pos E
  have hE23 : (2 : ℝ) ^ (E - 23) = 2 * (2 ^ E / 2 ^ 24) := by
    rw [zpow_sub₀ (by norm_num)]; norm_num; ring
  have hE1' : (2 : ℝ) ^ (E + 1) = 2 * 2 ^ E := by
    rw [zpow_add_one₀ (by norm_num)]; ring
  have hx2 : x ^ 2 < 1 / 2 ^ 24 := by
    have : x ^ 2 < (1 / 4096) ^ 2 := pow_lt_pow_left₀ hx hx0.le (by norm_num)
    linarith [show ((1 : ℝ) / 4096) ^ 2 = 1 / 2 ^ 24 by norm_num]
  have hsmall : 2 * (7 / 20 * x ^ 3) < 2 ^ (E - 23) := by
    rw [hE1'] at hE2
    have : x * x ^ 2 < (2 * 2 ^ E) * (1 / 2 ^ 24) :=
      mul_lt_mul'' hE2 hx2 hx0.le (by positivity)
    rw [hE23]
    have e : x ^ 3 = x * x ^ 2 := by ring
    rw [e]
    have : (2 * (2 : ℝ) ^ E) * (1 / 2 ^ 24) = 2 * (2 ^ E / 2 ^ 24) := by ring
    nlinarith
  refine F32.grid_eq_of_close (onGrid_roundAt _) hg E ?_ (by rw [hax]; exact hE1) (by linarith)
  rw [abs_of_nonneg (by linarith)]; linarith

/-- `roundAt (tan x) = x` for a binary32 grid point `0 < |x| < 2^-12`. -/
theorem roundAt_tan_tiny32 {x : ℝ} (hg : OnGrid x) (hx0 : x ≠ 0) (hx : |x| < 1 / 4096) :
    Model.roundAt fmt (Real.tan x) = x := by
  rcases lt_or_gt_of_ne hx0 with h | h
  · have hn := roundAt_tan_tiny_pos (onGrid_neg hg) (by linarith) (by rw [abs_of_neg h] at hx; exact hx)
    rw [Real.tan_neg, Model.roundAt_neg_nearest] at hn
    linarith
  · exact roundAt_tan_tiny_pos hg h (by rwa [abs_of_pos h] at hx)

end Mathri.Tan
