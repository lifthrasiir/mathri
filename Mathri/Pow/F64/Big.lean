/-
The binary64 powers at `|y| ≥ 2^64`: for a binary64 `a > 0` other than `1`, `|log2 a| > 2^-53`
(`logb_far64`), so `a^y` is at least `2^2048` when `a < 1` exactly when `y < 0`, and below `2^-2048`
otherwise (`pd_big`): `+∞` and `+0` are within an ulp (`close64_inf`, `close64_zero`).
-/
module

public import Mathri.Pow.F64.Core
public import Mathri.F64.Next
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `|log2 a| > 2^-53` for a grid point `a > 0` other than `1`, with its sign. -/
private theorem logb_far64 {a : ℝ} (hg : OnGrid a) (ha : 0 < a) (h1 : a ≠ 1) :
    (1 < a → 1 / 2 ^ 53 < Real.logb 2 a) ∧ (a < 1 → Real.logb 2 a < -(1 / 2 ^ 53)) := by
  have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith only [this]
  have hfar : a ≤ 1 - 1 / 2 ^ 53 ∨ 1 + 1 / 2 ^ 52 ≤ a := by
    by_contra h
    push Not at h
    have := grid_eq_pow (j := 0) hg (by norm_num; linarith only [h.1]) (by norm_num; linarith only [h.2])
    exact h1 (by simpa using this)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hb : 1 + 1 / 2 ^ 52 ≤ a := hfar.resolve_left (by intro h'; linarith only [h, h'])
    have hl := Real.one_sub_inv_le_log_of_pos ha
    have hi : a⁻¹ ≤ (1 + 1 / 2 ^ 52)⁻¹ := inv_anti₀ (by norm_num) hb
    have : (1 : ℝ) / 2 ^ 53 < 1 - (1 + 1 / 2 ^ 52)⁻¹ := by norm_num
    have hlog : 1 / 2 ^ 53 < Real.log a := by linarith only [hl, hi, this]
    rw [Real.logb, lt_div_iff₀ hL0]
    have : (1 : ℝ) / 2 ^ 53 * Real.log 2 < 1 / 2 ^ 53 := by nlinarith only [hL1]
    linarith only [this, hlog]
  · have hb : a ≤ 1 - 1 / 2 ^ 53 := hfar.resolve_right (by intro h'; linarith only [h, h'])
    have hl := Real.log_le_sub_one_of_pos ha
    have hlog : Real.log a ≤ -(1 / 2 ^ 53) := by linarith only [hl, hb]
    rw [Real.logb, div_lt_iff₀ hL0]
    have : -(1 / 2 ^ 53 : ℝ) < -(1 / 2 ^ 53) * Real.log 2 := by nlinarith only [hL1]
    linarith only [this, hlog]

/-- **Far powers**: at `|y| ≥ 2^64`, `a^y ≥ 2^2048` when `a < 1` exactly when `y < 0`, else
`a^y ≤ 2^-2048`. -/
theorem pd_big {a y : ℝ} (hg : OnGrid a) (ha : 0 < a) (h1 : a ≠ 1) (hy : 2 ^ 64 ≤ |y|) :
    ((a < 1 ↔ y < 0) → 2 ^ (2048 : ℝ) ≤ a ^ y) ∧ (¬(a < 1 ↔ y < 0) → a ^ y ≤ 2 ^ (-2048 : ℝ)) := by
  rw [pd_rpow ha]
  obtain ⟨hp, hn⟩ := logb_far64 hg ha h1
  have hy0 : y ≠ 0 := by intro h; rw [h, abs_zero] at hy; norm_num at hy
  -- `|y·L| ≥ 2^11`, with the sign of `y·L`
  have key : 2048 ≤ |y * Real.logb 2 a| := by
    rw [abs_mul]
    have hL : 1 / 2 ^ 53 ≤ |Real.logb 2 a| := by
      rcases lt_or_gt_of_ne h1 with h | h
      · have := hn h; rw [abs_of_neg (by linarith only [this])]; linarith only [this]
      · have := hp h; rw [abs_of_pos (by linarith only [this])]; linarith only [this]
    have := mul_le_mul hy hL (by norm_num) (abs_nonneg y)
    norm_num at this ⊢; linarith only [this]
  have hsgn : (a < 1 ↔ y < 0) ↔ 0 < y * Real.logb 2 a := by
    rcases lt_or_gt_of_ne h1 with h | h
    · have hL := hn h
      constructor
      · intro hh; exact mul_pos_of_neg_of_neg (hh.1 h) (by linarith only [hL])
      · intro hh; refine ⟨fun _ => ?_, fun _ => h⟩
        by_contra hy'; push Not at hy'
        have := mul_nonpos_of_nonneg_of_nonpos hy' (by linarith only [hL] : Real.logb 2 a ≤ 0)
        linarith only [this, hh]
    · have hL := hp h
      constructor
      · intro hh
        have hyp : 0 < y := by
          rcases lt_or_gt_of_ne hy0 with h' | h'
          · exact absurd (hh.2 h') (by linarith only [h])
          · exact h'
        exact mul_pos hyp (by linarith only [hL])
      · intro hh; refine ⟨fun h' => absurd h' (by linarith only [h]), fun h' => ?_⟩
        have := mul_neg_of_neg_of_pos h' (by linarith only [hL])
        linarith only [this, hh]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hp' := hsgn.1 h
    rw [abs_of_pos hp'] at key
    exact Mathri.Real.two_rpow_le key
  · have hn' : y * Real.logb 2 a ≤ 0 := not_lt.1 (fun h' => h (hsgn.2 h'))
    rw [abs_of_nonpos hn'] at key
    exact Mathri.Real.two_rpow_le (by linarith only [key])

set_option maxRecDepth 100000 in
/-- `+∞` beyond `2^1024`. -/
theorem close64_inf {r : ℝ} (h : 2 ^ (1024 : ℝ) ≤ r) :
    Close64 (ofW64 0x7ff0000000000000#64) r 0 := by
  have h0 : 0 < r := lt_of_lt_of_le (Mathri.Real.two_rpow_pos _) h
  refine Or.inr ⟨?_, ?_⟩
  · unfold infOf64; rw [ite_eq_right (not_lt.2 h0.le)]; rfl
  · rw [abs_of_pos h0, zpow_zero, one_mul, max64_def]
    have hu : 0 ≤ ulp r := le_trans (two_zpow_pos _).le (ulp64_ge_min _)
    have h2 : (2 : ℝ) ^ (1024 : ℝ) = 2 ^ 1024 := by norm_cast
    have h3 : (0 : ℝ) < 2 ^ 971 := by positivity
    linarith only [h, hu, h2, h3]

set_option maxRecDepth 100000 in
/-- `+0` below `2^-1074`. -/
theorem close64_zero {r : ℝ} (h0 : 0 < r) (h : r ≤ 2 ^ (-1074 : ℝ)) :
    Close64 (ofW64 0#64) r 0 := by
  have hz : Fin64 (ofW64 0#64) ∧ val (ofW64 0#64) = 0 := zero64_spec
  refine Or.inl ⟨hz.1, ?_⟩
  rw [hz.2, zero_sub, abs_neg, abs_of_pos h0, zpow_zero, one_mul]
  have h2 : (2 : ℝ) ^ (-1074 : ℝ) = 2 ^ (-1074 : ℤ) := by norm_cast
  rw [h2] at h
  exact h.trans (ulp64_ge_min _)

end Mathri.Pow
