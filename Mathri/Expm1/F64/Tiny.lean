/-
The two ends of the binary64 `expm1` that need no computation: `RN(e^x - 1) = x` for
`|x| < 2^-54` (`roundAt_expm1_tiny`: `|e^x - 1 - x| ≤ x²`, below half the spacing around `x`), and
`RN(e^x - 1) = -1` from `-t` down, `t = 0x1.2b708872320e2p5 > 54·log 2`
(`roundAt_expm1_lo`: `e^x < 2^-54`).
-/
module

public import Mathri.Expm1.F64.Shell
import Mathri.Sin.F64.CR.Tiny
import Mathri.Real.Exp2
import Mathri.F64.Exact
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Expm1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `roundAt y = x` for a grid point `0 < |x| < 2^-54` and `y` within `x²` of it. -/
private theorem em_roundAt_near {x y : ℝ} (hg : OnGrid x) (hx0 : x ≠ 0) (hx : |x| < 1 / 2 ^ 54)
    (hs : |y - x| ≤ |x| ^ 2) : Model.roundAt fmt y = x := by
  obtain ⟨E, hE1, hE2⟩ := exists_binade hx0
  have hax : 0 < |x| := abs_pos.2 hx0
  have hd : |Model.roundAt fmt y - x| ≤ 2 * |x| ^ 2 := by
    have hr := round_nearest hg y
    have e : Model.roundAt fmt y - x = (Model.roundAt fmt y - y) + (y - x) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_sub_comm x] at hr
    linarith only [hr, hs]
  have hgE : (0 : ℝ) < 2 ^ E := by positivity
  have hE52 : (2 : ℝ) ^ (E - 52) = 2 ^ E / 2 ^ 52 := by rw [zpow_sub₀ (by norm_num)]; norm_num
  have hE1' : (2 : ℝ) ^ (E + 1) = 2 * 2 ^ E := by rw [zpow_add_one₀ (by norm_num)]; ring
  have h2 : |x| ^ 2 = |x| * |x| := by ring
  have hxx : |x| * |x| < |x| * (1 / 2 ^ 54) := mul_lt_mul_of_pos_left hx hax
  rcases eq_or_lt_of_le hE1 with heq | hgt
  · have hsmall : 2 * |x| ^ 2 < 2 ^ (E - 1 - 52) := by
      rw [show E - 1 - 52 = E - 53 by ring, zpow_sub₀ (by norm_num), h2, heq]
      have e : |x| / (2 : ℝ) ^ 53 = 2 * (|x| * (1 / 2 ^ 54)) := by ring
      rw [show ((2 : ℝ) ^ (53 : ℤ)) = (2 : ℝ) ^ (53 : ℕ) by norm_num, e]; linarith only [hxx]
    have hE1m : (2 : ℝ) ^ (E - 1) = 2 ^ E / 2 := by rw [zpow_sub_one₀ (by norm_num)]; ring
    apply Mathri.Sin.grid_eq_of_close64 (onGrid_roundAt _) hg (E - 1)
    · have := abs_sub_abs_le_abs_sub x (Model.roundAt fmt y)
      rw [abs_sub_comm] at this
      have : (2 : ℝ) ^ (E - 1 - 52) ≤ 2 ^ E / 2 := by
        rw [← hE1m]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [hE1m]; linarith
    · rw [hE1m]; linarith
    · linarith
  · have hsmall : 2 * |x| ^ 2 < 2 ^ (E - 52) := by
      rw [hE52, h2]
      rw [hE1'] at hE2
      have : |x| * |x| < (2 * 2 ^ E) * (1 / 2 ^ 54) :=
        mul_lt_mul'' hE2 hx (abs_nonneg _) (by positivity)
      linarith
    apply Mathri.Sin.grid_eq_of_close64 (onGrid_roundAt _) hg E
    · have := abs_sub_abs_le_abs_sub x (Model.roundAt fmt y)
      rw [abs_sub_comm] at this
      have hstep : (2 : ℝ) ^ E + 2 ^ (E - 52) ≤ |x| := by
        obtain ⟨n, hn⟩ := exists_int_of_le hg E hE1
        have hp : (0 : ℝ) < 2 ^ (E - 52) := by positivity
        have hE : (2 : ℝ) ^ E = (2 ^ 52 : ℤ) * 2 ^ (E - 52) := by
          rw [zpow_sub₀ (by norm_num)]; push_cast; field_simp; norm_num
        rw [hn, abs_mul, abs_of_pos hp] at hgt ⊢
        rw [hE] at hgt ⊢
        have hlt : ((2 ^ 52 : ℤ) : ℝ) < |(n : ℝ)| := lt_of_mul_lt_mul_right hgt hp.le
        have hlt' : (2 ^ 52 : ℤ) < |n| := by rw [← Int.cast_abs] at hlt; exact_mod_cast hlt
        have hle : ((2 ^ 52 + 1 : ℤ) : ℝ) ≤ |(n : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast hlt'
        push_cast at hle ⊢
        nlinarith
      linarith
    · exact hE1
    · linarith

/-- **`RN(e^x - 1) = x`** for a binary64 `|x| < 2^-54`. -/
theorem roundAt_expm1_tiny {x : Binary64} (hx : Fin64 x) (h : |val x| < 1 / 2 ^ 54) :
    Model.roundAt fmt (Real.exp (val x) - 1) = val x := by
  by_cases h0 : val x = 0
  · rw [h0, Real.exp_zero, sub_self, ← h0]; exact roundAt_of_onGrid (onGrid_val hx)
  · refine em_roundAt_near (onGrid_val hx) h0 h ?_
    have := Real.abs_exp_sub_one_sub_id_le (x := val x) (by linarith only [h])
    rwa [sq_abs]

/-- `e^x < 2^-54` from `-t` down. -/
theorem exp_lt_lo {v : ℝ} (h : v ≤ -emLoT) : Real.exp v < 1 / 2 ^ 54 := by
  have hl := Mathri.Real.ln2_mem.2
  have ht : 54 * Real.log 2 < emLoT := by
    unfold emLoT
    have : (54 : ℝ) * (Mathri.Real.ln2Hi : ℝ) < 5267796835639522 / 2 ^ 47 := by
      unfold Mathri.Real.ln2Hi; push_cast; norm_num
    linarith only [this, hl]
  calc Real.exp v < Real.exp (-(54 * Real.log 2)) := Real.exp_lt_exp.2 (by linarith only [h, ht])
    _ = 1 / 2 ^ 54 := by
      rw [Real.exp_neg, ← Real.log_rpow (by norm_num), Real.exp_log (by positivity)]; norm_num

/-- **`RN(e^x - 1) = -1`** from `-t` down. -/
theorem roundAt_expm1_lo {v : ℝ} (h : v ≤ -emLoT) : Model.roundAt fmt (Real.exp v - 1) = -1 := by
  have he := exp_lt_lo h
  have h0 := Real.exp_pos v
  have hg : OnGrid (-1 : ℝ) := onGrid_neg onGrid_one
  have hr := round_nearest hg (Real.exp v - 1)
  have e1 : |(-1 : ℝ) - (Real.exp v - 1)| = Real.exp v := by
    rw [show (-1 : ℝ) - (Real.exp v - 1) = -Real.exp v by ring, abs_neg, abs_of_pos h0]
  rw [e1] at hr
  have hb := abs_le.1 hr
  refine Mathri.Sin.grid_eq_of_close64 (onGrid_roundAt _) hg (-1) ?_ (by norm_num) ?_
  · rw [abs_of_neg (by linarith only [hb.2, he])]; norm_num; linarith only [hb.2, he]
  · rw [abs_lt]; norm_num; constructor <;> linarith only [hb.1, hb.2, he]

set_option maxRecDepth 10000 in
/-- The word of `-1`. -/
theorem mone64_spec : Fin64 mone64 ∧ val mone64 = -1 := by
  have := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
  exact ⟨this.1, by rw [mone64, this.2]; norm_num⟩

/-- `-1 + 2^-60` rounds to `-1`. -/
theorem mlo64_eq : mlo64 = mone64 := by decide +kernel

theorem mlo64_spec : Fin64 mlo64 ∧ val mlo64 = -1 := by rw [mlo64_eq]; exact mone64_spec

end Mathri.Expm1
