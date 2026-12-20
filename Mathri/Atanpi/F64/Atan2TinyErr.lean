/-
The two facts behind the tiny branch of the binary64 `atan2pi_p0` (`Mathri.Atanpi.a2pTiny`), on
reals:

* `atan_tiny100`: below `2^-55`, `Q` is within `2^-100` relative of `arctan Q`;
* `tiny_dbl`: `RN(RN(w)·2^e)` is within an ulp of `t` when `w ≥ 2^-1022`, `e ≤ -1` and `w·2^e` is
  within `2^-55` relative of `t ≥ 0`. In the normal range the two roundings are one,
  `RN(w·2^e)`; below it `RN(w)` is within `2^-1076/2^e` of `w` (its binade ends below
  `2^-1022/2^e`), the second rounding within `2^-1075`, and `t` within `2^-1076` of `w·2^e`:
  `2^-1074` in all, the least ulp.
-/
module

public import Mathri.F64.EFT
import Mathri.Atan.F64.SpecKer
import Mathri.F64.Ops
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- Below `2^-55`, `Q` is within `2^-100` relative of `arctan Q`. -/
theorem atan_tiny100 {Q : ℝ} (h0 : 0 ≤ Q) (h : Q ≤ 1 / 2 ^ 55) :
    |Q - Real.arctan Q| ≤ Real.arctan Q / 2 ^ 100 := by
  have hQ : |Q| = Q := abs_of_nonneg h0
  have hs : Q ^ 2 ≤ 1 / 2 ^ 110 := by
    calc Q ^ 2 ≤ (1 / 2 ^ 55) ^ 2 := pow_le_pow_left₀ h0 h 2
      _ = 1 / 2 ^ 110 := by norm_num
  have hx1 : |Q| < 1 := by rw [hQ]; exact h.trans_lt (by norm_num)
  have he := Mathri.Real.atan_series_err hx1 1
  simp only [Finset.sum_range_one, pow_zero, one_mul, pow_one, Nat.cast_zero, mul_zero, zero_add,
    div_one] at he
  have hs1 : 0 < 1 - Q ^ 2 := by linarith only [hs]
  have he' : |Real.arctan Q - Q| * (1 - Q ^ 2) ≤ |Q| * Q ^ 2 := by rwa [le_div_iff₀ hs1] at he
  have h1 : |Q| * Q ^ 2 ≤ |Q| * (1 / 2 ^ 110) := mul_le_mul_of_nonneg_left hs (abs_nonneg Q)
  have h2 : |Real.arctan Q - Q| * (1 - 1 / 2 ^ 110) ≤ |Real.arctan Q - Q| * (1 - Q ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith only [hs]) (abs_nonneg _)
  have h3 : |Q| - |Real.arctan Q - Q| ≤ |Real.arctan Q| := by
    have := abs_sub_abs_le_abs_sub Q (Real.arctan Q)
    rw [abs_sub_comm] at this; linarith only [this]
  rw [abs_of_nonneg (Real.arctan_nonneg.2 h0)] at h3
  rw [abs_sub_comm]
  linarith only [he', h1, h2, h3, abs_nonneg (Real.arctan Q - Q), hQ]

private theorem p1075 : (2 : ℝ) ^ (-1075 : ℤ) = 2 * 2 ^ (-1076 : ℤ) := by
  rw [show (-1075 : ℤ) = 1 + (-1076) by norm_num, zpow_add₀ (by norm_num)]; norm_num

private theorem p1074 : (2 : ℝ) ^ (-1074 : ℤ) = 4 * 2 ^ (-1076 : ℤ) := by
  rw [show (-1074 : ℤ) = 2 + (-1076) by norm_num, zpow_add₀ (by norm_num)]; norm_num

private theorem p1022 : (2 : ℝ) ^ (-1022 : ℤ) = 2 ^ 54 * 2 ^ (-1076 : ℤ) := by
  rw [show (-1022 : ℤ) = 54 + (-1076) by norm_num, zpow_add₀ (by norm_num)]; norm_num

private theorem p1021 : (2 : ℝ) ^ (-1021 : ℤ) = 2 ^ 55 * 2 ^ (-1076 : ℤ) := by
  rw [show (-1021 : ℤ) = 55 + (-1076) by norm_num, zpow_add₀ (by norm_num)]; norm_num

/-- Below `2^-1021`, nearest rounding is within `2^-1075`. -/
private theorem rn_sub_err {v : ℝ} (h : |v| < 2 ^ (-1021 : ℤ)) :
    |Model.roundAt fmt v - v| ≤ 2 ^ (-1075 : ℤ) := by
  by_cases hv : v = 0
  · subst hv
    rw [roundAt_of_onGrid (by simpa using onGrid_of_int 0 0 (by norm_num) (by norm_num))]
    simp only [sub_zero, abs_zero]; exact (two_zpow_pos _).le
  · have hu := ulp_le_of_lt hv (le_refl _) h
    have hr : |Model.roundAt fmt v - v| ≤ ulp v / 2 := Model.abs_roundAt_sub_le fmt v
    rw [show (-1021 : ℤ) - 53 = -1074 by norm_num, p1074] at hu
    rw [p1075]; linarith only [hr, hu]

/-- **Two roundings, `RN(RN(w)·2^e)`, within an ulp of `t`**, for `w ≥ 2^-1022`, `e ≤ -1` and
`w·2^e` within `2^-55` relative of `t ≥ 0`. -/
theorem tiny_dbl {w t : ℝ} {e : ℤ} (he : e ≤ -1) (hw0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ w) (ht0 : 0 ≤ t)
    (herr : |w * 2 ^ e - t| ≤ t / 2 ^ 55) :
    |Model.roundAt fmt (Model.roundAt fmt w * 2 ^ e) - t| ≤ ulp t := by
  have hwp : 0 < w := lt_of_lt_of_le (two_zpow_pos _) hw0
  have hep := two_zpow_pos e
  by_cases hA : (2 : ℝ) ^ (-1022 : ℤ) ≤ w * 2 ^ e
  · have h := roundAt_mul_two_zpow e (by rwa [abs_of_pos hwp])
      (by rwa [abs_of_pos (mul_pos hwp hep)])
    rw [← h, roundAt_of_onGrid (onGrid_roundAt _)]
    exact Mathri.Atan.sp64_faith ht0 (herr.trans (by linarith only [ht0]))
  · rw [not_le] at hA
    have hG := two_zpow_pos (-1076 : ℤ)
    -- `w` lies below `2^F`, `F = -1022 - e`
    have hF : (2 : ℝ) ^ (-1022 - e) * 2 ^ e = 2 ^ (-1022 : ℤ) := by
      rw [← zpow_add₀ (by norm_num)]; congr 1; ring
    have hwF : w < 2 ^ (-1022 - e) := by
      have : w * 2 ^ e < 2 ^ (-1022 - e) * 2 ^ e := by rw [hF]; exact hA
      exact lt_of_mul_lt_mul_right this hep.le
    have hu := ulp_le_of_lt (E := -1022 - e) hwp.ne' (by omega) (by rwa [abs_of_pos hwp])
    have hr : |Model.roundAt fmt w - w| ≤ ulp w / 2 := Model.abs_roundAt_sub_le fmt w
    have hF2 : (2 : ℝ) ^ (-1022 - e - 53) * 2 ^ e = 2 * (2 : ℝ) ^ (-1076 : ℤ) := by
      rw [← zpow_add₀ (by norm_num), ← p1075]; congr 1; ring
    -- the first rounding, scaled: within `2^-1076`
    have h1 : |Model.roundAt fmt w * 2 ^ e - w * 2 ^ e| ≤ (2 : ℝ) ^ (-1076 : ℤ) := by
      rw [← sub_mul, abs_mul, abs_of_pos hep]
      have : |Model.roundAt fmt w - w| * 2 ^ e ≤ 2 ^ (-1022 - e - 53) / 2 * 2 ^ e :=
        mul_le_mul_of_nonneg_right (by linarith only [hr, hu]) hep.le
      rw [div_mul_eq_mul_div, hF2, mul_div_cancel_left₀ _ two_ne_zero] at this; exact this
    -- the second rounding: within `2^-1075`
    have h2 := rn_sub_err (v := Model.roundAt fmt w * 2 ^ e) (by
      rw [p1021]; rw [p1022] at hA
      have := (abs_sub_abs_le_abs_sub (Model.roundAt fmt w * 2 ^ e) (w * 2 ^ e)).trans h1
      rw [abs_of_pos (mul_pos hwp hep)] at this
      nlinarith only [this, hA, hG])
    rw [p1075] at h2
    -- `t` is within `2^-1076` of `w·2^e`
    have ht : t / 2 ^ 55 ≤ (2 : ℝ) ^ (-1076 : ℤ) := by
      have := (abs_le.1 herr).1
      rw [p1022] at hA
      generalize (2 : ℝ) ^ (-1076 : ℤ) = G at hA hG ⊢
      linarith only [this, hA, ht0, hG]
    have hu0 := ulp64_ge_min t
    rw [p1074] at hu0
    have e1 := abs_le.1 h1
    have e2 := abs_le.1 h2
    have e3 := abs_le.1 herr
    generalize (2 : ℝ) ^ (-1076 : ℤ) = G at e1 e2 ht hu0
    rw [abs_le]; constructor <;> linarith only [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, ht, hu0]

end Mathri.Atanpi
