/-
The end of the exp path of the binary64 `expm1`: a result `y0` near `Y = |e^x - 1|·2^-ie` becomes
`±y0·2^ie` through the word (`emExpOut`), faithful when `y0` is (`emExpOut_faithful`) and correctly
rounded when `y0 = RN(Y)` (`emExpOut_cr`).
-/
module

public import Mathri.Expm1.F64.ExpWord
import Mathri.F64.EFT
import Mathri.F64.Exact
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Expm1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The sign of `x` as the word gives it. -/
noncomputable abbrev sgnOf (x : Binary64) : ℝ :=
  if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 1 else -1

/-- `ulp Y ≤ Y/2^52` from `1/64` up. -/
theorem ulp_le_rel {Y : ℝ} (h : 1 / 64 ≤ Y) : ulp Y ≤ Y / 2 ^ 52 := by
  have hY : Y ≠ 0 := by intro e; rw [e] at h; norm_num at h
  obtain ⟨E, h1, h2⟩ := exists_binade hY
  have hE : -1021 ≤ E + 1 := by
    by_contra hc
    have : (2 : ℝ) ^ (E + 1) ≤ 2 ^ (-6 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [abs_of_pos (by linarith only [h])] at h2
    norm_num at this; linarith only [this, h2, h]
  have := ulp_le_of_lt hY hE h2
  rw [abs_of_pos (by linarith only [h])] at h1
  calc ulp Y ≤ 2 ^ (E + 1 - 53) := this
    _ = 2 ^ E / 2 ^ 52 := by
      rw [show E + 1 - 53 = E + (-52) by ring, zpow_add₀ (by norm_num)]; norm_num; ring
    _ ≤ Y / 2 ^ 52 := by linarith only [h1]

set_option maxRecDepth 10000 in
/-- **The scaling at the end of the exp path.** -/
theorem emExpOut {x y0 : Binary64} {Y : ℝ} {ie : ℤ} (fy : Fin64 y0) (hY1 : 1 / 64 ≤ Y)
    (hie1 : -60 ≤ ie) (hYt : Y * 2 ^ ie ≤ 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 48))
    (hy : |val y0 - Y| ≤ ulp Y) :
    Fin64 (emFin x (BitVec.ofInt 64 (ie * 2 ^ 52)) y0) ∧
      val (emFin x (BitVec.ofInt 64 (ie * 2 ^ 52)) y0) = sgnOf x * (val y0 * 2 ^ ie) := by
  have hu := ulp_le_rel hY1
  have hb := abs_le.1 hy
  have hP := two_zpow_pos ie
  have hP60 : (2 : ℝ) ^ (-60 : ℤ) ≤ 2 ^ ie := zpow_le_zpow_right₀ (by norm_num) hie1
  have hy1 : 1 / 128 ≤ val y0 := by linarith only [hb.1, hu, hY1]
  have hy2 : val y0 ≤ Y * (1 + 1 / 2 ^ 52) := by linarith only [hb.2, hu]
  have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val y0 :=
    le_trans (le_trans (zpow_le_zpow_right₀ (by norm_num) (show (-1022 : ℤ) ≤ -7 by norm_num))
      (le_of_eq (by norm_num))) hy1
  have h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val y0 * 2 ^ ie := by
    have e : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-7 : ℤ) * 2 ^ (-60 : ℤ) := by
      rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    refine e.trans (mul_le_mul (le_trans (le_of_eq (by norm_num)) hy1) hP60 (by positivity)
      (by linarith only [hy1]))
  have h3 : val y0 * 2 ^ ie < 2 ^ (1024 : ℤ) := by
    have := mul_le_mul_of_nonneg_right hy2 hP.le
    have hK := two_zpow_pos (1024 : ℤ)
    have e : Y * (1 + 1 / 2 ^ 52) * 2 ^ ie = Y * 2 ^ ie * (1 + 1 / 2 ^ 52) := by ring
    rw [e] at this
    have := this.trans (mul_le_mul_of_nonneg_right hYt (by norm_num))
    generalize (2 : ℝ) ^ (1024 : ℤ) = K at this hK ⊢
    nlinarith only [this, hK]
  obtain ⟨f, v⟩ := emFin_val (x := x) fy h1 h2 h3
  exact ⟨f, v⟩

/-- **`p0`'s exp path ends faithful.** -/
theorem emExpOut_faithful {x y0 : Binary64} {Y : ℝ} {ie : ℤ} (fy : Fin64 y0) (hY1 : 1 / 64 ≤ Y)
    (hie1 : -60 ≤ ie) (hYt : Y * 2 ^ ie ≤ 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 48))
    (hy : |val y0 - Y| ≤ ulp Y) (hE : Real.exp (val x) - 1 = sgnOf x * (Y * 2 ^ ie)) :
    Fin64 (emFin x (BitVec.ofInt 64 (ie * 2 ^ 52)) y0) ∧
      |val (emFin x (BitVec.ofInt 64 (ie * 2 ^ 52)) y0) - (Real.exp (val x) - 1)| ≤
        ulp (Real.exp (val x) - 1) := by
  obtain ⟨f, v⟩ := emExpOut fy hY1 hie1 hYt hy
  refine ⟨f, ?_⟩
  have hP := two_zpow_pos ie
  have hP60 : (2 : ℝ) ^ (-60 : ℤ) ≤ 2 ^ ie := zpow_le_zpow_right₀ (by norm_num) hie1
  have g1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |Y| := by
    rw [abs_of_pos (by linarith only [hY1])]
    exact le_trans (le_trans (zpow_le_zpow_right₀ (by norm_num) (show (-1022 : ℤ) ≤ -6 by norm_num))
      (le_of_eq (by norm_num))) hY1
  have g2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |Y * 2 ^ ie| := by
    rw [abs_of_pos (mul_pos (by linarith only [hY1]) hP)]
    have e : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-6 : ℤ) * 2 ^ (-60 : ℤ) := by
      rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact e.trans (mul_le_mul (le_trans (le_of_eq (by norm_num)) hY1) hP60 (by positivity)
      (by linarith only [hY1]))
  have hU := ulp_mul_two_zpow ie g1 g2
  have hs : |sgnOf x| = 1 := by unfold sgnOf; split_ifs <;> norm_num
  have hU' : ulp (sgnOf x * (Y * 2 ^ ie)) = ulp (Y * 2 ^ ie) := by
    unfold sgnOf; split_ifs
    · rw [one_mul]
    · rw [neg_one_mul, ulp_neg]
  rw [v, hE, hU', hU, ← mul_sub, ← sub_mul, abs_mul, abs_mul, hs, one_mul, abs_of_pos hP]
  exact mul_le_mul_of_nonneg_right hy hP.le

/-- **`cr`'s exp path ends correctly rounded.** -/
theorem emExpOut_cr {x y0 : Binary64} {Y : ℝ} {ie : ℤ} (fy : Fin64 y0) (hY1 : 1 / 64 ≤ Y)
    (hie1 : -60 ≤ ie) (hYt : Y * 2 ^ ie ≤ 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 48))
    (hy : val y0 = Model.roundAt fmt Y) (hE : Real.exp (val x) - 1 = sgnOf x * (Y * 2 ^ ie)) :
    Fin64 (emFin x (BitVec.ofInt 64 (ie * 2 ^ 52)) y0) ∧
      val (emFin x (BitVec.ofInt 64 (ie * 2 ^ 52)) y0) =
        Model.roundAt fmt (Real.exp (val x) - 1) := by
  have hy' : |val y0 - Y| ≤ ulp Y := by
    rw [hy]; exact faithful (by rw [sub_self, abs_zero]; have := ulp64_ge_min Y; have := two_zpow_pos (-1074 : ℤ); linarith)
  obtain ⟨f, v⟩ := emExpOut fy hY1 hie1 hYt hy'
  refine ⟨f, ?_⟩
  have hP := two_zpow_pos ie
  have hP60 : (2 : ℝ) ^ (-60 : ℤ) ≤ 2 ^ ie := zpow_le_zpow_right₀ (by norm_num) hie1
  have g1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |Y| := by
    rw [abs_of_pos (by linarith only [hY1])]
    exact le_trans (le_trans (zpow_le_zpow_right₀ (by norm_num) (show (-1022 : ℤ) ≤ -6 by norm_num))
      (le_of_eq (by norm_num))) hY1
  have g2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |Y * 2 ^ ie| := by
    rw [abs_of_pos (mul_pos (by linarith only [hY1]) hP)]
    have e : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-6 : ℤ) * 2 ^ (-60 : ℤ) := by
      rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact e.trans (mul_le_mul (le_trans (le_of_eq (by norm_num)) hY1) hP60 (by positivity)
      (by linarith only [hY1]))
  have hR := roundAt_mul_two_zpow ie g1 g2
  rw [v, hE, hy, ← hR]
  unfold sgnOf; split_ifs
  · rw [one_mul, one_mul]
  · rw [neg_one_mul, neg_one_mul, Model.roundAt_neg_nearest]

end Mathri.Expm1
