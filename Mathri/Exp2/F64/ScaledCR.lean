/-
The rounding test on `t` scaled to `[1, 2)` (`Mathri/Exp2/F64/ScaledFn.lean`): a result that passes is the
rounding of the exact value (`sclCR_spec`).
-/
module

public import Mathri.Exp2.F64.ScaledFn
import Mathri.Exp2.F64.Scaled
import Mathri.Exp2.F64.CR.Quick
import Mathri.Exp2.F64.CR.QuickTest
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.EndsX
import Mathri.F64.Err
import Mathri.F64.FastSum
import Mathri.F64.Interval
import Mathri.F64.Scale
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

theorem sclCR_eq (C : Nat) (t q z : Binary64) :
    sclCR C t q z = if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (sclT t + sclT t * q +
        ((sclT t - (sclT t + sclT t * q)) + sclT t * q) * d64 C)) =
        BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (sclT t + sclT t * q)) then
      sclA (sclT t + sclT t * q) (sclE t) else z := by
  simp only [sclCR, sclCREnd, sclE]

private theorem big {x : ℝ} (hx : |x| ≤ 4) : |x| ≤ 2 ^ (1023 : ℤ) := hx.trans (by
  rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))

/-- The product `h·q` and the sum `h + h·q`, for `h` in `[1, 2)`. -/
private theorem sclY_spec {δ : ℝ}
    {h q : Binary64} {Y : ℝ} (fh : Fin64 h) (fq : Fin64 q) (h1 : 1 ≤ val h) (h2 : val h < 2)
    (hq : |val q| ≤ 1001 / 1000000)
    (hV : |val h * val q + val h - Y| ≤ (δ + 7 / 10) / 2 ^ 63 * val h) :
    Fin64 (h * q) ∧ |val (h * q)| ≤ 11 / 10000 * val h ∧
      |val h + val (h * q) - Y| ≤ (δ + 2) / 2 ^ 63 * val h ∧ Fin64 (h + h * q) ∧
      val (h + h * q) = Model.roundAt fmt (val h + val (h * q)) ∧
      val h * (1 - 12 / 10000) ≤ val (h + h * q) ∧ val (h + h * q) ≤ val h * (1 + 12 / 10000) := by
  have hη : η ≤ 1 / 2 ^ 100 := η_le.trans (by norm_num)
  -- the product
  have hm : |val h * val q| ≤ 1001 / 1000000 * val h := by
    rw [abs_mul, abs_of_nonneg (by linarith only [h1]), mul_comm]
    exact mul_le_mul_of_nonneg_right hq (by linarith only [h1])
  have fp : Fin64 (h * q) := mul_fin fh fq (big (hm.trans (by linarith only [h2])))
  have ep := rnd_small _ h1 (hm.trans (by linarith only [h1]))
  rw [← mul_val fp] at ep
  have hp : |val (h * q)| ≤ 11 / 10000 * val h := by
    have := abs_le_of_sub ep; linarith only [this, hm, h1]
  have hVp : |val h + val (h * q) - Y| ≤ (δ + 2) / 2 ^ 63 * val h := by
    have := abs_add_le (val (h * q) - val h * val q) (val h * val q + val h - Y)
    rw [show val (h * q) - val h * val q + (val h * val q + val h - Y) =
      val h + val (h * q) - Y by ring] at this
    linarith only [this, ep, hV, h1]
  set p := h * q
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  -- y
  have fy : Fin64 (h + p) := add_fin fh fp (big (by
    rw [abs_le]; constructor <;> linarith only [p1, p2, h1, h2]))
  have vy := add_val fy
  have ey := roundAt_err (val h + val p)
  have hpos : |val h + val p| = val h + val p := abs_of_pos (by linarith only [p1, h1])
  rw [← vy, u_val, hpos] at ey
  set y := h + p
  obtain ⟨y1, y2⟩ := abs_le.1 ey
  have hy1 : val h * (1 - 12 / 10000) ≤ val y := by linarith only [y1, p1, p2, hη, h1]
  have hy2 : val y ≤ val h * (1 + 12 / 10000) := by linarith only [y2, p1, p2, hη, h1]
  exact ⟨fp, hp, hVp, fy, vy, hy1, hy2⟩

/-- **The rounding test** on `h` in `[1, 2)`. -/
private theorem sclTest_spec {C : ℕ} {c δ : ℚ} (hC : decodes C (1 + c) = true) (hc1 : 1 / 2 ^ 8 ≤ c)
    (hc2 : c ≤ 1) (hδ0 : 0 ≤ δ)
    (hδ : (δ + 2) / 2 ^ 63 * (1002 / 1000) * (1 + c) ≤ c * ((1 - 1 / 1000) / 2 ^ 54))
    {h q : Binary64} {Y : ℝ} (fh : Fin64 h) (fq : Fin64 q) (h1 : 1 ≤ val h) (h2 : val h < 2)
    (hq : |val q| ≤ 1001 / 1000000)
    (hV : |val h * val q + val h - Y| ≤ (δ + 7 / 10) / 2 ^ 63 * val h)
    (fw : Fin64 (h + h * q + (h - (h + h * q) + h * q) * d64 C))
    (vw : val (h + h * q + (h - (h + h * q) + h * q) * d64 C) = val (h + h * q)) :
    Model.roundAt fmt Y = val (h + h * q) := by
  have hδ0' : (0 : ℝ) ≤ δ := by exact_mod_cast hδ0
  obtain ⟨fp, hp, hVp, fy, vy, hy1, hy2⟩ := sclY_spec fh fq h1 h2 hq hV
  obtain ⟨fC, vC⟩ := of_decodes hC
  push_cast at vC
  have hc1' : (1 : ℝ) / 2 ^ 8 ≤ c := by
    have := (Rat.cast_le (K := ℝ)).2 hc1; push_cast at this; exact this
  have hc2' : (c : ℝ) ≤ 1 := by exact_mod_cast hc2
  have hδ' : ((δ : ℝ) + 2) / 2 ^ 63 * (1002 / 1000) * (1 + c) ≤ c * ((1 - 1 / 1000) / 2 ^ 54) := by
    have := (Rat.cast_le (K := ℝ)).2 hδ; push_cast at this; exact this
  set p := h * q
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  set y := h + p
  -- h - y, exactly
  have fs : Fin64 (h - y) := sub_fin fh fy (big (by
    rw [abs_le]; constructor <;> linarith only [hy1, hy2, h1, h2]))
  have vs : val (h - y) = val h - val y := by
    rw [sub_val fs]
    exact sterbenz (onGrid_val fh) (onGrid_val fy) (by linarith only [hy1, h1])
      (by linarith only [hy2, h1])
  -- d = h + p - y, exactly
  have gd : OnGrid (val h + val p - val y) := by
    rw [vy]; exact add_err_onGrid (onGrid_val fh) (onGrid_val fp)
  have ed : val (h - y) + val p = val h + val p - val y := by rw [vs]; ring
  have hda : |val h + val p - val y| ≤ val h / 100 := by
    rw [abs_le]; constructor <;> linarith only [p1, p2, hy1, hy2, h1]
  have fd : Fin64 (h - y + p) := add_fin fs fp (big (by
    rw [ed]; exact hda.trans (by linarith only [h2])))
  have vd : val (h - y + p) = val h + val p - val y := by
    rw [add_exact fd (by rw [ed]; exact gd), ed]
  set d := h - y + p
  set V := val h + val p with hVd
  -- d·C
  have hC1 : (1 : ℝ) ≤ 1 + c := by linarith only [hc1', (by positivity : (0 : ℝ) < 1 / 2 ^ 8)]
  have hC2 : (1 : ℝ) + c ≤ 2 := by linarith only [hc2']
  have hdC : |val d * val (d64 C)| ≤ val h / 50 := by
    rw [vC, abs_mul, abs_of_nonneg (by linarith only [hC1] : (0 : ℝ) ≤ 1 + c), vd]
    have := mul_le_mul hda hC2 (by linarith only [hC1]) (by linarith only [h1])
    linarith only [this]
  have fm : Fin64 (d * d64 C) := mul_fin fd fC (big (hdC.trans (by linarith only [h2])))
  have em := roundAt_err (val d * val (d64 C))
  rw [← mul_val fm, vC] at em
  rw [add_val fw] at vw
  have hy900 : (2 : ℝ) ^ (-1000 : ℤ) ≤ val y := by
    have h3 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    refine h3.trans ?_
    rw [zpow_neg_one]; linarith only [hy1, h1]
  have hCp : (0 : ℝ) < 1 + c := by linarith only [hC1]
  refine resTest (V := V) (d := val (d * d64 C) / (1 + c)) (c := c)
    (ε := (δ + 2) / 2 ^ 63 * (1002 / 1000)) (onGrid_val fy) hy900 hc1' hc2' (by positivity) hδ'
    (hVp.trans ?_) ?_ ?_
  · have : val h ≤ 1002 / 1000 * val y := by linarith only [hy1, h1]
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ ((δ : ℝ) + 2) / 2 ^ 63)
    linarith only [this]
  · rw [vd] at em
    rw [show val (d * d64 C) / (1 + c) - (V - val y) =
      (val (d * d64 C) - (V - val y) * (1 + c)) / (1 + c) by field_simp, abs_div,
      abs_of_pos hCp, div_le_iff₀ hCp]
    refine em.trans ?_
    rw [abs_mul, abs_of_pos hCp]
    have : η ≤ η * (1 + c) := le_mul_of_one_le_right (by positivity) hC1
    linarith only [this]
  · rw [mul_div_cancel₀ _ hCp.ne']; exact vw

/-- **`RN(Y)`**, if the slow path's result `z` is, for `t + t·q` within `(δ + 7/10)·2^-63·t` of `Y`. -/
theorem sclCR_spec {C : ℕ} {c δ : ℚ} (hC : decodes C (1 + c) = true) (hc1 : 1 / 2 ^ 8 ≤ c)
    (hc2 : c ≤ 1) (hδ0 : 0 ≤ δ)
    (hδ : (δ + 2) / 2 ^ 63 * (1002 / 1000) * (1 + c) ≤ c * ((1 - 1 / 1000) / 2 ^ 54))
    {t q z : Binary64} {Y : ℝ} (ft : Fin64 t) (fq : Fin64 q) (ht1 : (2 : ℝ) ^ (-1021 : ℤ) ≤ val t)
    (ht2 : val t ≤ 2 ^ (1021 : ℤ)) (hq : |val q| ≤ 1001 / 1000000)
    (hV : |val t * val q + val t - Y| ≤ (δ + 7 / 10) / 2 ^ 63 * val t)
    (hz : Fin64 z ∧ val z = Model.roundAt fmt Y) :
    Fin64 (sclCR C t q z) ∧ val (sclCR C t q z) = Model.roundAt fmt Y := by
  obtain ⟨k, hk1, hk2, he, fh, ⟨m, hm, -, vh⟩, vt⟩ := sclT_spec ft ht1 ht2
  replace hV := scl_err vt hV
  rw [sclCR_eq, he]
  set h := sclT t
  have hm1 : (0 : ℝ) ≤ (m : ℝ) / 2 ^ 52 := by positivity
  have hm2 : (m : ℝ) / 2 ^ 52 < 1 := by
    rw [div_lt_one (by positivity)]; exact_mod_cast hm
  have h1 : 1 ≤ val h := by linarith only [vh, hm1]
  have h2 : val h < 2 := by linarith only [vh, hm2]
  have hδ0' : (0 : ℝ) ≤ δ := by exact_mod_cast hδ0
  obtain ⟨-, hp, hVp, fy, -, hy1, hy2⟩ := sclY_spec fh fq h1 h2 hq hV
  split_ifs with hb
  swap
  · exact hz
  obtain ⟨fw, vw⟩ := val_of_word_eq fy hb
  have hr := sclTest_spec hC hc1 hc2 hδ0 hδ fh fq h1 h2 hq hV fw vw
  set y := h + h * q
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  obtain ⟨fA, vA⟩ := sclA_spec fy hk1 hk2 (by linarith only [hy1, h1]) (by linarith only [hy2, h2])
  refine ⟨fA, ?_⟩
  have hk := two_zpow_pos k
  have eY : Y * 2 ^ (-k) * 2 ^ k = Y := by
    rw [mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, mul_one]
  have hC1 : (1 : ℝ) ≤ 1 + c := by
    have : (0 : ℝ) ≤ c := by exact_mod_cast (show (0 : ℚ) ≤ 1 / 2 ^ 8 by norm_num).trans hc1
    linarith only [this]
  have hc2' : (c : ℝ) ≤ 1 := by exact_mod_cast hc2
  have hδ' : ((δ : ℝ) + 2) / 2 ^ 63 * (1002 / 1000) * (1 + c) ≤ c * ((1 - 1 / 1000) / 2 ^ 54) := by
    have := (Rat.cast_le (K := ℝ)).2 hδ; push_cast at this; exact this
  have hδ1 : ((δ : ℝ) + 2) / 2 ^ 63 ≤ 1 / 1000 := by
    have h3 := mul_le_mul_of_nonneg_left hC1 (by positivity : 0 ≤ ((δ : ℝ) + 2) / 2 ^ 63 * (1002 / 1000))
    have h4 := mul_le_mul_of_nonneg_right hc2' (by norm_num : (0 : ℝ) ≤ (1 - 1 / 1000) / 2 ^ 54)
    have h5 : (1 : ℝ) * ((1 - 1 / 1000) / 2 ^ 54) ≤ 1 / 1000 := by norm_num
    linarith only [h3, hδ', h4, h5, (by positivity : 0 ≤ ((δ : ℝ) + 2) / 2 ^ 63)]
  have hY0 : 1 / 2 ≤ Y * 2 ^ (-k) := by
    have h3 := mul_le_mul_of_nonneg_right hδ1 (by linarith only [h1] : 0 ≤ val h)
    linarith only [(abs_le.1 hVp).2, h3, p1, h1]
  rw [vA, ← hr]
  conv_rhs => rw [← eY]
  refine (roundAt_mul_two_zpow k ?_ ?_).symm
  · rw [abs_of_pos (by linarith only [hY0])]
    refine le_trans ?_ hY0
    rw [show (1 / 2 : ℝ) = 2 ^ (-1 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · rw [abs_of_pos (mul_pos (by linarith only [hY0]) hk)]
    calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (k - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 1 / 2 * 2 ^ k := by rw [zpow_sub₀ (by norm_num)]; ring
      _ ≤ Y * 2 ^ (-k) * 2 ^ k := mul_le_mul_of_nonneg_right hY0 hk.le

end Mathri.Exp2
