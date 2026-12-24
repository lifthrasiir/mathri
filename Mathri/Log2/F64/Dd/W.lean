/-
The argument of `Mathri.Log2.ddLog2`'s series: from the reduced `z`, the table's `r` and the scaled
low part `al·c1·c2`, the pair `(zh, zt)` with `zh + zt = W` exactly, `zh = RN(W)` and `W` within
`2^-101` of `z·r - 1 + al·c1·c2·r` (`ddl_w`). `zh - wh` is exact at any magnitude: by Fast2Sum
when `|zl| ≤ |wh|`, else because `wh` is a multiple of `2^-53` and `|zl| > 2^-53`.
-/
module

public import Mathri.Log2.F64.Dd.Fn
import Mathri.F64.Dd.F2s
import Mathri.F64.TwoSum
import Mathri.Log2.F64.Kernel
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Log2


open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `RN(wh + zl) - wh` is a grid point, for `wh` a multiple of `2^-53` that is `0` or at least
`2^-53`, and `|zl| ≤ 2^-50`. -/
private theorem zh_sub_exact {wh zl : ℝ} (gw : OnGrid wh) (gl : OnGrid zl) {n : ℤ}
    (hn : wh = n * 2 ^ (-53 : ℤ)) (hw : wh = 0 ∨ 1 / 2 ^ 53 ≤ |wh|) (hl : |zl| ≤ 1 / 2 ^ 50)
    (hW : |wh + zl| < 1) : OnGrid (Model.roundAt fmt (wh + zl) - wh) := by
  by_cases hle : |zl| ≤ |wh|
  · have := onGrid_neg (ddl_first_exact gw gl hle)
    rwa [neg_sub] at this
  rw [not_le] at hle
  rcases hw with h0 | hw
  · rw [h0, zero_add, sub_zero, roundAt_of_onGrid gl]; exact gl
  have hz0 : zl ≠ 0 := by
    rintro rfl; rw [abs_zero] at hle; exact absurd hle (not_lt.2 (abs_nonneg _))
  obtain ⟨E, hE1, hE2⟩ := exists_binade hz0
  have hEu : E ≤ -50 := by
    by_contra hc
    have h1 : (2 : ℝ) ^ (-49 : ℤ) ≤ 2 ^ E := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : (1 : ℝ) / 2 ^ 50 < 2 ^ (-49 : ℤ) := by norm_num
    exact absurd (h2.trans_le (h1.trans (hE1.trans hl))) (lt_irrefl _)
  have hEl : -53 ≤ E := by
    by_contra hc
    have h1 : (2 : ℝ) ^ (E + 1) ≤ 2 ^ (-53 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
    rw [h2] at h1
    exact absurd ((hw.trans_lt hle).trans (hE2.trans_le h1)) (lt_irrefl _)
  have := sub_round_onGrid (a := wh) (b := -zl) (-53) E ⟨n, hn⟩ (onGrid_neg gl)
    (by rwa [abs_neg]) (by rwa [abs_neg]) (by omega)
    (by rw [sub_neg_eq_add]; exact hW.trans_le (by norm_num)) (by omega)
  rw [sub_neg_eq_add] at this
  have := onGrid_neg this
  rwa [neg_sub] at this

set_option maxRecDepth 8000 in
/-- **The argument `W = zh + zt`** of the series. -/
theorem ddl_w {z r al c1 c2 : Binary64} (fz : Fin64 z) (fr : Fin64 r) (fal : Fin64 al)
    (fc1 : Fin64 c1) (fc2 : Fin64 c2) (hz1 : 7 / 10 ≤ val z) (hz2 : val z ≤ 3 / 2)
    (hr0 : 0 < val r) (hr1 : val r ≤ 3 / 2) (hzr : |val z * val r - 1| ≤ 1 / 256)
    (hc2 : 0 < val c2) (hc2' : val c2 ≤ 2 ^ 511) (ha1 : |val al * val c1| ≤ 2 ^ 460)
    (ha2 : |val al * val c1 * val c2| ≤ 1 / 2 ^ 52) :
    let zr := z * r
    let zl0 := ExecFloat.Binary.fma z r (-zr)
    let wh := zr - d64 wOne64
    let zl := ExecFloat.Binary.fma ((al * c1) * c2) r zl0
    let zh := wh + zl
    let zt := zl - (zh - wh)
    Fin64 zh ∧ Fin64 zt ∧ val zh = Model.roundAt fmt (val zh + val zt) ∧
      |val zh + val zt - (val z * val r - 1 + val al * val c1 * val c2 * val r)| ≤ 1 / 2 ^ 101 ∧
      |val zh + val zt| ≤ 1 / 256 + 1 / 2 ^ 49 ∧ |val zh| ≤ 1 / 255 := by
  intro zr zl0 wh zl zh zt
  obtain ⟨fone, vone⟩ := wOne64_spec
  have hzr4 : |val z * val r| ≤ 4 := by
    have := abs_le_of_sub hzr; linarith only [this]
  obtain ⟨fzr, fzl0, vzl0⟩ := l64_twoProd fz fr hzr4 (Or.inr ⟨by
    rw [abs_of_pos (by linarith only [hz1])]; linarith only [hz1], by
    rw [abs_of_pos hr0]
    by_contra hc; rw [not_le] at hc
    have h1 := mul_lt_mul_of_pos_left hc (show 0 < val z by linarith only [hz1])
    linarith only [h1, (abs_le.1 hzr).1, hz2]⟩)
  have vzr : val zr = Model.roundAt fmt (val z * val r) := mul_val fzr
  have vzl0' : val zl0 = val z * val r - val zr := vzl0
  have ezr := rn75 (val z * val r)
  rw [← vzr] at ezr
  have hzr1 : |val zr - 1| ≤ 1 / 256 + 1 / 2 ^ 50 := by
    have e : val zr - 1 = (val zr - val z * val r) + (val z * val r - 1) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    have : 1 / 2 ^ 53 * |val z * val r| ≤ 1 / 2 ^ 53 * 4 :=
      mul_le_mul_of_nonneg_left hzr4 (by norm_num)
    linarith only [ezr, this, hzr]
  have hzr2 := abs_le.1 hzr1
  obtain ⟨fwh, vwh, hw01⟩ := l64_sub1 (v := zr) fzr fone vone (by linarith only [hzr2.1])
    (by linarith only [hzr2.2])
  have fwh' : Fin64 wh := fwh
  have vwh' : val wh = val zr - 1 := vwh
  -- `wh` is a multiple of `2^-53`
  obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val fzr) (-1) (by
    rw [abs_of_pos (by linarith only [hzr2.1])]; norm_num; linarith only [hzr2.1])
  have hwn : val wh = ((m - 2 ^ 53 : ℤ) : ℝ) * 2 ^ (-53 : ℤ) := by
    rw [vwh', hm]; push_cast; ring_nf
  -- `al·c1·c2`
  have fa1 : Fin64 (al * c1) := mul_fin fal fc1 (ha1.trans (by norm_num))
  have ea1 := rn75 (val al * val c1)
  rw [← mul_val fa1] at ea1
  have hA1 : |val (al * c1) * val c2 - val al * val c1 * val c2| ≤
      1 / 2 ^ 53 * (1 / 2 ^ 52) + 1 / 2 ^ 564 := by
    rw [← sub_mul, abs_mul, abs_of_pos hc2]
    have h1 := mul_le_mul_of_nonneg_right ea1 hc2.le
    have h2 : (1 / 2 ^ 53 * |val al * val c1| + 1 / 2 ^ 1075) * val c2 =
        1 / 2 ^ 53 * |val al * val c1 * val c2| + val c2 / 2 ^ 1075 := by
      rw [abs_mul (val al * val c1), abs_of_pos hc2]; ring
    have h3 : val c2 / 2 ^ 1075 ≤ 1 / 2 ^ 564 := by
      rw [div_le_iff₀ (by positivity)]
      calc val c2 ≤ 2 ^ 511 := hc2'
        _ = 1 / 2 ^ 564 * 2 ^ 1075 := by norm_num
    have h4 := mul_le_mul_of_nonneg_left ha2 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    linarith only [h1, h2, h3, h4]
  have hA1b : |val (al * c1) * val c2| ≤ 1 / 2 ^ 51 := by
    have := abs_le_of_sub hA1
    have h : (1 : ℝ) / 2 ^ 52 + (1 / 2 ^ 53 * (1 / 2 ^ 52) + 1 / 2 ^ 564) ≤ 1 / 2 ^ 51 := by
      norm_num
    linarith only [this, ha2, h]
  have fa2 : Fin64 (al * c1 * c2) := mul_fin fa1 fc2 (hA1b.trans (by norm_num))
  have ea2 := rn75 (val (al * c1) * val c2)
  rw [← mul_val fa2] at ea2
  set A := al * c1 * c2 with hAdef
  have hA : |val A - val al * val c1 * val c2| ≤ 1 / 2 ^ 103 := by
    have e : val A - val al * val c1 * val c2 = (val A - val (al * c1) * val c2) +
        (val (al * c1) * val c2 - val al * val c1 * val c2) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    have h4 := mul_le_mul_of_nonneg_left hA1b (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have h5 : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 51) + 1 / 2 ^ 1075 +
        (1 / 2 ^ 53 * (1 / 2 ^ 52) + 1 / 2 ^ 564) ≤ 1 / 2 ^ 103 := by norm_num
    linarith only [ea2, hA1, h4, h5]
  have hAb : |val A| ≤ 1 / 2 ^ 51 := by
    have := abs_le_of_sub hA
    have h : (1 : ℝ) / 2 ^ 52 + 1 / 2 ^ 103 ≤ 1 / 2 ^ 51 := by norm_num
    linarith only [this, ha2, h]
  -- `zl`
  have hzl0 : |val zl0| ≤ 1 / 2 ^ 51 := by
    have : |val zl0| = |val zr - val z * val r| := by
      rw [vzl0', abs_sub_comm]
    rw [this]
    have h2 : |val z * val r| ≤ 2 := by
      have := abs_le_of_sub hzr; linarith only [this]
    have h : 1 / 2 ^ 53 * |val z * val r| ≤ 1 / 2 ^ 53 * 2 :=
      mul_le_mul_of_nonneg_left h2 (by norm_num)
    have h' : (1 : ℝ) / 2 ^ 53 * 2 + 1 / 2 ^ 1075 ≤ 1 / 2 ^ 51 := by norm_num
    linarith only [ezr, h, h']
  have hAb2 : |val A| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 103 := by
    have := abs_le_of_sub hA
    linarith only [this, ha2]
  have hAr : |val A * val r + val zl0| ≤ 9 / 10 / 2 ^ 50 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hr0]
    have := mul_le_mul hAb2 hr1 hr0.le (by norm_num)
    have h : (1 / 2 ^ 52 + 1 / 2 ^ 103 : ℝ) * (3 / 2) + 1 / 2 ^ 51 ≤ 9 / 10 / 2 ^ 50 := by
      norm_num
    linarith only [this, hzl0, h]
  have fzl : Fin64 zl := fma_fin fa2 fr fzl0 (hAr.trans (by norm_num))
  have vzl : val zl = Model.roundAt fmt (val A * val r + val zl0) := fma_val fzl
  have ezl := rn75 (val A * val r + val zl0)
  rw [← vzl] at ezl
  have hzlb : |val zl| ≤ 1 / 2 ^ 50 := by
    have := abs_le_of_sub ezl
    have h := mul_le_mul_of_nonneg_left hAr (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have h' : (9 / 10 / 2 ^ 50 : ℝ) + 1 / 2 ^ 53 * (9 / 10 / 2 ^ 50) + 1 / 2 ^ 1075 ≤
        1 / 2 ^ 50 := by
      norm_num
    linarith only [this, h, hAr, h']
  -- `W = wh + zl`
  set W := val wh + val zl with hW
  have hWW : |W - (val z * val r - 1 + val al * val c1 * val c2 * val r)| ≤ 1 / 2 ^ 101 := by
    have e : W - (val z * val r - 1 + val al * val c1 * val c2 * val r) =
        (val zl - (val A * val r + val zl0)) + (val A - val al * val c1 * val c2) * val r := by
      rw [hW, vwh', vzl0']; ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hr0]
    have h1 := mul_le_mul hA hr1 hr0.le (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left hAr (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have h3 : (1 : ℝ) / 2 ^ 53 * (9 / 10 / 2 ^ 50) + 1 / 2 ^ 1075 + 1 / 2 ^ 103 * (3 / 2) ≤
        1 / 2 ^ 101 := by norm_num
    linarith only [ezl, h1, h2, h3]
  have hWb : |W| ≤ 1 / 256 + 1 / 2 ^ 49 := by
    have h1 := abs_le_of_sub hWW
    have h2 : |val z * val r - 1 + val al * val c1 * val c2 * val r| ≤
        1 / 256 + 1 / 2 ^ 52 * (3 / 2) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul _ (val r), abs_of_pos hr0]
      have := mul_le_mul ha2 hr1 hr0.le (by norm_num)
      linarith only [this, hzr]
    have h3 : (1 : ℝ) / 256 + 1 / 2 ^ 52 * (3 / 2) + 1 / 2 ^ 101 ≤ 1 / 256 + 1 / 2 ^ 49 := by
      norm_num
    linarith only [h1, h2, h3]
  -- `zh = RN(W)`
  have fzh : Fin64 zh := add_fin fwh' fzl (hWb.trans (by norm_num))
  have vzh : val zh = Model.roundAt fmt W := add_val fzh
  have ezh := rn75 W
  rw [← vzh] at ezh
  have hzhb : |val zh| ≤ 1 / 255 := by
    have := abs_le_of_sub ezh
    have h := mul_le_mul_of_nonneg_left hWb (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have h' : (1 : ℝ) / 256 + 1 / 2 ^ 49 + 1 / 2 ^ 53 * (1 / 256 + 1 / 2 ^ 49) + 1 / 2 ^ 1075 ≤
        1 / 255 := by norm_num
    linarith only [this, h, hWb, h']
  -- `zh - wh` and `zt` are exact
  have hwl : val wh = 0 ∨ 1 / 2 ^ 53 ≤ |val wh| := by
    rw [vwh']; exact hw01
  have gd := zh_sub_exact (onGrid_val fwh') (onGrid_val fzl) hwn hwl hzlb
    (hWb.trans_lt (by norm_num))
  rw [← hW, ← vzh] at gd
  have fd : Fin64 (zh - wh) := sub_fin fzh fwh' (by
    have := abs_sub (val zh) (val wh)
    have h2 : |val wh| ≤ 1 / 256 + 1 / 2 ^ 50 := by
      rw [vwh']; exact hzr1
    linarith only [this, hzhb, h2, show (1 : ℝ) ≤ 2 ^ (1023 : ℤ) by norm_num])
  have vd : val (zh - wh) = val zh - val wh := sub_exact fd gd
  have gt : OnGrid (val zl - val (zh - wh)) := by
    rw [vd, show val zl - (val zh - val wh) = val wh + val zl - val zh by ring, vzh]
    exact add_err_onGrid (onGrid_val fwh') (onGrid_val fzl)
  have ft : Fin64 zt := sub_fin fzl fd (by
    rw [vd]
    have h1 := abs_sub (val zl) (val zh - val wh)
    have h2 : |val wh| ≤ 1 / 256 + 1 / 2 ^ 50 := by
      rw [vwh']; exact hzr1
    have h3 := abs_sub (val zh) (val wh)
    linarith only [h1, h2, h3, hzhb, hzlb, show (1 : ℝ) ≤ 2 ^ (1023 : ℤ) by norm_num])
  have vt : val zt = W - val zh := by
    have : val zt = val (zl - (zh - wh)) := rfl
    rw [this, sub_exact ft gt, vd, hW]; ring
  have hsum : val zh + val zt = W := by rw [vt]; ring
  refine ⟨fzh, ft, by rw [hsum]; exact vzh, by rw [hsum]; exact hWW, by rw [hsum]; exact hWb,
    hzhb⟩

end Mathri.Log2
