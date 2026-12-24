/-
The FMA-free twin of `Mathri.Log2.ddl_w` (`Mathri.Log2.F64.Dd.W`), `ddl_wN`: `zl0 = dkP(z, r, zr)`
is exact (`dkP_spec`: `z, r ∈ [0.66, 3/2]`), and `zl = RN(RN(al'·r) + zl0)` adds one rounding of at
most `2^-104`. The conclusion is `ddl_w`'s.
-/
module

public import Mathri.Log2.F64.Dd.NoFma
import all Mathri.Log2.F64.Dd.W
import Mathri.F64.Dd.F2s
import Mathri.Log2.F64.Kernel
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Log2


open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

set_option maxRecDepth 8000 in
/-- **`w = z·r - 1 + al'·r` without FMA**: `ddl_w`'s conclusion. -/
theorem ddl_wN {z r al c1 c2 : Binary64} (fz : Fin64 z) (fr : Fin64 r) (fal : Fin64 al)
    (fc1 : Fin64 c1) (fc2 : Fin64 c2) (hz1 : 7 / 10 ≤ val z) (hz2 : val z ≤ 3 / 2)
    (hr0 : 0 < val r) (hr1 : val r ≤ 3 / 2) (hzr : |val z * val r - 1| ≤ 1 / 256)
    (hc2 : 0 < val c2) (hc2' : val c2 ≤ 2 ^ 511) (ha1 : |val al * val c1| ≤ 2 ^ 460)
    (ha2 : |val al * val c1 * val c2| ≤ 1 / 2 ^ 52) :
    let zr := z * r
    let zl0 := dkP z r zr
    let wh := zr - d64 wOne64
    let zl := (al * c1) * c2 * r + zl0
    let zh := wh + zl
    let zt := zl - (zh - wh)
    Fin64 zh ∧ Fin64 zt ∧ val zh = Model.roundAt fmt (val zh + val zt) ∧
      |val zh + val zt - (val z * val r - 1 + val al * val c1 * val c2 * val r)| ≤ 1 / 2 ^ 101 ∧
      |val zh + val zt| ≤ 1 / 256 + 1 / 2 ^ 49 ∧ |val zh| ≤ 1 / 255 := by
  intro zr zl0 wh zl zh zt
  obtain ⟨fone, vone⟩ := wOne64_spec
  have hzr4 : |val z * val r| ≤ 4 := by
    have := abs_le_of_sub hzr; linarith only [this]
  have hr66 : 66 / 100 ≤ val r := by
    by_contra hc; rw [not_le] at hc
    have h1 := mul_lt_mul_of_pos_left hc (show 0 < val z by linarith only [hz1])
    linarith only [h1, (abs_le.1 hzr).1, hz2]
  have lo : (2 : ℝ) ^ (-484 : ℤ) ≤ 66 / 100 := by
    have : (2 : ℝ) ^ (-484 : ℤ) ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact this.trans (by norm_num)
  have hi : (3 : ℝ) / 2 ≤ 2 ^ (500 : ℤ) := by
    have : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ (500 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact le_trans (by norm_num) this
  have az : |val z| = val z := abs_of_pos (by linarith only [hz1])
  have ar : |val r| = val r := abs_of_pos hr0
  obtain ⟨fzr, fzl0, vzl0⟩ := dkP_spec fz fr
    (lo.trans (by rw [az]; linarith only [hz1])) (by rw [az]; exact hz2.trans hi)
    (lo.trans (by rw [ar]; exact hr66)) (by rw [ar]; exact hr1.trans hi)
    (hzr4.trans (le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ (2 : ℤ))
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num))))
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
  have hArr : |val A * val r| ≤ 1 / 2 ^ 51 := by
    rw [abs_mul, abs_of_pos hr0]
    have := mul_le_mul hAb2 hr1 hr0.le (by norm_num)
    have h : (1 / 2 ^ 52 + 1 / 2 ^ 103 : ℝ) * (3 / 2) ≤ 1 / 2 ^ 51 := by norm_num
    linarith only [this, h]
  have fAr : Fin64 (A * r) := mul_fin fa2 fr (hArr.trans (by norm_num))
  have vAr : val (A * r) = Model.roundAt fmt (val A * val r) := mul_val fAr
  have eAr := rn75 (val A * val r)
  rw [← vAr] at eAr
  have eAr' : |val (A * r) - val A * val r| ≤ 1 / 2 ^ 104 + 1 / 2 ^ 1075 := by
    have h := mul_le_mul_of_nonneg_left hArr (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have h' : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 51) ≤ 1 / 2 ^ 104 := by norm_num
    linarith only [eAr, h, h']
  have hS : |val (A * r) + val zl0| ≤ 19 / 20 / 2 ^ 50 := by
    have e : val (A * r) + val zl0 = (val (A * r) - val A * val r) + (val A * val r + val zl0) := by
      ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    have h : (1 : ℝ) / 2 ^ 104 + 1 / 2 ^ 1075 + 9 / 10 / 2 ^ 50 ≤ 19 / 20 / 2 ^ 50 := by norm_num
    linarith only [eAr', hAr, h]
  have fzl : Fin64 zl := add_fin fAr fzl0 (hS.trans (by norm_num))
  have vzl : val zl = Model.roundAt fmt (val (A * r) + val zl0) := add_val fzl
  have ezl := rn75 (val (A * r) + val zl0)
  rw [← vzl] at ezl
  have hzlb : |val zl| ≤ 1 / 2 ^ 50 := by
    have := abs_le_of_sub ezl
    have h := mul_le_mul_of_nonneg_left hS (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have h' : (19 / 20 / 2 ^ 50 : ℝ) + 1 / 2 ^ 53 * (19 / 20 / 2 ^ 50) + 1 / 2 ^ 1075 ≤
        1 / 2 ^ 50 := by
      norm_num
    linarith only [this, h, hS, h']
  -- `W = wh + zl`
  set W := val wh + val zl with hW
  have hWW : |W - (val z * val r - 1 + val al * val c1 * val c2 * val r)| ≤ 1 / 2 ^ 101 := by
    have e : W - (val z * val r - 1 + val al * val c1 * val c2 * val r) =
        (val zl - (val (A * r) + val zl0)) + (val (A * r) - val A * val r) +
          (val A - val al * val c1 * val c2) * val r := by
      rw [hW, vwh', vzl0']; ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
    rw [abs_mul _ (val r), abs_of_pos hr0]
    have h1 := mul_le_mul hA hr1 hr0.le (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left hS (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have h3 : (1 : ℝ) / 2 ^ 53 * (19 / 20 / 2 ^ 50) + 1 / 2 ^ 1075 + (1 / 2 ^ 104 + 1 / 2 ^ 1075) +
        1 / 2 ^ 103 * (3 / 2) ≤ 1 / 2 ^ 101 := by norm_num
    linarith only [ezl, h1, h2, h3, eAr']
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
