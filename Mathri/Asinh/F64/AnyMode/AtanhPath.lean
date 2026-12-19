/-
The binary64 `atanh` program of every mode (`Mathri.Asinh.atmF`) is faithful in round-down,
round-up and round-toward-zero on `|x| < 1` (`atm_spec`): `x` below `2^-26`, and above,
`log(q + ql)` faithful against `log t` (`Mathri.Asinh.lnDDM_spec` on `Mathri.Asinh.atmT_spec`),
halved exactly (`atmK_spec`), with the sign of `x` put back (`Mathri.F64.sp64_odd`).
-/
module

public import Mathri.Asinh.F64.AnyMode.AtanhFn
import Mathri.Asinh.F64.AnyMode.AtanhSpec
import Mathri.Asinh.F64.AnyMode.LnDD
import Mathri.Asinh.F64.AtanhCore
import Mathri.Asinh.F64.AtanhSpec
import Mathri.Asinh.F64.Spec
import Mathri.Atan.F64.SpecWord
import Mathri.F64.EFT
import Mathri.F64.Mode
import Mathri.F64.ModeDiv
import Mathri.F64.ModeZiv
import Mathri.F64.Scale
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Atan FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

set_option maxHeartbeats 1000000 in
/-- **`atanh a`** in a directed mode, on a finite `2^-26 ≤ a ≤ 1 - 2^-53`. -/
theorem atmK_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true)
    (htab2 : l2mLhOK W.R W.Lh W.Ll = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {a : Binary64} (fa : Fin64 a)
    (ha0 : 1 / 2 ^ 26 ≤ val a) (ha1 : val a ≤ 1 - 1 / 2 ^ 53) :
    Fin64 (atmK m W a) ∧ |val (atmK m W a) - Real.artanh (val a)| ≤ ulp (Real.artanh (val a)) := by
  obtain ⟨fq, fql, hq0, hql, ht⟩ := atmT_spec m fa ha0 ha1
  set A := val a
  set q := val (atmT m a).1
  set ql := val (atmT m a).2
  have hA0 : 0 ≤ A := le_trans (by norm_num) ha0
  have hA1 : A < 1 := by linarith only [ha1]
  have hD : 0 < 1 - A := by linarith only [hA1]
  set t := (1 + A) / (1 - A) with htd
  have ht2 : 1 + 2 * A ≤ t := by
    rw [htd, le_div_iff₀ hD]; nlinarith only [hA0]
  have ht54 : t ≤ 2 ^ 54 := by
    rw [htd, div_le_iff₀ hD]; linarith only [ha1]
  have hTL : 1 / 2 ^ 26 ≤ Real.log t := ha0.trans (log_atanhT_ge hA0 hA1)
  have hT : Real.log t ≤ 38 := by
    have k := Real.log_le_log (by linarith only [ht2, hA0]) ht54
    rw [Real.log_pow] at k
    have := Mathri.Real.log2_lt
    push_cast at k; linarith only [k, this]
  -- `q ≥ 1 + 2^-26`
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  obtain ⟨l1, l2⟩ := abs_le.1 hql
  have hq1 : 1 + 1 / 2 ^ 26 ≤ q := by
    have : t / 2 ^ 96 ≤ t / 2 ^ 60 := by
      have := ht2; apply div_le_div_of_nonneg_left (by linarith only [ht2, hA0]) (by norm_num)
        (by norm_num)
    linarith only [t1, l2, this, ht2, ha0, ht54, hq0]
  have hLq : 1 / 2 ^ 27 ≤ Real.log q := by
    have k := Real.one_sub_inv_le_log_of_pos (lt_of_lt_of_le (by norm_num) hq1)
    have : q⁻¹ ≤ (1 + 1 / 2 ^ 26)⁻¹ := inv_anti₀ (by norm_num) hq1
    have e : (1 + 1 / 2 ^ 26 : ℝ)⁻¹ ≤ 1 - 1 / 2 ^ 27 := by norm_num
    linarith only [k, this, e]
  obtain ⟨fy, ey⟩ := lnDDM_spec hI hP htab2 hm fq fql (by linarith only [hq1]) hql hLq
    (T := t) (by
      have : t / 2 ^ 96 ≤ t / 2 ^ 90 :=
        div_le_div_of_nonneg_left (by linarith only [ht2, hA0]) (by norm_num) (by norm_num)
      exact ht.trans this)
  set y := lnDDM m W (atmT m a).1 (atmT m a).2
  set L := Real.log t
  -- `y ≥ 2^-27`
  have hu : ulp L ≤ 2 ^ ((6 : ℤ) - 53) :=
    ulp_le_of_lt (by linarith only [hTL]) (by norm_num) (by
      rw [abs_of_pos (by linarith only [hTL])]; norm_num; linarith only [hT])
  have hu' : (2 : ℝ) ^ ((6 : ℤ) - 53) = 1 / 2 ^ 47 := by norm_num
  rw [hu'] at hu
  obtain ⟨y1, y2⟩ := abs_le.1 ey
  have hy1 : 1 / 2 ^ 27 ≤ val y := by linarith only [y1, hu, hTL]
  have hy2 : val y ≤ 39 := by linarith only [y2, hu, hT]
  -- the halving
  obtain ⟨fh, vh⟩ := atanh_half_spec
  have hy0 : 0 < val y := lt_of_lt_of_le (by norm_num) hy1
  have b1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val y| :=
    le_trans (by norm_num : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 27) (by rw [abs_of_pos hy0]; exact hy1)
  have b2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val y * 2 ^ (-1 : ℤ)| := by
    rw [abs_of_pos (mul_pos hy0 (by norm_num))]
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 27 * 2 ^ (-1 : ℤ) := by norm_num
    exact this.trans (mul_le_mul_of_nonneg_right hy1 (by norm_num))
  obtain ⟨fm, vm⟩ := mulM_spec m fy fh (by
    rw [vh, abs_of_pos (mul_pos hy0 (by norm_num))]
    have : val y * 2 ^ (-1 : ℤ) ≤ 39 := by
      have := mul_le_mul_of_nonneg_right hy2 (by norm_num : (0 : ℝ) ≤ 2 ^ (-1 : ℤ))
      norm_num at this ⊢; linarith only [this]
    exact this.trans (by norm_num))
  rw [vh, roundAtM_mul_two_zpow m (-1) b1 b2, roundAtM_of_onGrid m (onGrid_val fy),
    zpow_neg_one, ← div_eq_mul_inv] at vm
  have hdef : atmK m W a = ExecFloat.Binary.mul y (d64 wHalfAt) m := rfl
  rw [hdef, artanh_half hA0 hA1]
  refine ⟨fm, ?_⟩
  rw [vm]
  have hL1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |L / 2| := by
    rw [abs_of_pos (by linarith only [hTL])]
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 27 := by norm_num
    linarith only [this, hTL]
  have hu2 := ulp_mul_two_zpow (v := L / 2) 1 hL1 (by
    rw [zpow_one, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    refine le_trans hL1 ?_
    rw [abs_of_pos (by linarith only [hTL]), abs_of_pos (by linarith only [hTL])]
    linarith only [hTL])
  rw [zpow_one, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hu2
  rw [show val y / 2 - L / 2 = (val y - L) / 2 by ring, abs_div, abs_two]
  linarith only [ey, hu2]

set_option maxRecDepth 8000 in
/-- **Faithful in round-down, round-up and round-toward-zero** on `|x| < 1`. -/
theorem atm_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true)
    (htab2 : l2mLhOK W.R W.Lh W.Ll = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hx : Fin64 x)
    (hx1 : |val x| < 1) :
    Fin64 (atmF m W x) ∧ |val (atmF m W x) - Real.artanh (val x)| ≤ ulp (Real.artanh (val x)) := by
  unfold atmF
  rw [sp64_absW]
  have hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000 := by
    by_contra h
    push Not at h
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := le_trans (by norm_num) h
    obtain ⟨-, -, -, hv⟩ := sp64_abs hx hn
    have := sp64_le (a := F64.wOne64) (c := ExecFloat.Binary.toNatBits x % 2 ^ 63)
      (by unfold F64.wOne64; norm_num) (by unfold F64.wOne64; omega)
    rw [sp64_wa_one, ← hv] at this
    linarith only [this, hx1]
  split_ifs with h2
  · have := sp64_abs_le_of hx (c := 0x3e50000000000000) (by norm_num) h2
    rw [sp64_wa_as, max_eq_left (by norm_num)] at this
    have k := rel_ulp64 (atanh_tiny_abs this)
    rw [zpow_zero, one_mul] at k
    exact ⟨hx, k⟩
  · have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    obtain ⟨fa, ta, va, -⟩ := sp64_abs hx hn
    rw [sp64_absW] at fa ta va
    have hk := atmK_spec hI hP htab2 hm fa
      (by rw [va, ← sp64_wa_as]; exact sp64_le (by norm_num) (by omega))
      (by rw [va, ← atanh_wa_lt1]; exact sp64_le hn (by omega))
    rw [va] at hk
    have := sp64_odd artanh_odd hx hn hk.1 hk.2
    rw [zpow_zero, one_mul] at this
    exact this

end Mathri.Asinh
