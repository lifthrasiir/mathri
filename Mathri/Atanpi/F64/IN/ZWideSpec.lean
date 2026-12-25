/-
The kernel of the binary64 `atanpi_in` beyond the table (`Mathri.Atanpi.ap64KY`) as a binary64 program:
finite results, `s + L` within `2^-68` of `arctan(a)/π`, relative (`ap64KY_spec`), for `255 ≤ a ≤ 2^53` by the
steps of `ap64KZ_spec` on the quotient `-1/a` (`big_red`) over `1/2`.
-/
module

public import Mathri.Atanpi.F64.IN.ZWideFn
public import Mathri.Atan.F64.CR.ZTest
public import Mathri.Atanpi.Spec
import Mathri.Atan.F64.CR.ZRed
import Mathri.Atan.F64.CoreW
import Mathri.Atan.F64.RedEFT
import Mathri.Atanpi.F64.MulReal
import Mathri.Atan.F64.FnEval
import Mathri.Atan.F64.SpecWord
import Mathri.Atanpi.F64.CR.ZKerF
import Mathri.Atanpi.F64.CR.ZKerR
import Mathri.Atanpi.F64.CR.ZTab
import Mathri.Atanpi.F64.CR.ZData
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats

set_option exponentiation.threshold 2000

/-- **The reduction**: `z ≈ -1/a` and its residue, `r ≈ -(z·a + 1)`, `R ≈ 1/a`. -/
private theorem big_red {a z R r : ℝ} (h0 : 255 ≤ a) (h1 : a ≤ 2 ^ 53)
    (ez : |z - -1 / a| ≤ u * |-1 / a| + η) (eR : |R - 1 / a| ≤ u * |1 / a| + η)
    (er : |r - (-z * a + -1)| ≤ u * |-z * a + -1| + η) :
    |z - -1 / a| ≤ |-1 / a| / 2 ^ 50 + 1 / 2 ^ 200 ∧ |r| ≤ 1 ∧
      |z + R * r - -1 / a| ≤ |-1 / a| / 2 ^ 97 + 1 / 2 ^ 160 := by
  replace ez := weaken_η ez; replace eR := weaken_η eR; replace er := weaken_η er
  have a0 : 0 < a := by linarith only [h0]
  obtain ⟨q, hq⟩ : ∃ q, 1 / a = q := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [← hq]; positivity
  have aq : a * q = 1 := by rw [← hq]; field_simp
  have en : -1 / a = -q := by rw [← hq]; ring
  rw [en, abs_neg, abs_of_pos q0] at ez
  rw [hq, abs_of_pos q0] at eR
  rw [en, abs_neg, abs_of_pos q0]
  obtain ⟨d, hd⟩ : ∃ d, z - -q = d := ⟨_, rfl⟩
  rw [hd] at ez ⊢
  have eX : -z * a + -1 = -(a * d) := by rw [← hd]; linear_combination aq
  rw [eX] at er
  have kd : |-(a * d)| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 147 := by
    rw [abs_neg, abs_mul, abs_of_pos a0]
    have k1 := mul_le_mul_of_nonneg_left ez a0.le
    linarith only [k1, aq, h1]
  have kr := abs_le_of_sub er
  have kr' : |r| ≤ 1 / 2 ^ 52 := by linarith only [kr, kd]
  refine ⟨by linarith only [ez, q0], by linarith only [kr'], ?_⟩
  rw [show z + R * r - -q = (R - q) * r + q * (r - -(a * d)) by
    rw [← hd]; linear_combination (-(z + q)) * aq]
  have t := abs_add_le ((R - q) * r) (q * (r - -(a * d)))
  have m1 := pm eR kr'
  have m2 := pm (show |q| ≤ q by rw [abs_of_pos q0])
    (er.trans (show _ ≤ 1 / 2 ^ 105 by linarith only [kd]))
  linarith only [t, m1, m2, q0]

/-- **The kernel from `255` to `2^53`**. -/
private theorem big_spec {a : Binary64} (fa : Fin64 a) (h0 : 255 ≤ val a) (h1 : val a ≤ 2 ^ 53) :
    ZNear (1 / 2 ^ 68) (ap64KK (d64 wHalf64) (d64 wZero64) (d64 wMOneW) a (d64 wZero64)).1
        (ap64KK (d64 wHalf64) (d64 wZero64) (d64 wMOneW) a (d64 wZero64)).2 (atanpiR (val a)) ∧
      |val (ap64KK (d64 wHalf64) (d64 wZero64) (d64 wMOneW) a (d64 wZero64)).2| ≤ |atanpiR (val a)| / 2 ^ 15 := by
  obtain ⟨fz, vz⟩ := sp64_zero64
  obtain ⟨f1, v1⟩ := Atan.wOne64_spec
  obtain ⟨fh, vh⟩ : Fin64 (d64 wHalf64) ∧ val (d64 wHalf64) = 1 / 2 := by
    obtain ⟨f, v⟩ := of_decodes (w := wHalf64) (q := 1 / 2) (by decide +kernel)
    exact ⟨f, by rw [show val (d64 wHalf64) = _ from v]; norm_num⟩
  obtain ⟨fm, vm⟩ : Fin64 (d64 wMOneW) ∧ val (d64 wMOneW) = -1 := by
    obtain ⟨f, v⟩ := of_decodes (w := wMOneW) (q := -1) (by decide +kernel)
    exact ⟨f, by rw [show val (d64 wMOneW) = _ from v]; norm_num⟩
  have a0 : 0 < val a := by linarith only [h0]
  have haa : |val a| ≤ 2 ^ 53 := by rw [abs_of_pos a0]; exact h1
  have hb : 1 / 2 ≤ val a := by linarith only [h0]
  unfold ap64KK
  dsimp only
  generalize d64 wOne64 = one at *
  generalize d64 wZero64 = zero at *
  generalize d64 wHalf64 = Th at *
  generalize d64 wMOneW = m at *
  -- the reduction
  obtain ⟨gzh, ez, bz⟩ := rn_div fm fa (A := 1) (by rw [vm]; norm_num) hb (by norm_num)
  obtain ⟨gR, eR, aR⟩ := rn_div f1 fa (A := 1) (by rw [v1]; norm_num) hb (by norm_num)
  rw [vm] at ez
  rw [v1] at eR
  generalize m / a = zh at *
  generalize one / a = R at *
  obtain ⟨gr1, er1, br1⟩ := rn_fma (neg_fin gzh) fa fm (A := 5)
    (by rw [val_neg gzh, abs_neg]; exact bz.trans (by norm_num)) haa (C := 1) (by rw [vm]; norm_num) (by norm_num)
  rw [val_neg gzh, vm] at er1
  generalize ExecFloat.Binary.fma (-zh) a m = r1 at *
  obtain ⟨gr, -, -⟩ := rn_fma (neg_fin gzh) fz gr1 (A := 5)
    (by rw [val_neg gzh, abs_neg]; exact bz.trans (by norm_num)) (B := 1) (by rw [vz]; norm_num) br1 (by norm_num)
  have vr : val (ExecFloat.Binary.fma (-zh) zero r1) = val r1 := by
    rw [fma_val gr, vz, mul_zero, zero_add]; exact roundAt_of_onGrid (onGrid_val gr1)
  rw [← vr] at er1
  generalize ExecFloat.Binary.fma (-zh) zero r1 = r at *
  obtain ⟨hz, ar, hzz⟩ := big_red h0 h1 ez eR er1
  have hHq : |-1 / val a| ≤ 1 / 255 := by
    rw [abs_div, abs_neg, abs_one, abs_of_pos a0]; exact one_div_le_one_div_of_le (by norm_num) h0
  have hz1 : |val zh| ≤ 1 / 127 := by have := abs_le_of_sub hz; linarith only [this, hHq]
  obtain ⟨-, i0, i1⟩ := ip_close
  obtain ⟨fP, fT, bP, bT, hc, hcb⟩ := ap64ZP_spec gzh hz1
  generalize ap64ZP (zh * zh) = P at *
  generalize zh * (zh * zh) = T at *
  obtain ⟨fK, fKl, bK, bKl, hK⟩ := ap64_K
  generalize d64 wIPh = K at *
  generalize d64 wIPl = Kl at *
  -- `ph`, `pl`
  obtain ⟨fph, eph, bph⟩ := rn_mul gzh fK hz1 bK (by norm_num)
  have hphT : |val (zh * K)| ≤ val Th / 4 := by
    have k1 := abs_le_of_sub (weaken_η eph)
    have k2 := pm hz1 bK
    rw [vh]
    linarith only [k1, k2]
  obtain ⟨fpl, epl, bpl⟩ := rn_fma gzh fK (neg_fin fph) hz1 bK
    (C := 4) (by rw [val_neg fph, abs_neg]; exact bph.trans (by norm_num)) (by norm_num)
  rw [val_neg fph, ← sub_eq_add_neg] at epl
  -- Fast2Sum
  obtain ⟨fs1, fs2, vs1, vsum⟩ := f2s_spec fh fph (by rw [vh]; norm_num) (by rw [vh]; norm_num) hphT
  generalize ExecFloat.Binary.fma zh K (-(zh * K)) = pl at *
  have hs2 : |val (a64F2S Th (zh * K)).2| ≤ 1 / 2 ^ 52 := by
    have h1 := rn_err (val Th + val (zh * K))
    have h2 := abs_le.1 hphT
    rw [vh] at h2
    rw [← vs1, abs_of_nonneg (show 0 ≤ val Th + val (zh * K) by rw [vh]; linarith only [h2.1])] at h1
    rw [show val (a64F2S Th (zh * K)).2 =
      -(val (a64F2S Th (zh * K)).1 - (val Th + val (zh * K))) by linarith only [vsum], abs_neg]
    rw [vh] at h1 ⊢
    linarith only [h1, h2.2]
  have hTla : |val zero| ≤ 1 / 2 ^ 52 := by rw [vz]; norm_num
  -- the low part
  obtain ⟨f0, e0, b0⟩ := rn_fma gzh fKl fz hz1 bKl hTla (by norm_num)
  obtain ⟨fl, el, bl⟩ := rn_add f0 fpl b0 bpl (by norm_num)
  obtain ⟨fk, ek, bk⟩ := rn_mul gR fK aR bK (by norm_num)
  obtain ⟨fr1, e1, br1⟩ := rn_fma fk gr fl bk ar bl (by norm_num)
  obtain ⟨fr2, e2, br2⟩ := rn_fma fT fP fr1 bT bP br1 (by norm_num)
  obtain ⟨fL, e3, -⟩ := rn_add fr2 fs2 br2 hs2 (by norm_num)
  -- the real numbers
  have hsub : Real.arctan (val a) - Real.pi / 2 = Real.arctan (-1 / val a) := by
    rw [show -1 / val a = -(val a)⁻¹ by rw [neg_div, one_div], Real.arctan_neg, Real.arctan_inv_of_pos a0]
    ring
  have hA0 : 1 ≤ Real.arctan (val a) := by
    have k := abs_le.1 ((Mathri.Real.abs_arctan_le (-1 / val a)).trans hHq)
    linarith only [hsub, k.1, Real.pi_gt_d2]
  have hA1 : Real.arctan (val a) ≤ 8 / 5 := by
    have := Real.arctan_lt_pi_div_two (val a); linarith only [this, Real.pi_lt_d2]
  have hκ : Real.pi / 2 * (1 / Real.pi) = 1 / 2 := by field_simp
  obtain ⟨hE, hL⟩ := kp_realH i0 i1 hK bKl (by linarith only [hA0]) (H := -1 / val a)
    (by linarith only [hHq, hA0]) (hHq.trans (by norm_num)) hsub
    (Th := val Th) (Tl := val zero) (by rw [hκ, vh, vz]; norm_num; positivity) hTla hz1 hz hzz
    (ar.trans (by norm_num)) hc hcb eph epl vsum hs2 e0 el ek e1 e2 e3
  have hR : atanpiR (val a) = Real.arctan (val a) * (1 / Real.pi) := by
    unfold atanpiR; ring
  have hAκ : 1 / 2 ^ 11 ≤ Real.arctan (val a) * (1 / Real.pi) := by
    have := mul_le_mul hA0 i0 (by norm_num) (by linarith only [hA0]); linarith only [this]
  have hAκ1 : Real.arctan (val a) * (1 / Real.pi) ≤ 1 := by
    have := mul_le_mul hA1 i1 (by linarith only [i0]) (by norm_num); linarith only [this]
  rw [hR]
  have hA : |Real.arctan (val a) * (1 / Real.pi)| = Real.arctan (val a) * (1 / Real.pi) :=
    abs_of_nonneg (by linarith only [hAκ])
  refine ⟨⟨fs1, fL, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> rw [hA]
  · exact hE
  · linarith only [hL, hAκ]
  · linarith only [hAκ]
  · linarith only [hAκ1]
  · exact hL

/-- **The kernel from the table's start to `2^53`**. -/
theorem ap64KY_spec {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 56 ≤ val a) (h1 : val a ≤ 2 ^ 53)
    (hb : ¬ (bits64 a).toNat < wTay2) :
    ZNear (1 / 2 ^ 68) (ap64KY F64.CR.ZData.Th F64.CR.ZData.Tl a).1
        (ap64KY F64.CR.ZData.Th F64.CR.ZData.Tl a).2 (atanpiR (val a)) ∧
      |val (ap64KY F64.CR.ZData.Th F64.CR.ZData.Tl a).2| ≤ |atanpiR (val a)| / 2 ^ 15 := by
  unfold ap64KY
  by_cases h : (bits64 a).toNat < 0x406fe00000000000
  · rw [ite_eq_left h]; exact ap64KZ_spec fa h0 hb h
  · rw [ite_eq_right h]
    refine big_spec fa ?_ h1
    obtain ⟨hn, -, hv⟩ := a64_word_pos fa h0
    rw [sp64_bits] at h
    rw [hv]
    refine le_trans ?_ (sp64_le (a := 0x406fe00000000000) (by norm_num) (not_lt.1 h))
    unfold wordAbs; norm_num

end Mathri.Atanpi
