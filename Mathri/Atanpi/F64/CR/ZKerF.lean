/-
The first stage of the two-stage binary64 `atanpi` (`Mathri.Atanpi.ap64KZ`, `ap64KZ0`) as a binary64
program: the reduction of `Mathri.Atan.a64ZRed`, the polynomial (`Mathri.Atan.kz_polyK`), the exact
Fast2Sum (`Mathri.Atan.f2s_spec`) and `Mathri.Atanpi.kp_real`: `s + L` is within `2^-68` of
`arctan(a)/π`, relative (`ap64KZ_spec`), and within `2^-64` below the table (`ap64KZ0_spec`), as the
rounding tests ask.
-/
module

public import Mathri.Atanpi.F64.CR.ZFn
public import Mathri.Atanpi.Spec
import Mathri.Atanpi.F64.CR.ZKerR
import Mathri.Atanpi.F64.CR.ZTab
import Mathri.Atanpi.F64.MulReal
import Mathri.Atan.F64.CR.XKerR
import Mathri.Atan.F64.CR.ZKerR
import Mathri.Atan.F64.CR.ZRed
import Mathri.Atan.F64.RedEFT
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64 Mathri.Atan FloatLib.Floats

set_option exponentiation.threshold 2000

/-- A coefficient word near `(1/π)·c`. -/
private def Coef (w : ℕ) (c : ℚ) : Prop :=
  Fin64 (d64 w) ∧ |val (d64 w) - 1 / Real.pi * c| ≤ 1 / 2 ^ 55 ∧ |val (d64 w)| ≤ 1

private theorem coef {w : ℕ} {q c : ℚ} (h : decodes w q = true)
    (hb : |q - piQ * c| ≤ 1 / 2 ^ 56) (hc : |c| ≤ 1) : Coef w c := by
  obtain ⟨f, v⟩ := of_decodes h
  have hb' : |(q : ℝ) - piQ * c| ≤ 1 / 2 ^ 56 := by
    have := (Rat.cast_le (K := ℝ)).2 hb; push_cast at this; exact this
  have hc' : |(c : ℝ)| ≤ 1 := by
    have := (Rat.cast_le (K := ℝ)).2 hc; push_cast at this; exact this
  have k := pm piQ_near hc'
  obtain ⟨-, i0, i1⟩ := ip_close
  have e : |(q : ℝ) - 1 / Real.pi * c| ≤ 1 / 2 ^ 55 := by
    rw [show (q : ℝ) - 1 / Real.pi * c = (q - piQ * c) + (piQ - 1 / Real.pi) * c by ring]
    have := abs_add_le ((q : ℝ) - piQ * c) ((piQ - 1 / Real.pi) * c)
    linarith only [this, hb', k]
  refine ⟨f, by rw [v]; exact e, ?_⟩
  rw [v]
  have k2 : |1 / Real.pi * (c : ℝ)| ≤ 319 / 1000 * 1 :=
    pm (by rw [abs_of_pos (by positivity)]; exact i1) hc'
  have := abs_le_of_sub e; linarith only [this, k2]

private theorem c3 : Coef F64.CR.ZData.wC3 (-1 / 3) := coef (q := -1911387046407553 / 2 ^ 54)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c5 : Coef F64.CR.ZData.wC5 (1 / 5) := coef (q := 4587328911378127 / 2 ^ 56)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c7 : Coef F64.CR.ZData.wC7 (-1 / 7) := coef (q := -6553327016254467 / 2 ^ 57)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem c9 : Coef F64.CR.ZData.wC9 (1 / 9) := coef (q := 2548516061876737 / 2 ^ 56)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem kh : Fin64 (d64 wIPh) ∧ val (d64 wIPh) = 5734161139222659 / 2 ^ 54 := by
  have := of_decodes (w := wIPh) (q := 5734161139222659 / 2 ^ 54) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; push_cast; ring⟩

private theorem kl : Fin64 (d64 wIPl) ∧ val (d64 wIPl) = -3193047846271019 / 2 ^ 107 := by
  have := of_decodes (w := wIPl) (q := -3193047846271019 / 2 ^ 107) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; push_cast; ring⟩

/-- The coefficients over `π`. -/
theorem ap64_coef :
    (Fin64 (d64 F64.CR.ZData.wC3) ∧ |val (d64 F64.CR.ZData.wC3) - 1 / Real.pi * (-1 / 3)| ≤ 1 / 2 ^ 55) ∧
    (Fin64 (d64 F64.CR.ZData.wC5) ∧ |val (d64 F64.CR.ZData.wC5) - 1 / Real.pi * (1 / 5)| ≤ 1 / 2 ^ 55) ∧
    (Fin64 (d64 F64.CR.ZData.wC7) ∧ |val (d64 F64.CR.ZData.wC7) - 1 / Real.pi * (-1 / 7)| ≤ 1 / 2 ^ 55) ∧
    (Fin64 (d64 F64.CR.ZData.wC9) ∧ |val (d64 F64.CR.ZData.wC9) - 1 / Real.pi * (1 / 9)| ≤ 1 / 2 ^ 55) := by
  obtain ⟨f3, h3, -⟩ := c3
  obtain ⟨f5, h5, -⟩ := c5
  obtain ⟨f7, h7, -⟩ := c7
  obtain ⟨f9, h9, -⟩ := c9
  push_cast at h3 h5 h7 h9
  exact ⟨⟨f3, h3⟩, ⟨f5, h5⟩, ⟨f7, h7⟩, ⟨f9, h9⟩⟩

/-- `1/π` as a double-double. -/
theorem ap64_K : Fin64 (d64 wIPh) ∧ Fin64 (d64 wIPl) ∧ |val (d64 wIPh)| ≤ 1 / 3 ∧
    |val (d64 wIPl)| ≤ 1 / 2 ^ 54 ∧ |val (d64 wIPh) + val (d64 wIPl) - 1 / Real.pi| ≤ 1 / 2 ^ 100 := by
  obtain ⟨fK, vK⟩ := kh
  obtain ⟨fKl, vKl⟩ := kl
  refine ⟨fK, fKl, ?_, ?_, by rw [vK, vKl]; exact ipz_close⟩
  · rw [vK]; norm_num [abs_of_pos]
  · rw [vKl, abs_le]; constructor <;> norm_num

/-- The polynomial on `S = RN(z·z)`, times `T = RN(z·S)`. -/
theorem ap64ZP_spec {z : Binary64} (fz : Fin64 z) (hz : |val z| ≤ 1 / 127) :
    Fin64 (ap64ZP (z * z)) ∧ Fin64 (z * (z * z)) ∧ |val (ap64ZP (z * z))| ≤ 64 ∧
      |val (z * (z * z))| ≤ 4 ∧
      |val (z * (z * z)) * val (ap64ZP (z * z)) - 1 / Real.pi * (Real.arctan (val z) - val z)| ≤
        |val z| * (val z * val z) / 2 ^ 51 + 1 / 2 ^ 190 ∧
      |val (z * (z * z)) * val (ap64ZP (z * z))| ≤
        |val z| * (val z * val z) * (3335 / 10000) + 1 / 2 ^ 190 := by
  obtain ⟨f3, h3, b3⟩ := c3
  obtain ⟨f5, h5, b5⟩ := c5
  obtain ⟨f7, h7, b7⟩ := c7
  obtain ⟨f9, h9, b9⟩ := c9
  push_cast at h3 h5 h7 h9
  obtain ⟨-, i0, i1⟩ := ip_close
  obtain ⟨fS, eS, bS⟩ := rn_mul fz fz hz hz (by norm_num)
  obtain ⟨fT, eT, bT⟩ := rn_mul fz fS hz bS (by norm_num)
  obtain ⟨fS2, eS2, bS2⟩ := rn_mul fS fS bS bS (by norm_num)
  obtain ⟨f97, e97, b97⟩ := rn_fma fS f9 f7 bS b9 b7 (by norm_num)
  obtain ⟨f53, e53, b53⟩ := rn_fma fS f5 f3 bS b5 b3 (by norm_num)
  obtain ⟨fP, eP, bP⟩ := rn_fma fS2 f97 f53 bS2 b97 b53 (by norm_num)
  obtain ⟨hc, hcb⟩ := kz_polyK (κ := 1 / Real.pi) (by linarith only [i0]) (by linarith only [i1])
    hz h3 h5 h7 h9 eS eT eS2 e97 e53 eP
  exact ⟨fP, fT, bP.trans (by norm_num), bT.trans (by norm_num), hc, hcb⟩

set_option maxHeartbeats 1000000 in
/-- **The first stage** on the table, for `2^-8·(1 + 2^-7) ≤ a < 255`. -/
theorem ap64KZ_spec {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 56 ≤ val a)
    (hb : ¬ (bits64 a).toNat < wTay2) (hb1 : (bits64 a).toNat < wX255) :
    ZNear (1 / 2 ^ 68) (ap64KZ F64.CR.ZData.Th F64.CR.ZData.Tl a).1
        (ap64KZ F64.CR.ZData.Th F64.CR.ZData.Tl a).2 (atanpiR (val a)) ∧
      |val (ap64KZ F64.CR.ZData.Th F64.CR.ZData.Tl a).2| ≤ |atanpiR (val a)| / 2 ^ 15 := by
  obtain ⟨k, hk, ft, htv, hidx, hQt, hg, ht0, ht1, hQ0, hq1⟩ := a64TWX_spec fa h0 hb hb1
  obtain ⟨fTh, fTl, -, hTl, hTab⟩ := piSlot_spec hk (F64.CR.ZData.slots hk)
  have eH : a64Tab F64.CR.ZData.Th ((a64TW a - BitVec.ofNat 64 wT02) >>> 46) =
      d64 (F64.CR.ZData.Th.getD k 0).toNat := hidx _ F64.CR.ZData.lenH
  have eL : a64Tab F64.CR.ZData.Tl ((a64TW a - BitVec.ofNat 64 wT02) >>> 46) =
      d64 (F64.CR.ZData.Tl.getD k 0).toNat := hidx _ F64.CR.ZData.lenL
  dsimp only [ap64KZ]
  rw [eH, eL]
  generalize d64 (F64.CR.ZData.Th.getD k 0).toNat = Th at *
  generalize d64 (F64.CR.ZData.Tl.getD k 0).toNat = Tl at *
  rw [← htv] at hQt hg ht0 ht1 hTab
  generalize d64 (a64TW a).toNat = t at *
  obtain ⟨gzh, gR, gr, aR, ar, hz, hzz⟩ := a64ZRed fa ft hQ0 hq1 hQt hg ht0 ht1
  change ZNear _ (a64F2S Th (a64ZH a t * _)).1 (ExecFloat.Binary.fma (a64ZH a t * (a64ZH a t * a64ZH a t))
    (ap64ZP (a64ZH a t * a64ZH a t)) (ExecFloat.Binary.fma (a64ZR a t * _) (a64ZRes a t)
      (ExecFloat.Binary.fma (a64ZH a t) _ Tl +
        ExecFloat.Binary.fma (a64ZH a t) _ (-(a64ZH a t * _)))) +
      (a64F2S Th (a64ZH a t * _)).2) _ ∧
    |val (ExecFloat.Binary.fma (a64ZH a t * (a64ZH a t * a64ZH a t))
    (ap64ZP (a64ZH a t * a64ZH a t)) (ExecFloat.Binary.fma (a64ZR a t * d64 wIPh) (a64ZRes a t)
      (ExecFloat.Binary.fma (a64ZH a t) (d64 wIPl) Tl +
        ExecFloat.Binary.fma (a64ZH a t) (d64 wIPh) (-(a64ZH a t * d64 wIPh)))) +
      (a64F2S Th (a64ZH a t * d64 wIPh)).2)| ≤ _
  generalize a64ZRes a t = r at *
  generalize a64ZR a t = R at *
  generalize a64ZH a t = zh at *
  obtain ⟨-, i0, i1⟩ := ip_close
  obtain ⟨hTh0, hTh1, hzT, hz1, hA0, hA1⟩ := kp_pre i0 i1 hQ0 hQt hTab hTl hz
  obtain ⟨fP, fT, bP, bT, hc, hcb⟩ := ap64ZP_spec gzh hz1
  generalize ap64ZP (zh * zh) = P at *
  generalize zh * (zh * zh) = T at *
  obtain ⟨fK, vK⟩ := kh
  obtain ⟨fKl, vKl⟩ := kl
  have hK : |val (d64 wIPh) + val (d64 wIPl) - 1 / Real.pi| ≤ 1 / 2 ^ 100 := by
    rw [vK, vKl]; exact ipz_close
  have bK : |val (d64 wIPh)| ≤ 1 / 3 := by rw [vK]; norm_num [abs_of_pos]
  have bKl : |val (d64 wIPl)| ≤ 1 / 2 ^ 54 := by
    rw [vKl, abs_le]; constructor <;> norm_num
  generalize d64 wIPh = K at *
  generalize d64 wIPl = Kl at *
  -- `ph`, `pl`
  obtain ⟨fph, eph, bph⟩ := rn_mul gzh fK hz1 bK (by norm_num)
  have hphT : |val (zh * K)| ≤ val Th / 4 := by
    have k1 := abs_le_of_sub (weaken_η eph)
    have k2 := pm hzT bK
    linarith only [k1, k2, hTh0]
  obtain ⟨fpl, epl, bpl⟩ := rn_fma gzh fK (neg_fin fph) hz1 bK
    (C := 4) (by rw [val_neg fph, abs_neg]; exact bph.trans (by norm_num)) (by norm_num)
  rw [val_neg fph, ← sub_eq_add_neg] at epl
  -- Fast2Sum
  obtain ⟨fs1, fs2, vs1, vsum⟩ := f2s_spec fTh fph hTh0 (by linarith only [hTh1]) hphT
  generalize ExecFloat.Binary.fma zh K (-(zh * K)) = pl at *
  have hs2 : |val (a64F2S Th (zh * K)).2| ≤ 1 / 2 ^ 52 := by
    have h1 := rn_err (val Th + val (zh * K))
    have h2 := abs_le.1 hphT
    rw [← vs1, abs_of_nonneg (show 0 ≤ val Th + val (zh * K) by linarith only [h2.1, hTh0])] at h1
    rw [show val (a64F2S Th (zh * K)).2 =
      -(val (a64F2S Th (zh * K)).1 - (val Th + val (zh * K))) by linarith only [vsum], abs_neg]
    linarith only [h1, h2.2, hTh1]
  have hTla : |val Tl| ≤ 1 / 2 ^ 52 := by linarith only [hTl, hTh1]
  -- the low part
  obtain ⟨f0, e0, b0⟩ := rn_fma gzh fKl fTl hz1 bKl hTla (by norm_num)
  obtain ⟨fl, el, bl⟩ := rn_add f0 fpl b0 bpl (by norm_num)
  obtain ⟨fk, ek, bk⟩ := rn_mul gR fK aR bK (by norm_num)
  obtain ⟨fr1, e1, br1⟩ := rn_fma fk gr fl bk ar bl (by norm_num)
  obtain ⟨fr2, e2, br2⟩ := rn_fma fT fP fr1 bT bP br1 (by norm_num)
  obtain ⟨fL, e3, -⟩ := rn_add fr2 fs2 br2 hs2 (by norm_num)
  obtain ⟨hE, hL⟩ := kp_real i0 i1 hK bKl hQ0 hQt hTab hTla hz1 hz hzz ar hc hcb eph epl vsum hs2
    e0 el ek e1 e2 e3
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

/-- **The first stage below the table**, for `2^-122 ≤ a ≤ 1/252`. -/
theorem ap64KZ0_spec {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 122 ≤ val a)
    (h1 : val a ≤ 1 / 252) :
    ZNear (1 / 2 ^ 64) (ap64KZ0 a).1 (ap64KZ0 a).2 (atanpiR (val a)) ∧
      |val (ap64KZ0 a).2| ≤ |atanpiR (val a)| / 2 ^ 15 := by
  dsimp only [ap64KZ0]
  have hq0 : 0 < val a := lt_of_lt_of_le (by positivity) h0
  have hz1 : |val a| ≤ 1 / 127 := by rw [abs_of_pos hq0]; linarith only [h1]
  obtain ⟨-, i0, i1⟩ := ip_close
  obtain ⟨fP, fT, bP, bT, hc, hcb⟩ := ap64ZP_spec fa hz1
  generalize ap64ZP (a * a) = P at *
  generalize a * (a * a) = T at *
  obtain ⟨fK, vK⟩ := kh
  obtain ⟨fKl, vKl⟩ := kl
  have hK : |val (d64 wIPh) + val (d64 wIPl) - 1 / Real.pi| ≤ 1 / 2 ^ 100 := by
    rw [vK, vKl]; exact ipz_close
  have bK : |val (d64 wIPh)| ≤ 1 / 3 := by rw [vK]; norm_num [abs_of_pos]
  have bKl : |val (d64 wIPl)| ≤ 1 / 2 ^ 54 := by
    rw [vKl, abs_le]; constructor <;> norm_num
  obtain ⟨fs, es, bs⟩ := rn_mul fa fK hz1 bK (by norm_num)
  obtain ⟨ff, ef, bf⟩ := rn_fma fa fK (neg_fin fs) hz1 bK
    (C := 4) (by rw [val_neg fs, abs_neg]; exact bs.trans (by norm_num)) (by norm_num)
  rw [val_neg fs, ← sub_eq_add_neg] at ef
  obtain ⟨fl, el, bl⟩ := rn_fma fa fKl ff hz1 bKl bf (by norm_num)
  obtain ⟨fL, e, -⟩ := rn_fma fT fP fl bT bP bl (by norm_num)
  obtain ⟨hE, hL, hA⟩ := kp_real0 i0 i1 hK bKl h0 h1 hc hcb es ef el e
  have hR : atanpiR (val a) = Real.arctan (val a) * (1 / Real.pi) := by
    unfold atanpiR; ring
  rw [hR]
  have hA' : |Real.arctan (val a) * (1 / Real.pi)| = Real.arctan (val a) * (1 / Real.pi) :=
    abs_of_nonneg (le_trans (by positivity) hA)
  have k := pm ((Mathri.Real.abs_arctan_le (val a)).trans hz1)
    (show |1 / Real.pi| ≤ 1 by rw [abs_of_pos (by positivity)]; linarith only [i1])
  rw [hA'] at k
  refine ⟨⟨fs, fL, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> rw [hA']
  · exact hE
  · linarith only [hL, hA]
  · exact le_trans (by norm_num) hA
  · linarith only [k]
  · exact hL

end Mathri.Atanpi
