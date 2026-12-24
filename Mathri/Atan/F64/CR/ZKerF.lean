/-
The first stage of the two-stage binary64 `atan` (`Mathri.Atan.a64KZ`) as a binary64 program: `a - t`
exact and the quotient of `Mathri.Atan.a64ZRed`, then `Mathri.Atan.kz_poly` (the polynomial), the
exact Fast2Sum (`Mathri.Atan.f2s_spec`) and `Mathri.Atan.kz_real`: `s + L` is within
`2^-68·arctan a` of `arctan a` (`a64KZ_spec`), as the test `Mathri.Atan.zt_near68` asks; below the
table, within `2^-64·arctan a` (`a64KZ0_spec`).
-/
module

public import Mathri.Atan.F64.CR.ZFn
public import Mathri.Atan.F64.CR.FastInst
import Mathri.Atan.F64.CR.ZRed
import Mathri.Atan.F64.CR.XKerR
import Mathri.Atan.F64.CR.ZKerR
import Mathri.Atan.F64.RedEFT
import Mathri.Atan.F64.CoreW
import Mathri.Real.Atan
import Mathri.F64.Exact
import Mathri.F64.Split

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 Mathri.NoFma FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The polynomial on `S = RN(z·z)`, times `T = RN(z·S)`. -/
private theorem poly_spec {W : A64CRWords} (hI : A64CRInst W) {z : Binary64} (fz : Fin64 z)
    (hz : |val z| ≤ 1 / 127) :
    Fin64 (a64ZP W (z * z)) ∧ Fin64 (z * (z * z)) ∧ |val (a64ZP W (z * z))| ≤ 64 ∧
      |val (z * (z * z))| ≤ 4 ∧
      |val (z * (z * z)) * val (a64ZP W (z * z)) - (Real.arctan (val z) - val z)| ≤
        |val z| * (val z * val z) / 2 ^ 51 + 1 / 2 ^ 190 ∧
      |val (z * (z * z)) * val (a64ZP W (z * z))| ≤
        |val z| * (val z * val z) * (3335 / 10000) + 1 / 2 ^ 190 := by
  obtain ⟨f3, hc3⟩ := hI.c3
  obtain ⟨f5, hc5⟩ := hI.c5
  obtain ⟨f7, hc7⟩ := hI.c7
  obtain ⟨f9, hc9⟩ := hI.c9
  have c1 : ∀ {c d : ℝ}, |c - d| ≤ 1 / 2 ^ 55 → |d| ≤ 1 / 3 → |c| ≤ 1 := fun h h' => by
    have := abs_le_of_sub h; linarith only [this, h']
  have b3 := c1 hc3 (by norm_num); have b5 := c1 hc5 (by norm_num)
  have b7 := c1 hc7 (by norm_num); have b9 := c1 hc9 (by norm_num)
  obtain ⟨fS, eS, bS⟩ := rn_mul fz fz hz hz (by norm_num)
  obtain ⟨fT, eT, bT⟩ := rn_mul fz fS hz bS (by norm_num)
  obtain ⟨fS2, eS2, bS2⟩ := rn_mul fS fS bS bS (by norm_num)
  obtain ⟨f97, e97, b97⟩ := rn_fma fS f9 f7 bS b9 b7 (by norm_num)
  obtain ⟨f53, e53, b53⟩ := rn_fma fS f5 f3 bS b5 b3 (by norm_num)
  obtain ⟨fP, eP, bP⟩ := rn_fma fS2 f97 f53 bS2 b97 b53 (by norm_num)
  obtain ⟨hc, hcb⟩ := kz_poly hz hc3 hc5 hc7 hc9 eS eT eS2 e97 e53 eP
  exact ⟨fP, fT, bP.trans (by norm_num), bT.trans (by norm_num), hc, hcb⟩

set_option maxHeartbeats 1000000 in
/-- **The first stage** on the extended table, for `2^-8·(1 + 2^-7) ≤ a < 255`. -/
theorem a64KZ_spec {W : A64CRWords} (hI : A64CRInst W) {a : Binary64} (fa : Fin64 a)
    (h0 : 1 / 2 ^ 56 ≤ val a) (hb : ¬ (bits64 a).toNat < wTay2)
    (hb1 : (bits64 a).toNat < wX255) :
    ZNear (1 / 2 ^ 68) (a64KZ W F64.XData.Th F64.XData.Tl a).1 (a64KZ W F64.XData.Th F64.XData.Tl a).2
      (Real.arctan (val a)) := by
  obtain ⟨k, hk, ft, htv, hidx, hQt, hg, ht0, ht1, hQ0, hq1⟩ := a64TWX_spec fa h0 hb hb1
  obtain ⟨fTh, fTl, -, hTl, hTab⟩ := a64X_tab hk
  have eH : a64Tab F64.XData.Th ((a64TW a - BitVec.ofNat 64 wT02) >>> 46) =
      d64 (F64.XData.Th.getD k 0).toNat := hidx _ a64X_lenH
  have eL : a64Tab F64.XData.Tl ((a64TW a - BitVec.ofNat 64 wT02) >>> 46) =
      d64 (F64.XData.Tl.getD k 0).toNat := hidx _ a64X_lenL
  dsimp only [a64KZ]
  rw [eH, eL]
  generalize d64 (F64.XData.Th.getD k 0).toNat = Th at *
  generalize d64 (F64.XData.Tl.getD k 0).toNat = Tl at *
  rw [← htv] at hQt hg ht0 ht1 hTab
  generalize d64 (a64TW a).toNat = t at *
  obtain ⟨gzh, gR, gr, aR, ar, hz, hzz⟩ := a64ZRed fa ft hQ0 hq1 hQt hg ht0 ht1
  change ZNear _ (a64F2S Th (a64ZH a t)).1 (ExecFloat.Binary.fma
    (a64ZH a t * (a64ZH a t * a64ZH a t)) (a64ZP W (a64ZH a t * a64ZH a t))
    (ExecFloat.Binary.fma (a64ZR a t) (a64ZRes a t) Tl) + (a64F2S Th (a64ZH a t)).2) _
  generalize a64ZRes a t = r at *
  generalize a64ZR a t = R at *
  generalize a64ZH a t = zh at *
  obtain ⟨hTh0, hTh1, hzT, hz1, hA0, hA1⟩ := kx_pre hQ0 hQt hTab hTl hz
  -- the polynomial
  obtain ⟨fP, fT, bP, bT, hc, hcb⟩ := poly_spec hI gzh hz1
  generalize a64ZP W (zh * zh) = P at *
  generalize zh * (zh * zh) = T at *
  -- Fast2Sum
  obtain ⟨fs1, fs2, vs1, vsum⟩ := f2s_spec fTh gzh hTh0 (by linarith only [hTh1]) hzT
  have hTs0 : 0 ≤ val Th + val zh := by
    have := abs_le.1 hzT; linarith only [this.1, hTh0]
  have hs2 : |val (a64F2S Th zh).2| ≤ 1 / 2 ^ 52 := by
    have := rn_err (val Th + val zh)
    rw [← vs1, abs_of_nonneg hTs0] at this
    rw [show val (a64F2S Th zh).2 = -(val (a64F2S Th zh).1 - (val Th + val zh)) by
      linarith only [vsum], abs_neg]
    linarith only [this, hTh1, hz1, le_abs_self (val zh)]
  -- `L`
  have hTla : |val Tl| ≤ 1 := by
    have := abs_le.1 hTl; rw [abs_le]; constructor <;> linarith only [this.1, this.2, hTh1, hTh0]
  obtain ⟨fr1, e1, br1⟩ := rn_fma gR gr fTl aR ar hTla (by norm_num)
  obtain ⟨fr2, e2, br2⟩ := rn_fma fT fP fr1 bT bP br1 (by norm_num)
  obtain ⟨fL, e3, -⟩ := rn_add fr2 fs2 br2 (hs2.trans (by norm_num : (1 : ℝ) / 2 ^ 52 ≤ 1))
    (by norm_num)
  obtain ⟨hE, hL⟩ := kz_real hQ0 hQt hTab hTl hz hzz hc hcb vsum hs2 e1 e2 e3
  have hA : |Real.arctan (val a)| = Real.arctan (val a) := abs_of_nonneg (by linarith only [hA0])
  refine ⟨fs1, fL, ?_, ?_, ?_, ?_⟩ <;> rw [hA]
  · exact hE
  · linarith only [hL, hA0]
  · linarith only [hA0]
  · linarith only [hA1]

/-- **The first stage below the table**, for `2^-28 ≤ a ≤ 1/252`. -/
theorem a64KZ0_spec {W : A64CRWords} (hI : A64CRInst W) {a : Binary64} (fa : Fin64 a)
    (h0 : 1 / 2 ^ 28 ≤ val a) (h1 : val a ≤ 1 / 252) :
    ZNear (1 / 2 ^ 64) (a64KZ0 W a).1 (a64KZ0 W a).2 (Real.arctan (val a)) := by
  unfold a64KZ0
  dsimp only
  have hq0 : 0 < val a := lt_of_lt_of_le (by positivity) h0
  have hz1 : |val a| ≤ 1 / 127 := by rw [abs_of_pos hq0]; linarith only [h1]
  obtain ⟨fP, fT, bP, bT, hc, hcb⟩ := poly_spec hI fa hz1
  obtain ⟨fL, eL, -⟩ := rn_mul fT fP bT bP (by norm_num)
  obtain ⟨hE, hL, hA⟩ := kz_real0 h0 h1 hc hcb eL
  have hA' : |Real.arctan (val a)| = Real.arctan (val a) :=
    abs_of_nonneg (le_trans (by positivity) hA)
  have hA1 := Mathri.Real.abs_arctan_le (val a)
  refine ⟨fa, fL, ?_, ?_, ?_, ?_⟩ <;> rw [hA']
  · exact hE
  · exact hL
  · exact le_trans (by norm_num) hA
  · rw [hA'] at hA1; linarith only [hA1, hz1]

end Mathri.Atan
