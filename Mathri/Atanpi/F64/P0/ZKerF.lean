/-
The cores of the binary64 `atanpi_p0` (`Mathri.Atanpi.ap64Q`, `ap64W`, `ap64U`) as binary64 programs:
within one ulp of `arctan(a)/π` for `2^-27 ≤ a < 255` (`ap64Q_ok`), `2^-80 ≤ a < 2^54` (`ap64W_ok`,
`ap64U_ok`). Before the last rounding the value is within
`2^-55` relative (`Mathri.Atanpi.zq_real`, `zq_big`, `zq_real0`), a quarter of an ulp at most.
-/
module

public import Mathri.Atanpi.F64.P0.ZFn
public import Mathri.Atanpi.F64.QuickShell
import Mathri.Atanpi.F64.P0.ZKerR
import Mathri.Atanpi.F64.CR.ZKerF
import Mathri.Atanpi.F64.CR.ZKerR
import Mathri.Atanpi.F64.CR.ZTab
import Mathri.Atanpi.F64.MulReal
import Mathri.Atan.F64.CR.XKerR
import Mathri.Atan.F64.CR.ZRed
import Mathri.Atan.F64.SpecWord
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64 Mathri.Atan FloatLib.Floats

set_option exponentiation.threshold 2000

/-- A value within `2^-55` relative of `f` rounds within one ulp of `f`. -/
theorem faithful_rel55 {v f : ℝ} (h : |v - f| ≤ |f| / 2 ^ 55) :
    |Formats.BinaryInterchange.Model.roundAt fmt v - f| ≤ ulp f := by
  refine faithful (h.trans ?_)
  have hu := ulp_ge f
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  linarith only [hu, abs_nonneg f]

private theorem K_near : |val (d64 wIPh) - 1 / Real.pi| ≤ 1 / 2 ^ 53 := by
  obtain ⟨-, -, -, h1, h2⟩ := ap64_K
  rw [show val (d64 wIPh) - 1 / Real.pi =
    (val (d64 wIPh) + val (d64 wIPl) - 1 / Real.pi) - val (d64 wIPl) by ring]
  have := abs_sub (val (d64 wIPh) + val (d64 wIPl) - 1 / Real.pi) (val (d64 wIPl))
  linarith only [this, h1, h2]

private theorem coef_le : |val (d64 F64.CR.ZData.wC3)| ≤ 1 ∧ |val (d64 F64.CR.ZData.wC5)| ≤ 1 := by
  obtain ⟨-, i0, i1⟩ := ip_close
  obtain ⟨⟨-, h3⟩, ⟨-, h5⟩, -, -⟩ := ap64_coef
  constructor
  · have := abs_le_of_sub h3
    have k : |1 / Real.pi * (-1 / 3)| ≤ 319 / 1000 * (1 / 3) :=
      pm (by rw [abs_of_pos (by linarith only [i0])]; exact i1) (by norm_num [abs_le])
    linarith only [this, k]
  · have := abs_le_of_sub h5
    have k : |1 / Real.pi * (1 / 5)| ≤ 319 / 1000 * (1 / 5) :=
      pm (by rw [abs_of_pos (by linarith only [i0])]; exact i1) (by norm_num [abs_le])
    linarith only [this, k]

/-- **The table branch.** -/
theorem ap64QT_spec {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 56 ≤ val a)
    (hb : ¬ (bits64 a).toNat < wTay2) (hb1 : (bits64 a).toNat < wX255) :
    Fin64 (ap64QT F64.CR.ZData.Th F64.CR.ZData.Tl a) ∧
      |val (ap64QT F64.CR.ZData.Th F64.CR.ZData.Tl a) - atanpiR (val a)| ≤ ulp (atanpiR (val a)) := by
  obtain ⟨k, hk, ft, htv, hidx, hQt, hg, ht0, ht1, hQ0, hq1⟩ := a64TWX_spec fa h0 hb hb1
  obtain ⟨fTh, fTl, -, hTl, hTab⟩ := piSlot_spec hk (F64.CR.ZData.slots hk)
  have eH : a64Tab F64.CR.ZData.Th ((a64TW a - BitVec.ofNat 64 wT02) >>> 46) =
      d64 (F64.CR.ZData.Th.getD k 0).toNat := hidx _ F64.CR.ZData.lenH
  have eL : a64Tab F64.CR.ZData.Tl ((a64TW a - BitVec.ofNat 64 wT02) >>> 46) =
      d64 (F64.CR.ZData.Tl.getD k 0).toNat := hidx _ F64.CR.ZData.lenL
  dsimp only [ap64QT]
  rw [eH, eL]
  generalize d64 (F64.CR.ZData.Th.getD k 0).toNat = Th at *
  generalize d64 (F64.CR.ZData.Tl.getD k 0).toNat = Tl at *
  rw [← htv] at hQt hg ht0 ht1 hTab
  generalize d64 (a64TW a).toNat = t at *
  obtain ⟨gzh, -, -, -, -, hz, -⟩ := a64ZRed fa ft hQ0 hq1 hQt hg ht0 ht1
  change Fin64 (Th + ExecFloat.Binary.fma (a64ZH a t) (ExecFloat.Binary.fma (a64ZH a t * a64ZH a t)
    (ExecFloat.Binary.fma (a64ZH a t * a64ZH a t) (d64 F64.CR.ZData.wC5) (d64 F64.CR.ZData.wC3)) (d64 wIPh)) Tl) ∧
    |val (Th + ExecFloat.Binary.fma (a64ZH a t) (ExecFloat.Binary.fma (a64ZH a t * a64ZH a t)
    (ExecFloat.Binary.fma (a64ZH a t * a64ZH a t) (d64 F64.CR.ZData.wC5) (d64 F64.CR.ZData.wC3)) (d64 wIPh)) Tl) - _| ≤ _
  generalize a64ZH a t = z at *
  obtain ⟨-, i0, i1⟩ := ip_close
  obtain ⟨hTh0, hTh1, -, hz1, hA0, -⟩ := kp_pre i0 i1 hQ0 hQt hTab hTl hz
  have hz2 : |val z| ≤ 1 / 250 := by
    have hq0 : 0 < val a := by linarith only [hQ0]
    have := abs_le_of_sub hz
    linarith only [this, (kx_Hb hq0 hQt).2]
  have hTla : |val Tl| ≤ 1 / 2 ^ 52 := by linarith only [hTl, hTh1]
  obtain ⟨⟨f3, h3⟩, ⟨f5, h5⟩, -, -⟩ := ap64_coef
  obtain ⟨fK, -, bK, -, -⟩ := ap64_K
  have hK := K_near
  obtain ⟨b3, b5⟩ := coef_le
  generalize d64 F64.CR.ZData.wC3 = C3 at *
  generalize d64 F64.CR.ZData.wC5 = C5 at *
  generalize d64 wIPh = K at *
  obtain ⟨fS, eS, bS⟩ := rn_mul gzh gzh hz2 hz2 (by norm_num)
  obtain ⟨fa5, e5, ba5⟩ := rn_fma fS f5 f3 bS b5 b3 (by norm_num)
  obtain ⟨fQ, eQ, -⟩ := rn_fma fS fa5 fK bS ba5 bK (by norm_num)
  obtain ⟨hq, hqb⟩ := zq_poly i0 i1 hz2 h3 h5 hK (zq_rn eS) (zq_rn e5) (zq_rn eQ)
  generalize ExecFloat.Binary.fma (z * z) (ExecFloat.Binary.fma (z * z) C5 C3) K = Q at *
  obtain ⟨fr, er, br⟩ := rn_fma gzh fQ fTl hz2 hqb hTla (by norm_num)
  have hR : atanpiR (val a) = Real.arctan (val a) * (1 / Real.pi) := by unfold atanpiR; ring
  have hv := zq_real i0 i1 hQ0 hQt hTab hTla hz hq hqb (zq_rn er) hz1
  have hp : 0 ≤ Real.arctan (val a) * (1 / Real.pi) :=
    mul_nonneg (by linarith only [hA0]) (by linarith only [i0])
  obtain ⟨fy, vy⟩ := add_ok fTh fr (by
    have := abs_add_le (val Th) (val (ExecFloat.Binary.fma z Q Tl))
    rw [abs_of_nonneg (a := val Th) (by linarith only [hTh0])] at this
    linarith only [this, hTh1, br])
  refine ⟨fy, ?_⟩
  rw [vy, hR]
  exact faithful_rel55 (by rw [abs_of_nonneg hp]; exact hv)

/-- **Below the table**, for `2^-80 ≤ a ≤ 1/252`. -/
theorem ap64Q0_spec {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 80 ≤ val a) (h1 : val a ≤ 1 / 252) :
    Fin64 (ap64Q0 a) ∧ |val (ap64Q0 a) - atanpiR (val a)| ≤ ulp (atanpiR (val a)) := by
  dsimp only [ap64Q0]
  have hq0 : 0 < val a := lt_of_lt_of_le (by positivity) h0
  have hz1 : |val a| ≤ 1 / 127 := by rw [abs_of_pos hq0]; linarith only [h1]
  obtain ⟨-, i0, i1⟩ := ip_close
  obtain ⟨fP, fT, bP, bT, hc, hcb⟩ := ap64ZP_spec fa hz1
  generalize ap64ZP (a * a) = P at *
  generalize a * (a * a) = T at *
  obtain ⟨fK, fKl, bK, bKl, hK⟩ := ap64_K
  generalize d64 wIPh = K at *
  generalize d64 wIPl = Kl at *
  obtain ⟨fm, em, bm⟩ := rn_mul fa fKl hz1 bKl (by norm_num)
  obtain ⟨fL, eL, bL⟩ := rn_fma fT fP fm bT bP bm (by norm_num)
  have hTP : |val T * val P - 1 / Real.pi * (Real.arctan (val a) - val a)| ≤
      |val a| * (val a * val a) / 2 ^ 51 + 1 / 2 ^ 190 := hc
  have hv := zq_real0 i0 hK bKl h0 h1 hTP hcb (zq_rn em) (zq_rn eL)
  have hR : atanpiR (val a) = Real.arctan (val a) * (1 / Real.pi) := by unfold atanpiR; ring
  have hp : 0 ≤ Real.arctan (val a) * (1 / Real.pi) :=
    mul_nonneg (Real.arctan_nonneg.2 hq0.le) (by linarith only [i0])
  have fy : Fin64 (ExecFloat.Binary.fma a K (ExecFloat.Binary.fma T P (a * Kl))) :=
    (rn_fma fa fK fL hz1 bK bL (by norm_num)).1
  refine ⟨fy, ?_⟩
  rw [fma_val fy, hR]
  exact faithful_rel55 (by rw [abs_of_nonneg hp]; exact hv)

private theorem half_val : Fin64 (d64 wHalf64) ∧ val (d64 wHalf64) = 1 / 2 :=
  of_decodes (w := wHalf64) (q := 1 / 2) (by decide +kernel) |>.imp id
    (fun h => by rw [h]; push_cast; ring)

private theorem kpi_half : 1 / Real.pi * (Real.pi / 2) = 1 / 2 := by
  have := Real.pi_pos; field_simp

/-- `-1/a` rounded, `255 ≤ a < 2^55`. -/
private theorem inv_spec {a : Binary64} (fa : Fin64 a) (h0 : 255 ≤ val a) :
    Fin64 (d64 wMOneW / a) ∧ |val (d64 wMOneW / a) - -1 / val a| ≤ u * |-1 / val a| + η ∧
      |val (d64 wMOneW / a)| ≤ 1 / 250 := by
  have hm : Fin64 (d64 wMOneW) ∧ val (d64 wMOneW) = -1 :=
    of_decodes (w := wMOneW) (q := -1) (by decide +kernel) |>.imp id
      (fun h => by rw [h]; push_cast; ring)
  have hq0 : 0 < val a := by linarith only [h0]
  have hH : |-1 / val a| ≤ 1 / 255 := by
    rw [abs_div, abs_neg, abs_one, abs_of_pos hq0]
    exact one_div_le_one_div_of_le (by norm_num) h0
  obtain ⟨fz, ez, -⟩ := rn_div hm.1 fa (A := 1) (by rw [hm.2]; norm_num) (by linarith only [h0])
    (by norm_num)
  rw [hm.2] at ez
  refine ⟨fz, ez, ?_⟩
  have := weaken_η ez
  have := abs_le_of_sub this
  linarith only [this, hH]

/-- **Beyond the table.** -/
theorem ap64QB_spec {a : Binary64} (fa : Fin64 a) (h0 : 255 ≤ val a) :
    Fin64 (ap64QB a) ∧ |val (ap64QB a) - atanpiR (val a)| ≤ ulp (atanpiR (val a)) := by
  obtain ⟨gz, ez, hz2⟩ := inv_spec fa h0
  dsimp only [ap64QB]
  generalize d64 wMOneW / a = z at *
  obtain ⟨-, i0, i1⟩ := ip_close
  obtain ⟨⟨f3, h3⟩, ⟨f5, h5⟩, -, -⟩ := ap64_coef
  obtain ⟨fK, -, bK, -, -⟩ := ap64_K
  have hK := K_near
  obtain ⟨b3, b5⟩ := coef_le
  generalize d64 F64.CR.ZData.wC3 = C3 at *
  generalize d64 F64.CR.ZData.wC5 = C5 at *
  generalize d64 wIPh = K at *
  obtain ⟨fS, eS, bS⟩ := rn_mul gz gz hz2 hz2 (by norm_num)
  obtain ⟨fa5, e5, ba5⟩ := rn_fma fS f5 f3 bS b5 b3 (by norm_num)
  obtain ⟨fQ, eQ, -⟩ := rn_fma fS fa5 fK bS ba5 bK (by norm_num)
  obtain ⟨hq, hqb⟩ := zq_poly i0 i1 hz2 h3 h5 hK (zq_rn eS) (zq_rn e5) (zq_rn eQ)
  generalize ExecFloat.Binary.fma (z * z) (ExecFloat.Binary.fma (z * z) C5 C3) K = Q at *
  obtain ⟨fz0, vz0⟩ := sp64_zero64
  obtain ⟨fh, vh⟩ := half_val
  obtain ⟨fr, er, br⟩ := rn_fma gz fQ fz0 (C := 1) hz2 hqb (by rw [vz0]; norm_num) (by norm_num)
  rw [vz0, add_zero] at er
  have hR : atanpiR (val a) = Real.arctan (val a) * (1 / Real.pi) := by unfold atanpiR; ring
  have hv := zq_big i0 i1 kpi_half h0 (zq_rn ez) (X := val z * val Q)
    (by linarith only [hq])
    (by have := pm (le_refl |val z|) hqb; linarith only [this, abs_nonneg (val z)]) (zq_rn er)
  have hp : 0 ≤ Real.arctan (val a) * (1 / Real.pi) :=
    mul_nonneg (Real.arctan_nonneg.2 (by linarith only [h0])) (by linarith only [i0])
  obtain ⟨fy, vy⟩ := add_ok fh fr (by
    have := abs_add_le (val (d64 wHalf64)) (val (ExecFloat.Binary.fma z Q (d64 wZero64)))
    rw [vh, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at this
    rw [vh]; linarith only [this, br])
  refine ⟨fy, ?_⟩
  rw [vy, vh, hR]
  exact faithful_rel55 (by rw [abs_of_nonneg hp]; exact hv)

/-- The polynomial of `ap64UK` before the last addition. -/
private theorem ap64UK_ker {z l : Binary64} (gz : Fin64 z) (fl : Fin64 l) (hz : |val z| ≤ 1 / 127)
    (hl : |val l| ≤ 1 / 2 ^ 52) :
    let r := ExecFloat.Binary.fma z (d64 wIPh) (ExecFloat.Binary.fma (z * (z * z)) (ap64ZP (z * z)) l)
    Fin64 r ∧ |val r| ≤ 2048 ∧ ∃ X : ℝ, |X - (1 / Real.pi * Real.arctan (val z) + val l)| ≤
        |val z| / 2 ^ 51 + 1 / 2 ^ 100 ∧ |X| ≤ |val z| / 2 + 2 * |val l| + 1 / 2 ^ 100 ∧
      |val r - X| ≤ u * |X| + η := by
  intro r
  obtain ⟨fP, fT, bP, bT, hc, hcb⟩ := ap64ZP_spec gz hz
  obtain ⟨fK, -, bK, -, -⟩ := ap64_K
  have hK := K_near
  obtain ⟨fL, eL, bL⟩ := rn_fma fT fP fl bT bP hl (by norm_num)
  obtain ⟨fr, er, br⟩ := rn_fma gz fK fL hz bK bL (by norm_num)
  refine ⟨fr, br.trans (by norm_num), _, ?_, ?_, er⟩
  all_goals
    replace eL := weaken_η eL
    generalize val (ExecFloat.Binary.fma (z * (z * z)) (ap64ZP (z * z)) l) = L at *
    generalize val (z * (z * z)) * val (ap64ZP (z * z)) = c at *
    generalize val (d64 wIPh) = K at *
    have h0 := abs_nonneg (val z)
    have hzz : |val z| * (val z * val z) ≤ |val z| * (1 / 127 * (1 / 127)) := by
      refine mul_le_mul_of_nonneg_left ?_ h0
      rw [← abs_mul_abs_self]
      exact mul_le_mul hz hz h0 (by norm_num)
    have k1 := abs_add_le c (val l)
  · have x1 := pm (le_refl |val z|) hK
    rw [show val z * K + L - (1 / Real.pi * Real.arctan (val z) + val l) = val z * (K - 1 / Real.pi) +
      (L - (c + val l)) + (c - 1 / Real.pi * (Real.arctan (val z) - val z)) by ring]
    have := abs_add_three (val z * (K - 1 / Real.pi)) (L - (c + val l))
      (c - 1 / Real.pi * (Real.arctan (val z) - val z))
    linarith only [this, x1, eL, hc, hcb, hzz, k1, hl, h0]
  · have x1 := pm (le_refl |val z|) bK
    have x2 := abs_le_of_sub eL
    have := abs_add_le (val z * K) L
    linarith only [this, x1, x2, eL, hcb, hzz, k1, hl, h0, abs_nonneg (val l)]

private theorem ap64UK_add {h z l : Binary64} {f : ℝ} (fh : Fin64 h) (hh : |val h| ≤ 1)
    (fr : Fin64 (ExecFloat.Binary.fma z (d64 wIPh) (ExecFloat.Binary.fma (z * (z * z)) (ap64ZP (z * z)) l)))
    (br : |val (ExecFloat.Binary.fma z (d64 wIPh)
      (ExecFloat.Binary.fma (z * (z * z)) (ap64ZP (z * z)) l))| ≤ 2048)
    (hf : 0 ≤ f) (hv : |val h + val (ExecFloat.Binary.fma z (d64 wIPh)
      (ExecFloat.Binary.fma (z * (z * z)) (ap64ZP (z * z)) l)) - f| ≤ f / 2 ^ 55) :
    Fin64 (ap64UK h z l) ∧ |val (ap64UK h z l) - f| ≤ ulp f := by
  unfold ap64UK
  obtain ⟨fy, vy⟩ := add_ok fh fr (by
    have := abs_add_le (val h) (val (ExecFloat.Binary.fma z (d64 wIPh)
      (ExecFloat.Binary.fma (z * (z * z)) (ap64ZP (z * z)) l)))
    linarith only [this, hh, br])
  refine ⟨fy, ?_⟩
  rw [vy]
  exact faithful_rel55 (by rw [abs_of_nonneg hf]; exact hv)

/-- `ap64U` on the table. -/
private theorem ap64UT_spec {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 56 ≤ val a)
    (hb : ¬ (bits64 a).toNat < wTay2) (hb1 : (bits64 a).toNat < wX255) :
    let y := ap64UK (a64Tab F64.CR.ZData.Th ((a64TW a - BitVec.ofNat 64 wT02) >>> 46))
      ((a - d64 (a64TW a).toNat) / ExecFloat.Binary.fma a (d64 (a64TW a).toNat) (d64 wOne64))
      (a64Tab F64.CR.ZData.Tl ((a64TW a - BitVec.ofNat 64 wT02) >>> 46))
    Fin64 y ∧ |val y - atanpiR (val a)| ≤ ulp (atanpiR (val a)) := by
  obtain ⟨k, hk, ft, htv, hidx, hQt, hg, ht0, ht1, hQ0, hq1⟩ := a64TWX_spec fa h0 hb hb1
  obtain ⟨fTh, fTl, -, hTl, hTab⟩ := piSlot_spec hk (F64.CR.ZData.slots hk)
  have eH : a64Tab F64.CR.ZData.Th ((a64TW a - BitVec.ofNat 64 wT02) >>> 46) =
      d64 (F64.CR.ZData.Th.getD k 0).toNat := hidx _ F64.CR.ZData.lenH
  have eL : a64Tab F64.CR.ZData.Tl ((a64TW a - BitVec.ofNat 64 wT02) >>> 46) =
      d64 (F64.CR.ZData.Tl.getD k 0).toNat := hidx _ F64.CR.ZData.lenL
  rw [eH, eL]
  generalize d64 (F64.CR.ZData.Th.getD k 0).toNat = Th at *
  generalize d64 (F64.CR.ZData.Tl.getD k 0).toNat = Tl at *
  rw [← htv] at hQt hg ht0 ht1 hTab
  generalize d64 (a64TW a).toNat = t at *
  obtain ⟨gzh, -, -, -, -, hz, -⟩ := a64ZRed fa ft hQ0 hq1 hQt hg ht0 ht1
  change Fin64 (ap64UK Th (a64ZH a t) Tl) ∧ |val (ap64UK Th (a64ZH a t) Tl) - _| ≤ _
  generalize a64ZH a t = z at *
  obtain ⟨-, i0, i1⟩ := ip_close
  obtain ⟨hTh0, hTh1, -, hz1, hA0, -⟩ := kp_pre i0 i1 hQ0 hQt hTab hTl hz
  have hTla : |val Tl| ≤ 1 / 2 ^ 52 := by linarith only [hTl, hTh1]
  obtain ⟨fr, br, X, hX0, hXb, er⟩ := ap64UK_ker gzh fTl hz1 hTla
  have hR : atanpiR (val a) = Real.arctan (val a) * (1 / Real.pi) := by unfold atanpiR; ring
  have hv := zq_realX i0 i1 hQ0 hQt hTab hTla hz hX0 hXb (zq_rn er) hz1
  have hp : 0 ≤ Real.arctan (val a) * (1 / Real.pi) :=
    mul_nonneg (by linarith only [hA0]) (by linarith only [i0])
  rw [hR]
  exact ap64UK_add fTh (by rw [abs_of_nonneg (by linarith only [hTh0])]; linarith only [hTh1]) fr br hp hv

/-- `ap64U` beyond the table. -/
private theorem ap64UB_spec {a : Binary64} (fa : Fin64 a) (h0 : 255 ≤ val a) :
    Fin64 (ap64UK (d64 wHalf64) (d64 wMOneW / a) (d64 wZero64)) ∧
      |val (ap64UK (d64 wHalf64) (d64 wMOneW / a) (d64 wZero64)) - atanpiR (val a)| ≤
        ulp (atanpiR (val a)) := by
  obtain ⟨gz, ez, hz2⟩ := inv_spec fa h0
  generalize d64 wMOneW / a = z at *
  obtain ⟨-, i0, i1⟩ := ip_close
  obtain ⟨fz0, vz0⟩ := sp64_zero64
  obtain ⟨fh, vh⟩ := half_val
  obtain ⟨fr, br, X, hX0, hXb, er⟩ := ap64UK_ker gz fz0 (hz2.trans (by norm_num))
    (by rw [vz0]; norm_num)
  rw [vz0, add_zero] at hX0
  rw [vz0, abs_zero, mul_zero, add_zero] at hXb
  have hR : atanpiR (val a) = Real.arctan (val a) * (1 / Real.pi) := by unfold atanpiR; ring
  have hv := zq_big i0 i1 kpi_half h0 (zq_rn ez) hX0 hXb (zq_rn er)
  have hp : 0 ≤ Real.arctan (val a) * (1 / Real.pi) :=
    mul_nonneg (Real.arctan_nonneg.2 (by linarith only [h0])) (by linarith only [i0])
  rw [hR]
  exact ap64UK_add fh (by rw [vh]; norm_num) fr br hp (by rw [vh]; exact hv)

/-- `ap64U` below the table: `ap64Q0` on `RN(a/1)`. -/
private theorem ap64U0_spec {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 80 ≤ val a)
    (h1 : val a ≤ 1 / 252) :
    Fin64 (ap64UK (d64 wZero64) (a / d64 wOne64) (a * d64 wIPl)) ∧
      |val (ap64UK (d64 wZero64) (a / d64 wOne64) (a * d64 wIPl)) - atanpiR (val a)| ≤
        ulp (atanpiR (val a)) := by
  have hq0 : 0 < val a := lt_of_lt_of_le (by positivity) h0
  have hz1 : |val a| ≤ 1 / 127 := by rw [abs_of_pos hq0]; linarith only [h1]
  obtain ⟨fo, vo⟩ := wOne64_spec
  obtain ⟨fz, vz⟩ := div_ok fa fo (by rw [vo]; norm_num) (by
    rw [vo, div_one]; exact hz1.trans (by norm_num))
  rw [vo, div_one, roundAt_of_onGrid (onGrid_val fa)] at vz
  generalize a / d64 wOne64 = z at *
  obtain ⟨-, i0, i1⟩ := ip_close
  obtain ⟨fP, fT, bP, bT, hc, hcb⟩ := ap64ZP_spec fz (by rw [vz]; exact hz1)
  obtain ⟨fK, fKl, bK, bKl, hK⟩ := ap64_K
  obtain ⟨fm, em, bm⟩ := rn_mul fa fKl hz1 bKl (by norm_num)
  obtain ⟨fL, eL, bL⟩ := rn_fma fT fP fm bT bP bm (by norm_num)
  obtain ⟨fr, -, br⟩ := rn_fma fz fK fL (A := 1 / 127) (by rw [vz]; exact hz1) bK bL (by norm_num)
  rw [vz] at hc hcb
  have hv := zq_real0 i0 hK bKl h0 h1 hc hcb (zq_rn em) (zq_rn eL)
  have hR : atanpiR (val a) = Real.arctan (val a) * (1 / Real.pi) := by unfold atanpiR; ring
  have hp : 0 ≤ Real.arctan (val a) * (1 / Real.pi) :=
    mul_nonneg (Real.arctan_nonneg.2 hq0.le) (by linarith only [i0])
  obtain ⟨fz0, vz0⟩ := sp64_zero64
  unfold ap64UK
  obtain ⟨fy, vy⟩ := add_ok fz0 fr (by
    rw [vz0, zero_add]; exact br.trans (by norm_num))
  refine ⟨fy, ?_⟩
  rw [vy, vz0, zero_add, roundAt_of_onGrid (onGrid_val fr), fma_val fr, vz, hR]
  exact faithful_rel55 (by rw [abs_of_nonneg hp]; exact hv)

/-- The three ranges of a core on `2^-80 ≤ a < 2^54`. -/
private theorem wide_ok {K K0 KT KB : Binary64 → Binary64}
    (e : ∀ a, K a = if (bits64 a).toNat < 0x3f70200000000000 then K0 a
      else if (bits64 a).toNat < 0x406fe00000000000 then KT a else KB a)
    (h0 : ∀ a, Fin64 a → 1 / 2 ^ 80 ≤ val a → val a ≤ 1 / 252 →
      Fin64 (K0 a) ∧ |val (K0 a) - atanpiR (val a)| ≤ ulp (atanpiR (val a)))
    (hT : ∀ a, Fin64 a → 1 / 2 ^ 56 ≤ val a → ¬ (bits64 a).toNat < wTay2 → (bits64 a).toNat < wX255 →
      Fin64 (KT a) ∧ |val (KT a) - atanpiR (val a)| ≤ ulp (atanpiR (val a)))
    (hB : ∀ a, Fin64 a → 255 ≤ val a →
      Fin64 (KB a) ∧ |val (KB a) - atanpiR (val a)| ≤ ulp (atanpiR (val a))) :
    QuickCoreOK atanpiR 0x3af0000000000000#64 0x0860000000000000#64 K 0 := by
  intro a w fa ta hw0 hw1 va
  rw [zpow_zero, one_mul, e]
  have h0' : 0x3af0000000000000 ≤ w := hw0
  by_cases h : (bits64 a).toNat < 0x3f70200000000000
  · rw [ite_eq_left h]
    rw [sp64_bits, ta] at h
    refine h0 a fa ?_ ?_ <;> rw [va]
    · rw [← (by unfold wordAbs; norm_num : wordAbs 0x3af0000000000000 = 1 / 2 ^ 80)]
      exact sp64_le (by norm_num) h0'
    · refine (wordAbs_lt (c := 0x3f70200000000000) (by omega) h).le.trans ?_
      unfold wordAbs; norm_num
  rw [ite_eq_right h]
  by_cases h1 : (bits64 a).toNat < 0x406fe00000000000
  · rw [ite_eq_left h1]
    refine hT a fa ?_ h h1
    rw [sp64_bits, ta] at h
    rw [va]
    refine le_trans ?_ (sp64_le (a := 0x3f70200000000000) (by norm_num) (not_lt.1 h))
    unfold wordAbs; norm_num
  · rw [ite_eq_right h1]
    refine hB a fa ?_
    rw [sp64_bits, ta] at h1
    rw [va]
    refine le_trans (le_of_eq ?_) (sp64_le (a := 0x406fe00000000000) (by norm_num) (not_lt.1 h1))
    unfold wordAbs; norm_num

/-- **The core of `atanpi_p0`** is within one ulp on `2^-80 ≤ a < 2^54`. -/
theorem ap64W_ok : QuickCoreOK atanpiR 0x3af0000000000000#64 0x0860000000000000#64
    (ap64W F64.CR.ZData.Th F64.CR.ZData.Tl) 0 :=
  wide_ok (fun _ => rfl) (fun _ => ap64Q0_spec) (fun _ => ap64QT_spec) (fun _ => ap64QB_spec)

/-- **The SPMD core of `atanpi_p0`** likewise. -/
theorem ap64U_ok : QuickCoreOK atanpiR 0x3af0000000000000#64 0x0860000000000000#64
    (ap64U F64.CR.ZData.Th F64.CR.ZData.Tl) 0 :=
  wide_ok (fun _ => rfl) (fun _ => ap64U0_spec) (fun _ => ap64UT_spec) (fun _ => ap64UB_spec)

/-- **The core of `atanpi_p0`** is within one ulp on `2^-27 ≤ a < 255`. -/
theorem ap64Q_ok : QuickCoreOK atanpiR 0x3e40000000000000#64 0x022fe00000000000#64
    (ap64Q F64.CR.ZData.Th F64.CR.ZData.Tl) 0 := by
  intro a w fa ta h0 h1 va
  rw [zpow_zero, one_mul]
  have h0' : 0x3e40000000000000 ≤ w := h0
  have h1' : w < 0x406fe00000000000 := h1
  have ha0 : 1 / 2 ^ 27 ≤ val a := by rw [va, ← sp64_wa_at]; exact sp64_le (by norm_num) h0'
  unfold ap64Q
  by_cases h : (bits64 a).toNat < 0x3f70200000000000
  · rw [ite_eq_left h]
    rw [sp64_bits, ta] at h
    refine ap64Q0_spec fa (by linarith only [ha0]) ?_
    rw [va]
    refine (wordAbs_lt (c := 0x3f70200000000000) (by omega) h).le.trans ?_
    unfold wordAbs; norm_num
  · rw [ite_eq_right h]
    exact ap64QT_spec fa (by linarith only [ha0]) h (by rw [sp64_bits, ta]; exact h1')

end Mathri.Atanpi
