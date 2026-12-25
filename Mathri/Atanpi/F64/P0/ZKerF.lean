/-
The core of the binary64 `atanpi_p0` (`Mathri.Atanpi.ap64Q`) as a binary64 program: within one ulp
of `arctan(a)/π` for `2^-27 ≤ a < 255` (`ap64Q_ok`). Before the last rounding the value is within
`2^-55` relative (`Mathri.Atanpi.zq_real`, `zq_real0`), a quarter of an ulp at most.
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
  have b3 : |val (d64 F64.CR.ZData.wC3)| ≤ 1 := by
    have := abs_le_of_sub h3
    have k : |1 / Real.pi * (-1 / 3)| ≤ 319 / 1000 * (1 / 3) :=
      pm (by rw [abs_of_pos (by linarith only [i0])]; exact i1) (by norm_num [abs_le])
    linarith only [this, k]
  have b5 : |val (d64 F64.CR.ZData.wC5)| ≤ 1 := by
    have := abs_le_of_sub h5
    have k : |1 / Real.pi * (1 / 5)| ≤ 319 / 1000 * (1 / 5) :=
      pm (by rw [abs_of_pos (by linarith only [i0])]; exact i1) (by norm_num [abs_le])
    linarith only [this, k]
  generalize d64 F64.CR.ZData.wC3 = C3 at *
  generalize d64 F64.CR.ZData.wC5 = C5 at *
  generalize d64 wIPh = K at *
  obtain ⟨fS, eS, bS⟩ := rn_mul gzh gzh hz2 hz2 (by norm_num)
  obtain ⟨fa5, e5, ba5⟩ := rn_fma fS f5 f3 bS b5 b3 (by norm_num)
  obtain ⟨fQ, eQ, -⟩ := rn_fma fS fa5 fK bS ba5 bK (by norm_num)
  obtain ⟨hq, hqb⟩ := zq_poly i0 i1 hz2 h3 h5 hK eS e5 eQ
  generalize ExecFloat.Binary.fma (z * z) (ExecFloat.Binary.fma (z * z) C5 C3) K = Q at *
  obtain ⟨fr, er, br⟩ := rn_fma gzh fQ fTl hz2 hqb hTla (by norm_num)
  have hR : atanpiR (val a) = Real.arctan (val a) * (1 / Real.pi) := by unfold atanpiR; ring
  have hv := zq_real i0 i1 hQ0 hQt hTab hTla hz hq hqb er hz1
  have hp : 0 ≤ Real.arctan (val a) * (1 / Real.pi) :=
    mul_nonneg (by linarith only [hA0]) (by linarith only [i0])
  obtain ⟨fy, vy⟩ := add_ok fTh fr (by
    have := abs_add_le (val Th) (val (ExecFloat.Binary.fma z Q Tl))
    rw [abs_of_nonneg (a := val Th) (by linarith only [hTh0])] at this
    linarith only [this, hTh1, br])
  refine ⟨fy, ?_⟩
  rw [vy, hR]
  exact faithful_rel55 (by rw [abs_of_nonneg hp]; exact hv)

/-- **Below the table**, for `2^-28 ≤ a ≤ 1/252`. -/
theorem ap64Q0_spec {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 28 ≤ val a) (h1 : val a ≤ 1 / 252) :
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
  have hv := zq_real0 i0 hK bKl h0 h1 hTP hcb em eL
  have hR : atanpiR (val a) = Real.arctan (val a) * (1 / Real.pi) := by unfold atanpiR; ring
  have hp : 0 ≤ Real.arctan (val a) * (1 / Real.pi) :=
    mul_nonneg (Real.arctan_nonneg.2 hq0.le) (by linarith only [i0])
  have fy : Fin64 (ExecFloat.Binary.fma a K (ExecFloat.Binary.fma T P (a * Kl))) :=
    (rn_fma fa fK fL hz1 bK bL (by norm_num)).1
  refine ⟨fy, ?_⟩
  rw [fma_val fy, hR]
  exact faithful_rel55 (by rw [abs_of_nonneg hp]; exact hv)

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
