/-
The binary32 `atanpif_in`, `asinpif_in` and `acospif_in` on every ordinary input
(`Mathri.Atanpi.F32.IN.WideFn`): the kernels are within `2^-48` of the function, relative (`wideAt_near`,
`small_near`), the constants enclose it (`half_below`, `half_above`), and so the programs keep the promise of
their slow paths (`atanWide_spec`, `asinWide_spec`, `acosWide_spec`).
-/
module

public import Mathri.Atanpi.F32.IN.WideFn
import Mathri.Atan.F32.CR.Row.Spec
import Mathri.Atan.F32.CR.CellPoly.ArcTiny
import Mathri.Atan.F32.Err
import Mathri.Atan.F64.FnEval
import Mathri.Atan.F64.SpecWord
import Mathri.Atan.F64.XTab
import Mathri.Atan.F64.CR.XKerR
import Mathri.Atan.F64.CR.ZRed
import Mathri.Atanpi.F64.P0.ZKerR
import Mathri.Atanpi.F64.ArcPoly
import Mathri.Atanpi.F64.CR.ZData
import Mathri.Atanpi.F64.CR.ZKerF
import Mathri.Atanpi.F64.CR.ZKerR
import Mathri.Atanpi.F64.CR.ZTab
import Mathri.Atanpi.F64.MulReal
import Mathri.Atanpi.F64.Mul
import Mathri.Atanpi.F32.CR.Spec
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Decode
import Mathri.F32.Ends
import Mathri.F32.EndsX
import Mathri.F32.Interval
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.Real.ArcsinTaylor
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats _root_.Real
open Mathri.F32 (wordOf)

set_option exponentiation.threshold 2000

/-! ## The kernel of `atanpi` -/

private theorem K_near : |val (d64 wIPh) - 1 / π| ≤ 1 / 2 ^ 53 := by
  obtain ⟨-, -, -, h1, h2⟩ := ap64_K
  rw [show val (d64 wIPh) - 1 / π =
    (val (d64 wIPh) + val (d64 wIPl) - 1 / π) - val (d64 wIPl) by ring]
  have := abs_sub (val (d64 wIPh) + val (d64 wIPl) - 1 / π) (val (d64 wIPl))
  linarith only [this, h1, h2]

/-- `z·Q(z²)` near `arctan(z)/π`. -/
private theorem smallQ_near {z : Binary64} (gz : Fin64 z) (hz : |val z| ≤ 1 / 250) :
    Fin64 (smallQ z) ∧ |val (smallQ z)| ≤ 1 / 3 ∧
      |val z * val (smallQ z) - 1 / π * arctan (val z)| ≤ |val z| / 2 ^ 51 := by
  obtain ⟨-, i0, i1⟩ := ip_close
  obtain ⟨⟨f3, h3⟩, ⟨f5, h5⟩, -, -⟩ := ap64_coef
  obtain ⟨fK, -, bK, -, -⟩ := ap64_K
  have hK := K_near
  have b3 : |val (d64 F64.CR.ZData.wC3)| ≤ 1 := by
    have := abs_le_of_sub h3
    have k : |1 / π * (-1 / 3)| ≤ 319 / 1000 * (1 / 3) :=
      pm (by rw [abs_of_pos (by linarith only [i0])]; exact i1) (by norm_num [abs_le])
    linarith only [this, k]
  have b5 : |val (d64 F64.CR.ZData.wC5)| ≤ 1 := by
    have := abs_le_of_sub h5
    have k : |1 / π * (1 / 5)| ≤ 319 / 1000 * (1 / 5) :=
      pm (by rw [abs_of_pos (by linarith only [i0])]; exact i1) (by norm_num [abs_le])
    linarith only [this, k]
  obtain ⟨fS, eS, bS⟩ := rn_mul gz gz hz hz (by norm_num)
  obtain ⟨fa5, e5, ba5⟩ := rn_fma fS f5 f3 bS b5 b3 (by norm_num)
  obtain ⟨fQ, eQ, -⟩ := rn_fma fS fa5 fK bS ba5 bK (by norm_num)
  obtain ⟨hq, hqb⟩ := zq_poly i0 i1 hz h3 h5 hK (zq_rn eS) (zq_rn e5) (zq_rn eQ)
  exact ⟨fQ, hqb, hq⟩

/-- The end: `RN(z·Q + h)`, from an error `d` of `z·Q + h`. -/
private theorem wide_end {z h : Binary64} {f d : ℝ} (gz : Fin64 z) (hz : |val z| ≤ 1 / 250) (fh : Fin64 h)
    (hh : |val h| ≤ 1) (h0 : 1 / 2 ^ 130 ≤ f)
    (hd : |val z * val (smallQ z) + val h - f| ≤ f * d) (hd1 : d ≤ 1 / 2 ^ 49) :
    Fin64 (ExecFloat.Binary.fma z (smallQ z) h) ∧
      |val (ExecFloat.Binary.fma z (smallQ z) h) - f| ≤ 1 / 2 ^ 48 * f := by
  obtain ⟨fQ, bQ, -⟩ := smallQ_near gz hz
  obtain ⟨fy, ey, -⟩ := rn_fma gz fQ fh hz bQ hh (by norm_num)
  refine ⟨fy, ?_⟩
  replace ey := weaken_η ey
  have hf0 : 0 < f := lt_of_lt_of_le (by positivity) h0
  have k1 := abs_le_of_sub hd
  rw [abs_of_pos hf0] at k1
  have k2 := mul_le_mul_of_nonneg_left hd1 hf0.le
  have t := abs_sub_le (val (ExecFloat.Binary.fma z (smallQ z) h)) (val z * val (smallQ z) + val h) f
  linarith only [t, ey, hd, k1, k2, h0]

private theorem atR (a : ℝ) : atanpiR a = 1 / π * arctan a := by unfold atanpiR; ring

/-- `(a - 254)/(1 + 254·a)` in floating point, `n = RN(a - 254)`, `d = RN(254·a + 1)`. -/
private theorem big_quot {N D n d z : ℝ} (hN : 1 ≤ N) (hD : 254 * N ≤ D) (en : |n - N| ≤ N / 2 ^ 52)
    (ed : |d - D| ≤ D / 2 ^ 52) (ez : |z - n / d| ≤ |n / d| / 2 ^ 53 + 1 / 2 ^ 200) :
    |z - N / D| ≤ 1 / 2 ^ 57 := by
  have hN0 : 0 < N := by linarith only [hN]
  have hD0 : 0 < D := by linarith only [hN, hD]
  obtain ⟨d1, d2⟩ := abs_le.1 ed
  obtain ⟨n1, n2⟩ := abs_le.1 en
  have hd0 : 0 < d := by linarith only [d1, hD0]
  have hn0 : 0 < n := by linarith only [n1, hN0]
  have k : |n / d - N / D| ≤ 1 / 2 ^ 58 := by
    rw [div_sub_div _ _ hd0.ne' hD0.ne', abs_div, abs_of_pos (mul_pos hd0 hD0),
      div_le_iff₀ (mul_pos hd0 hD0), show n * D - d * N = (n - N) * D - (d - D) * N by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hD0, abs_of_pos hN0]
    have a1 := mul_le_mul_of_nonneg_right en hD0.le
    have a2 := mul_le_mul_of_nonneg_right ed hN0.le
    have a3 := mul_le_mul_of_nonneg_right hD hD0.le
    have a4 : D * (99 / 100) * D ≤ d * D :=
      mul_le_mul_of_nonneg_right (by linarith only [d1, hD0]) hD0.le
    linarith only [a1, a2, a3, a4, mul_pos hD0 hD0]
  have hq : |n / d| ≤ 1 / 200 := by
    rw [abs_of_pos (div_pos hn0 hd0), div_le_iff₀ hd0]; linarith only [n2, d1, hD, hN0]
  have := abs_sub_le z (n / d) (N / D)
  linarith only [this, k, hq, ez]

/-- **From `255` on**, from `t = 254`. -/
private theorem big_real {κ Q Th Tl z y : ℝ} (hκ0 : 318 / 1000 ≤ κ) (hκ1 : κ ≤ 319 / 1000) (hQ : 255 ≤ Q)
    (hTab : |Th + Tl - arctan 254 * κ| ≤ arctan 254 / 2 ^ 100) (hTl : |Tl| ≤ 1 / 2 ^ 52)
    (hz : |z - (Q - 254) / (1 + Q * 254)| ≤ 1 / 2 ^ 57) (hz1 : |z| ≤ 1 / 250)
    (hy : |y - κ * arctan z| ≤ |z| / 2 ^ 51) :
    3 / 10 ≤ κ * arctan Q ∧ |y + Th - κ * arctan Q| ≤ κ * arctan Q * (1 / 2 ^ 49) := by
  have e := Mathri.Real.arctan_sub_eq (q := Q) (t := 254) (by linarith only [hQ])
  have hH : |(Q - 254) / (1 + Q * 254)| ≤ 1 / 250 := by
    rw [abs_of_pos (div_pos (by linarith only [hQ]) (by linarith only [hQ])),
      div_le_iff₀ (by linarith only [hQ])]
    linarith only [hQ]
  have k := kx_atan_pert (hz1.trans (by norm_num)) hH (hz.trans (by norm_num))
  rw [← e] at k
  have k' := abs_le_of_sub k
  have hA0 : 1 ≤ arctan Q := by
    have hq0 : 0 < Q := by linarith only [hQ]
    have k1 := Real.arctan_inv_of_pos hq0
    have k2 := (le_abs_self _).trans (Mathri.Real.abs_arctan_le Q⁻¹)
    have k3 : |Q⁻¹| ≤ 1 / 255 := by
      rw [abs_of_pos (inv_pos.2 hq0), inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hQ
    linarith only [k1, k2, k3, Real.pi_gt_d2]
  have hA2 : arctan 254 ≤ 2 := by
    have := (Real.arctan_lt_pi_div_two 254).le; linarith only [this, Real.pi_lt_d2]
  have hf : 3 / 10 ≤ κ * arctan Q := by
    have := mul_le_mul hκ0 hA0 (by norm_num) (by linarith only [hκ0]); linarith only [this]
  refine ⟨hf, ?_⟩
  have p := pm (show |κ| ≤ 319 / 1000 by rw [abs_of_nonneg (by linarith only [hκ0])]; exact hκ1) k'
  rw [show y + Th - κ * arctan Q = (y - κ * arctan z) + (Th + Tl - arctan 254 * κ) - Tl +
    κ * (arctan z - (arctan Q - arctan 254)) by ring]
  have t1 := abs_add_le ((y - κ * arctan z) + (Th + Tl - arctan 254 * κ) - Tl)
    (κ * (arctan z - (arctan Q - arctan 254)))
  have t2 := abs_sub ((y - κ * arctan z) + (Th + Tl - arctan 254 * κ)) Tl
  have t3 := abs_add_le (y - κ * arctan z) (Th + Tl - arctan 254 * κ)
  linarith only [t1, t2, t3, p, hz, hy, hz1, hTab, hTl, hA2, hf]

/-- **The kernel of `atanpi`**, on `2^-122 ≤ a ≤ 2^30`. -/
theorem wideAt_near {a : Binary64} {n : ℕ} (fa : Fin64 a) (hn : ExecFloat.Binary.toNatBits a = n)
    (n0 : 2 ^ 52 ≤ n) (va : val a = wordAbs n) (h0 : 1 / 2 ^ 122 ≤ val a) (h1 : val a ≤ 2 ^ 30) :
    Fin64 (wideAt F64.CR.ZData.Th a) ∧
      |val (wideAt F64.CR.ZData.Th a) - atanpiR (val a)| ≤ 1 / 2 ^ 48 * atanpiR (val a) := by
  obtain ⟨-, i0, i1⟩ := ip_close
  obtain ⟨fo, vo⟩ := wOne64_spec
  obtain ⟨fz0, vz0⟩ := sp64_zero64
  have a0 : 0 < val a := lt_of_lt_of_le (by positivity) h0
  have l1 : (0x3f70200000000000#64).toNat = 0x3f70200000000000 := rfl
  have l2 : (0x406fe00000000000#64).toNat = 0x406fe00000000000 := rfl
  rw [atR]
  unfold wideAt wideTW
  dsimp only
  by_cases hl : (bits64 a).toNat < (0x3f70200000000000#64).toNat
  · -- below the table: `z = a`, `h = 0`
    rw [ite_eq_left hl, ite_eq_left hl]
    rw [l1, sp64_bits, hn] at hl
    have hb : val a ≤ 1 / 252 := by
      rw [va]
      refine (sp64_lt n0 hl).le.trans ?_
      unfold wordAbs; norm_num
    have ha1 : |val a| ≤ 1 / 250 := by rw [abs_of_pos a0]; linarith only [hb]
    have fn : Fin64 (a - d64 wZero64) ∧ val (a - d64 wZero64) = val a := by
      obtain ⟨f, v⟩ := sub_ex fa fz0 (by rw [vz0, sub_zero]; exact onGrid_val fa) (by
        rw [vz0, sub_zero]; exact ha1.trans (by norm_num))
      exact ⟨f, by rw [v, vz0, sub_zero]⟩
    have fd : Fin64 (ExecFloat.Binary.fma a (d64 wZero64) (d64 wOne64)) ∧
        val (ExecFloat.Binary.fma a (d64 wZero64) (d64 wOne64)) = 1 := by
      obtain ⟨f, -, -⟩ := rn_fma fa fz0 fo ha1 (B := 1) (C := 1) (by rw [vz0]; norm_num)
        (by rw [vo]; norm_num) (by norm_num)
      refine ⟨f, ?_⟩
      rw [fma_val f, vz0, vo, mul_zero, zero_add, ← vo]; exact roundAt_of_onGrid (onGrid_val fo)
    obtain ⟨gz, vz⟩ := div_ok fn.1 fd.1 (by rw [fd.2]; norm_num) (by
      rw [fn.2, fd.2, div_one]; exact ha1.trans (by norm_num))
    rw [fn.2, fd.2, div_one, roundAt_of_onGrid (onGrid_val fa)] at vz
    generalize (a - d64 wZero64) / ExecFloat.Binary.fma a (d64 wZero64) (d64 wOne64) = z at *
    obtain ⟨-, -, hq⟩ := smallQ_near gz (by rw [vz]; exact ha1)
    have hA : val a * (99 / 100) ≤ arctan (val a) := by
      refine le_trans ?_ (Mathri.Real.div_one_add_sq_le_arctan a0.le)
      rw [le_div_iff₀ (by positivity)]
      have : val a ^ 2 ≤ 1 / 252 ^ 2 := (pow_le_pow_left₀ a0.le hb 2).trans (by norm_num)
      nlinarith only [this, a0]
    have hf : val a * (3 / 10) ≤ 1 / π * arctan (val a) := by
      have := mul_le_mul i0 hA (by positivity) (by linarith only [i0]); linarith only [this, a0]
    refine wide_end gz (by rw [vz]; exact ha1) fz0 (by rw [vz0]; norm_num) (by
      linarith only [hf, h0]) (d := 1 / 2 ^ 49) ?_ le_rfl
    rw [vz0, add_zero]
    rw [vz, abs_of_pos a0] at hq
    rw [vz]
    linarith only [hq, hf, a0]
  rw [ite_eq_right hl, ite_eq_right hl]
  by_cases hh : (bits64 a).toNat < (0x406fe00000000000#64).toNat
  · -- on the table
    rw [ite_eq_left hh]
    have h56 : 1 / 2 ^ 56 ≤ val a := by
      have hn' := not_lt.1 hl
      rw [l1, sp64_bits, hn] at hn'
      rw [va]
      refine le_trans ?_ (sp64_le (a := 0x3f70200000000000) (by norm_num) hn')
      unfold wordAbs; norm_num
    obtain ⟨k, hk, ft, htv, hidx, hQt, hg, ht0, ht1, hQ0, hq1⟩ := a64TWX_spec fa h56 hl hh
    obtain ⟨fTh, fTl, -, hTl, hTab⟩ := piSlot_spec hk (F64.CR.ZData.slots hk)
    have eH : a64Tab F64.CR.ZData.Th ((a64TW a - BitVec.ofNat 64 wT02) >>> 46) =
        d64 (F64.CR.ZData.Th.getD k 0).toNat := hidx _ F64.CR.ZData.lenH
    rw [eH]
    generalize d64 (F64.CR.ZData.Th.getD k 0).toNat = Th at *
    generalize d64 (F64.CR.ZData.Tl.getD k 0).toNat = Tl at *
    rw [← htv] at hQt hg ht0 ht1 hTab
    generalize d64 (a64TW a).toNat = t at *
    obtain ⟨gzh, -, -, -, -, hz, -⟩ := a64ZRed fa ft hQ0 hq1 hQt hg ht0 ht1
    change Fin64 (ExecFloat.Binary.fma (a64ZH a t) (smallQ (a64ZH a t)) Th) ∧
      |val (ExecFloat.Binary.fma (a64ZH a t) (smallQ (a64ZH a t)) Th) - _| ≤ _
    generalize a64ZH a t = z at *
    obtain ⟨hTh0, hTh1, hz3, hz1, hA0, -⟩ := kp_pre i0 i1 hQ0 hQt hTab hTl hz
    have hz2 : |val z| ≤ 1 / 250 := by
      have := abs_le_of_sub hz
      linarith only [this, (kx_Hb a0 hQt).2]
    have hTla : |val Tl| ≤ 1 / 2 ^ 52 := by linarith only [hTl, hTh1]
    obtain ⟨-, hqb, hq⟩ := smallQ_near gzh hz2
    have hv := zq_real i0 i1 hQ0 hQt hTab hTla hz hq hqb (r := val z * val (smallQ z) + val Tl)
      (by rw [sub_self, abs_zero]; positivity) hz1
    have hA9 : 1 / 2 ^ 9 ≤ arctan (val a) := by
      refine le_trans ?_ (arctan_strictMono.monotone hQ0)
      refine le_trans ?_ (Mathri.Real.div_one_add_sq_le_arctan (by norm_num))
      norm_num
    have hf : 1 / 2 ^ 11 ≤ 1 / π * arctan (val a) := by
      have := mul_le_mul i0 hA9 (by positivity) (by linarith only [i0]); linarith only [this]
    refine wide_end gzh hz2 fTh (by rw [abs_of_nonneg (le_trans (by positivity) hTh0)]; linarith only [hTh1])
      (by linarith only [hf]) (d := 1 / 2 ^ 49) ?_ le_rfl
    have hzb : |val z * val (smallQ z)| ≤ 1 / 16 * val Th * (1 / 3) :=
      pm (hz3.trans (by linarith only [hTh0])) hqb
    rw [mul_comm (arctan (val a))] at hv
    have hTh2 : val Th ≤ 2 * (1 / π * arctan (val a)) := by
      have b1 := (abs_le.1 hv).2
      have b2 := (abs_le.1 hzb).1
      have b3 := (abs_le.1 hTl).1
      linarith only [b1, b2, b3, hf]
    have t := abs_sub (val Th + (val z * val (smallQ z) + val Tl) - 1 / π * arctan (val a)) (val Tl)
    rw [show val Th + (val z * val (smallQ z) + val Tl) - 1 / π * arctan (val a) - val Tl =
      val z * val (smallQ z) + val Th - 1 / π * arctan (val a) by ring] at t
    linarith only [t, hv, hTl, hTh2, hf]
  · -- from `255` on: `t = 254`
    rw [ite_eq_right hh]
    have hQ : 255 ≤ val a := by
      have hn' := not_lt.1 hh
      rw [l2, sp64_bits, hn] at hn'
      rw [va]
      refine le_trans ?_ (sp64_le (a := 0x406fe00000000000) (by norm_num) hn')
      unfold wordAbs; norm_num
    obtain ⟨ft, htv⟩ : Fin64 (d64 (0x406fc00000000000#64).toNat) ∧
        val (d64 (0x406fc00000000000#64).toNat) = 254 := by
      have hw : ExecFloat.Binary.toNatBits (d64 (0x406fc00000000000#64).toNat) = 0x406fc00000000000 :=
        toNatBits_ofNatBits_lt 0x406fc00000000000 (by norm_num)
      have ff : Fin64 (d64 (0x406fc00000000000#64).toNat) := by
        show ExecFloat.Binary.isFinite _ = true
        rw [fin_iff_word64, hw]; norm_num
      refine ⟨ff, ?_⟩
      rw [val_word ff (by rw [hw]; norm_num), hw]
      unfold wordAbs; norm_num
    obtain ⟨fTh, fTl, hTh0, hTl, hTab⟩ := piSlot_spec (k := 1023) (by norm_num) (F64.CR.ZData.slots (by norm_num))
    have eT : ((a64T2 1023 : ℚ) : ℝ) = 254 := by unfold a64T2; norm_num
    rw [eT] at hTab
    have eH : a64Tab F64.CR.ZData.Th ((0x406fc00000000000#64 - BitVec.ofNat 64 wT02) >>> 46) =
        d64 (F64.CR.ZData.Th.getD 1023 0).toNat := by
      unfold a64Tab
      rw [F64.CR.ZData.lenH]
      have : (((0x406fc00000000000#64 - BitVec.ofNat 64 wT02) >>> 46).setWidth 32).toNat % 1024 = 1023 := by
        decide
      rw [this]
    rw [eH]
    generalize d64 (F64.CR.ZData.Th.getD 1023 0).toNat = Th at *
    generalize d64 (F64.CR.ZData.Tl.getD 1023 0).toNat = Tl at *
    generalize d64 (0x406fc00000000000#64).toNat = t at *
    have hA2 : arctan 254 ≤ 2 := by
      have := (Real.arctan_lt_pi_div_two 254).le; linarith only [this, Real.pi_lt_d2]
    have hTh1 : val Th ≤ 1 := by
      have b1 := (abs_le.1 hTab).2
      have b3 := (abs_le.1 hTl).1
      have b4 : arctan 254 * (1 / π) ≤ 2 * (319 / 1000) :=
        mul_le_mul hA2 i1 (by linarith only [i0]) (by norm_num)
      linarith only [b1, b3, b4, hA2]
    have hTla : |val Tl| ≤ 1 / 2 ^ 52 := by linarith only [hTl, hTh1]
    have haa : |val a| ≤ 2 ^ 30 := by rw [abs_of_pos a0]; exact h1
    have hta : |val t| ≤ 2 ^ 8 := by rw [htv]; norm_num
    obtain ⟨fn, en, an⟩ := rn_sub fa ft haa hta (by norm_num)
    obtain ⟨fd, ed, -⟩ := rn_fma fa ft fo haa hta (C := 1) (by rw [vo]; norm_num) (by norm_num)
    rw [htv] at en ed
    rw [vo] at ed
    replace en := weaken_η en
    replace ed := weaken_η ed
    rw [abs_of_pos (a := val a - 254) (by linarith only [hQ])] at en
    rw [abs_of_pos (a := val a * 254 + 1) (by linarith only [hQ])] at ed
    generalize a - t = nn at *
    generalize ExecFloat.Binary.fma a t (d64 wOne64) = dd at *
    have hdd : 1 / 2 ≤ val dd := by have := (abs_le.1 ed).1; linarith only [this, hQ]
    obtain ⟨gz, ez, -⟩ := rn_div fn fd an hdd (by norm_num)
    replace ez := weaken_η ez
    generalize nn / dd = z at *
    have hz := big_quot (N := val a - 254) (D := 1 + val a * 254) (z := val z) (n := val nn) (d := val dd)
      (by linarith only [hQ]) (by linarith only [hQ]) (by linarith only [en, hQ])
      (by rw [add_comm 1]; linarith only [ed, hQ]) (by linarith only [ez])
    have hH : |(val a - 254) / (1 + val a * 254)| ≤ 1 / 254 := by
      rw [abs_of_pos (div_pos (by linarith only [hQ]) (by linarith only [hQ])),
        div_le_iff₀ (by linarith only [hQ])]
      linarith only [hQ]
    have hz2 : |val z| ≤ 1 / 250 := by have := abs_le_of_sub hz; linarith only [this, hH]
    obtain ⟨-, -, hq⟩ := smallQ_near gz hz2
    obtain ⟨hf, hv⟩ := big_real i0 i1 hQ hTab hTla hz hz2 hq
    exact wide_end gz hz2 fTh (by rw [abs_of_pos hTh0]; exact hTh1) (by linarith only [hf]) hv le_rfl

/-! ## The kernel of `asinpi` and `acospi` below `2^-6` -/

open Mathri.Sinh Mathri.Atan.F64.P0.SqData F64.P0 in
/-- The polynomial cut after `s³`, against `arcsin(z)/π`. -/
private theorem small_real {z G K : ℝ} (hz : |z| ≤ 1 / 64) (hK : |K - 1 / π| ≤ 1 / 2 ^ 53)
    (hG : |G - (z * z * (z * z * (z * z * ((8191658768856565 / 2 ^ 59 : ℚ) : ℝ) +
      ((6880993367072401 / 2 ^ 58 : ℚ) : ℝ)) + ((7645548185630211 / 2 ^ 57 : ℚ) : ℝ)) + K)| ≤ 1 / 2 ^ 53) :
    |z * G - 1 / π * arcsin z| ≤ |z| / 2 ^ 51 := by
  obtain ⟨-, i0, i1⟩ := ip_close
  have hs0 : 0 ≤ z * z := mul_self_nonneg z
  have hs1 : z * z ≤ 1 / 4096 := by
    rw [← abs_mul_abs_self]
    exact (mul_le_mul hz hz (abs_nonneg z) (by norm_num)).trans (by norm_num)
  have hn := AsinPoly.near hs0 (by linarith only [hs1])
  have hP := sqP_le hs0 (by linarith only [hs1])
  have ha := sq_approx (z := z) (hz.trans (by norm_num))
  rw [sq] at ha
  have hR : |hb (AsinPoly.csT.drop 3) (z * z)| ≤ 1 / 64 := by
    have h := hb_abs_le (AsinPoly.csT.drop 3) (b := 1 / 4096) hs0 (by norm_num; linarith only [hs1])
    have : hbAbs (AsinPoly.csT.drop 3) (1 / 4096) ≤ 1 / 64 := by decide +kernel
    exact h.trans (((Rat.cast_le (K := ℝ)).2 this).trans (by norm_num))
  have eT : hb AsinPoly.csT (z * z) = ((7645548185630211 / 2 ^ 57 : ℚ) : ℝ) +
      z * z * (((6880993367072401 / 2 ^ 58 : ℚ) : ℝ) + z * z * (((8191658768856565 / 2 ^ 59 : ℚ) : ℝ) +
        z * z * hb (AsinPoly.csT.drop 3) (z * z))) := rfl
  rw [eT] at hn
  generalize ((8191658768856565 / 2 ^ 59 : ℚ) : ℝ) = c3 at *
  generalize ((6880993367072401 / 2 ^ 58 : ℚ) : ℝ) = c2 at *
  generalize ((7645548185630211 / 2 ^ 57 : ℚ) : ℝ) = c1 at *
  generalize hb (AsinPoly.csT.drop 3) (z * z) = R at *
  generalize hb sqP (z * z) = P at *
  have hq := piQ_near
  generalize (piQ : ℝ) = q at *
  have hS : |z * z| ≤ 1 / 4096 := by rw [abs_of_nonneg hs0]; exact hs1
  have k1 := pm hS hn
  have k2 := pm hS (pm hq hP)
  have k3 := pm hS (pm hS (pm hS (pm hS hR)))
  have hin : |G - 1 / π * (1 + z * z * P)| ≤ 3 / 2 ^ 53 := by
    rw [show G - 1 / π * (1 + z * z * P) =
      (G - (z * z * (z * z * (z * z * c3 + c2) + c1) + K)) + (K - 1 / π) +
        z * z * (c1 + z * z * (c2 + z * z * (c3 + z * z * R)) - q * P) +
        (z * z * ((q - 1 / π) * P) - z * z * (z * z * (z * z * (z * z * R)))) by ring]
    have t1 := abs_add4 (G - (z * z * (z * z * (z * z * c3 + c2) + c1) + K)) (K - 1 / π)
      (z * z * (c1 + z * z * (c2 + z * z * (c3 + z * z * R)) - q * P))
      (z * z * ((q - 1 / π) * P) - z * z * (z * z * (z * z * (z * z * R))))
    have t2 := abs_sub (z * z * ((q - 1 / π) * P)) (z * z * (z * z * (z * z * (z * z * R))))
    linarith only [t1, t2, k1, k2, k3, hG, hK]
  have j1 := pm (le_refl |z|) hin
  have j2 := pm (show |1 / π| ≤ 319 / 1000 by rw [abs_of_nonneg (by linarith only [i0])]; exact i1) ha
  rw [show z * G - 1 / π * arcsin z = z * (G - 1 / π * (1 + z * z * P)) -
    1 / π * (arcsin z - (z + z ^ 3 * P)) by ring]
  refine (abs_sub _ _).trans ?_
  linarith only [j1, j2, abs_nonneg z]

/-- `z·G(z²)` near `arcsin(z)/π`. -/
private theorem smallG_near {z : Binary64} (gz : Fin64 z) (hz : |val z| ≤ 1 / 64) :
    Fin64 (smallG z) ∧ |val (smallG z)| ≤ 1 ∧
      |val z * val (smallG z) - 1 / π * arcsin (val z)| ≤ |val z| / 2 ^ 51 := by
  obtain ⟨fK, -, bK, -, -⟩ := ap64_K
  obtain ⟨f1, v1⟩ := F64.P0.AsinPoly.d1_spec
  obtain ⟨f2, v2⟩ := F64.P0.AsinPoly.d2_spec
  obtain ⟨f3, v3⟩ := F64.P0.AsinPoly.d3_spec
  obtain ⟨fS, eS, bS⟩ := sq_mulB gz gz (sq_self _) (sq_self _) hz hz (M := 1 / 4096) (E := 1 / 2 ^ 64)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨fa, ea, ba⟩ := sq_fmaB fS f3 f2 eS (sq_self _) (sq_self _) bS
    (show |val (d64 F64.P0.AsinPoly.wD3)| ≤ 1 / 32 by rw [v3]; norm_num [abs_le])
    (show |val (d64 F64.P0.AsinPoly.wD2)| ≤ 1 / 32 by rw [v2]; norm_num [abs_le])
    (M := 1 / 16) (E := 1 / 2 ^ 56) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨fb, eb, bb⟩ := sq_fmaB fS fa f1 eS ea (sq_self _) bS ba
    (show |val (d64 F64.P0.AsinPoly.wD1)| ≤ 1 / 16 by rw [v1]; norm_num [abs_le])
    (M := 1 / 8) (E := 1 / 2 ^ 56) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨fG, eG, bG⟩ := sq_fmaB fS fb fK eS eb (sq_self _) bS bb bK
    (M := 1 / 2) (E := 1 / 2 ^ 53) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fG, ?_, small_real hz K_near (by rw [← v1, ← v2, ← v3]; exact eG)⟩
  have := abs_le_of_sub eG
  linarith only [show |val (smallG z)| ≤ _ from this, bG]

/-- **Below `2^-6`**: `z·G` and `1/2 - z·G`. -/
private theorem small_near {z : Binary64} (gz : Fin64 z) (hz : |val z| ≤ 1 / 64) (h0 : 1 / 2 ^ 122 ≤ |val z|) :
    (Fin64 (z * smallG z) ∧ 1 / 2 ^ 124 ≤ |asinpiR (val z)| ∧ |asinpiR (val z)| ≤ 4 ∧
      |val (z * smallG z) - asinpiR (val z)| ≤ 1 / 2 ^ 48 * |asinpiR (val z)|) ∧
    (Fin64 (ExecFloat.Binary.fma (-z) (smallG z) (d64 wHalf64)) ∧ 1 / 2 ^ 124 ≤ |acospiR (val z)| ∧
      |acospiR (val z)| ≤ 4 ∧ |val (ExecFloat.Binary.fma (-z) (smallG z) (d64 wHalf64)) - acospiR (val z)| ≤
        1 / 2 ^ 48 * |acospiR (val z)|) := by
  obtain ⟨-, i0, i1⟩ := ip_close
  obtain ⟨fG, bG, hG⟩ := smallG_near gz hz
  obtain ⟨fh, vh⟩ : Fin64 (d64 wHalf64) ∧ val (d64 wHalf64) = 1 / 2 := by
    obtain ⟨f, v⟩ := of_decodes (w := wHalf64) (q := 1 / 2) (by decide +kernel)
    exact ⟨f, by rw [show val (d64 wHalf64) = _ from v]; norm_num⟩
  have eA : asinpiR (val z) = 1 / π * arcsin (val z) := by unfold asinpiR; ring
  have eC : acospiR (val z) = 1 / 2 - 1 / π * arcsin (val z) := by
    unfold acospiR; rw [arccos_eq_pi_div_two_sub_arcsin]; field_simp
  have hs : |val z| ≤ |arcsin (val z)| := by
    rw [Atan.abs_arcsin]
    have a := Real.sin_le (Real.arcsin_nonneg.2 (abs_nonneg (val z)))
    rwa [Real.sin_arcsin (by linarith only [abs_nonneg (val z)]) (by linarith only [hz])] at a
  have hu : |arcsin (val z)| ≤ 2 * |val z| := by
    have ha := abs_le_of_sub (sq_approx (z := val z) (hz.trans (by norm_num)))
    have hs1 : val z ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hz 2).trans (by norm_num)
    have hP := sqP_le (sq_nonneg (val z)) hs1
    have k := pm (le_refl |val z|) (pm (show |val z ^ 2| ≤ 1 / 4 by rw [abs_of_nonneg (sq_nonneg _)]; exact hs1) hP)
    rw [show val z * (val z ^ 2 * Mathri.Sinh.hb F64.P0.SqData.sqP (val z ^ 2)) =
      val z ^ 3 * Mathri.Sinh.hb F64.P0.SqData.sqP (val z ^ 2) by ring] at k
    have t := abs_add_le (val z) (val z ^ 3 * Mathri.Sinh.hb F64.P0.SqData.sqP (val z ^ 2))
    linarith only [ha, k, t, abs_nonneg (val z)]
  have l1 : 318 / 1000 * |val z| ≤ |1 / π * arcsin (val z)| := by
    rw [abs_mul, abs_of_nonneg (a := 1 / π) (by linarith only [i0])]
    exact mul_le_mul i0 hs (abs_nonneg _) (by linarith only [i0])
  have l2 : |1 / π * arcsin (val z)| ≤ 319 / 1000 * (2 * |val z|) :=
    pm (by rw [abs_of_nonneg (by linarith only [i0])]; exact i1) hu
  constructor
  · rw [eA]
    obtain ⟨fy, ey, -⟩ := rn_mul gz fG hz bG (by norm_num)
    replace ey := weaken_η ey
    refine ⟨fy, by linarith only [l1, h0], by linarith only [l2, hz], ?_⟩
    have t := abs_sub_le (val (z * smallG z)) (val z * val (smallG z)) (1 / π * arcsin (val z))
    have t2 := abs_le_of_sub hG
    linarith only [t, t2, ey, hG, l1, l2, h0]
  · rw [eC]
    obtain ⟨fy, ey, -⟩ := rn_fma (neg_fin gz) fG fh (A := 1 / 64) (by rw [val_neg gz, abs_neg]; exact hz) bG
      (C := 1 / 2) (by rw [vh]; norm_num) (by norm_num)
    rw [val_neg gz, vh] at ey
    replace ey := weaken_η ey
    generalize 1 / π * arcsin (val z) = F at *
    have hF : |F| ≤ 1 / 100 := by linarith only [l2, hz]
    obtain ⟨F1, F2⟩ := abs_le.1 hF
    have hpos : 0 < 1 / 2 - F := by linarith only [F2]
    rw [abs_of_pos hpos]
    refine ⟨fy, by linarith only [F2], by linarith only [F1], ?_⟩
    have e1 : |-val z * val (smallG z) + 1 / 2 - (1 / 2 - F)| ≤ |val z| / 2 ^ 51 := by
      rw [show -val z * val (smallG z) + 1 / 2 - (1 / 2 - F) = -(val z * val (smallG z) - F) by ring, abs_neg]
      exact hG
    have t := abs_sub_le (val (ExecFloat.Binary.fma (-z) (smallG z) (d64 wHalf64)))
      (-val z * val (smallG z) + 1 / 2) (1 / 2 - F)
    have t2 := abs_le_of_sub e1
    rw [abs_of_pos hpos] at t2
    linarith only [t, t2, ey, e1, hz, F1, F2]

/-! ## The constants -/

/-- The four consecutive pairs of binary32 values next to `±1/2`. -/
private theorem half_words :
    (F32.Fin32 (ExecFloat.Binary.ofNatBits 0x3effffff) ∧
      F32.val (ExecFloat.Binary.ofNatBits 0x3effffff) = 1 / 2 - 1 / 2 ^ 25) ∧
    (F32.Fin32 (ExecFloat.Binary.ofNatBits 0x3f000000) ∧
      F32.val (ExecFloat.Binary.ofNatBits 0x3f000000) = 1 / 2) ∧
    (F32.Fin32 (ExecFloat.Binary.ofNatBits 0x3f000001) ∧
      F32.val (ExecFloat.Binary.ofNatBits 0x3f000001) = 1 / 2 + 1 / 2 ^ 24) ∧
    (F32.Fin32 (ExecFloat.Binary.ofNatBits 0xbf000000) ∧
      F32.val (ExecFloat.Binary.ofNatBits 0xbf000000) = -(1 / 2)) ∧
    F32.Fin32 (ExecFloat.Binary.ofNatBits 0xbeffffff) ∧
      F32.val (ExecFloat.Binary.ofNatBits 0xbeffffff) = -(1 / 2 - 1 / 2 ^ 25) := by
  have a1 := F32.of_decodes (w := 0x3effffff) (q := 1 / 2 - 1 / 2 ^ 25) (by decide +kernel)
  have a2 := F32.of_decodes (w := 0x3f000000) (q := 1 / 2) (by decide +kernel)
  have a3 := F32.of_decodes (w := 0x3f000001) (q := 1 / 2 + 1 / 2 ^ 24) (by decide +kernel)
  have a4 := F32.of_decodes (w := 0xbf000000) (q := -(1 / 2)) (by decide +kernel)
  have a5 := F32.of_decodes (w := 0xbeffffff) (q := -(1 / 2 - 1 / 2 ^ 25)) (by decide +kernel)
  exact ⟨⟨a1.1, by rw [a1.2]; norm_num⟩, ⟨a2.1, by rw [a2.2]; norm_num⟩, ⟨a3.1, by rw [a3.2]; norm_num⟩,
    ⟨a4.1, by rw [a4.2]; norm_num⟩, a5.1, by rw [a5.2]; norm_num⟩

/-- Consecutive binary32 values enclose strictly what lies strictly between them. -/
private theorem between {a b : Binary32} {f : ℝ} (fa : F32.Fin32 a) (fb : F32.Fin32 b) (a0 : F32.val a ≠ 0)
    (b0 : F32.val b ≠ 0) (h : ∀ z : Binary32, F32.Fin32 z → F32.val a < F32.val z → F32.val b ≤ F32.val z)
    (h1 : F32.val a < f) (h2 : f < F32.val b) : F32.EnclX a b f := by
  refine F32.enclX_of ⟨.inr ⟨fa, h1.le⟩, .inr ⟨fb, h2.le⟩, fun z hz hlo hhi => ?_⟩ (fun z hz e => ?_)
    (fun _ _ e => absurd e a0) (fun _ _ e => absurd e b0)
  · rcases hlo with hlo | ⟨-, hlo⟩
    · exact absurd (hlo ▸ fa) (by decide)
    rcases hhi with hhi | ⟨-, hhi⟩
    · exact absurd (hhi ▸ fb) (by decide)
    exact absurd (h z hz hlo) (not_le.2 hhi)
  · have := h z hz (by rw [e]; exact h1)
    rw [e] at this; exact absurd this (not_le.2 h2)

/-- Just below `1/2`. -/
private theorem half_below {f : ℝ} (h1 : 1 / 2 - 1 / 2 ^ 25 < f) (h2 : f < 1 / 2) :
    F32.EnclX (ExecFloat.Binary.ofNatBits 0x3effffff) (ExecFloat.Binary.ofNatBits 0x3f000000) f := by
  obtain ⟨⟨f1, v1⟩, ⟨f2, v2⟩, -⟩ := half_words
  have hN := (F32.next_spec f1 (by rw [v1]; norm_num)).2
  rw [F32.toNatBits_ofNatBits32 _ (by norm_num)] at hN
  exact between f1 f2 (by rw [v1]; norm_num) (by rw [v2]; norm_num) (fun z hz h => (hN z hz h).2)
    (by rw [v1]; exact h1) (by rw [v2]; exact h2)

/-- Just above `1/2`. -/
private theorem half_above {f : ℝ} (h1 : 1 / 2 < f) (h2 : f < 1 / 2 + 1 / 2 ^ 24) :
    F32.EnclX (ExecFloat.Binary.ofNatBits 0x3f000000) (ExecFloat.Binary.ofNatBits 0x3f000001) f := by
  obtain ⟨-, ⟨f1, v1⟩, ⟨f2, v2⟩, -⟩ := half_words
  have hN := (F32.next_spec f1 (by rw [v1]; norm_num)).2
  rw [F32.toNatBits_ofNatBits32 _ (by norm_num)] at hN
  exact between f1 f2 (by rw [v1]; norm_num) (by rw [v2]; norm_num) (fun z hz h => (hN z hz h).2)
    (by rw [v1]; exact h1) (by rw [v2]; exact h2)

/-- Just above `-1/2`. -/
private theorem neg_half {f : ℝ} (h1 : -(1 / 2) < f) (h2 : f < -(1 / 2 - 1 / 2 ^ 25)) :
    F32.EnclX (ExecFloat.Binary.ofNatBits 0xbf000000) (ExecFloat.Binary.ofNatBits 0xbeffffff) f := by
  obtain ⟨-, -, -, ⟨f1, v1⟩, f2, v2⟩ := half_words
  have hN := (F32.next_neg f1 (by rw [v1]; norm_num)).2.2
  rw [F32.toNatBits_ofNatBits32 _ (by norm_num)] at hN
  exact between f1 f2 (by rw [v1]; norm_num) (by rw [v2]; norm_num) hN (by rw [v1]; exact h1)
    (by rw [v2]; exact h2)

/-- The pair of words `a` for a negative word, `b` for the others. -/
def constPair (a b : BitVec 32 × BitVec 32) (ux : BitVec 32) : Binary32 × Binary32 :=
  if (0x7fffffff#32).toNat < ux.toNat then
    (ExecFloat.Binary.ofNatBits a.1.toNat, ExecFloat.Binary.ofNatBits a.2.toNat) else
    (ExecFloat.Binary.ofNatBits b.1.toNat, ExecFloat.Binary.ofNatBits b.2.toNat)

/-- Off its range `constF` is the slow path. -/
private theorem constF_slow {lo len : BitVec 32} (hl : lo.toNat + len.toNat ≤ 2 ^ 31)
    (c : BitVec 32 → Binary32 × Binary32) (slow : Binary32 → Binary32 × Binary32) {x : Binary32}
    (h : ¬ (lo.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < lo.toNat + len.toNat)) : constF lo len c slow x = slow x := by
  unfold constF
  rw [ite_eq_right fun hc => h ((row32_range x hl).1 hc)]

/-- The constants enclose `f` when both do, each for its sign. -/
private theorem constF_encl {lo len : BitVec 32} (hl : lo.toNat + len.toNat ≤ 2 ^ 31)
    {a b : BitVec 32 × BitVec 32} {slow : Binary32 → Binary32 × Binary32} {x : Binary32} {f : ℝ}
    (hc : lo.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 →
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < lo.toNat + len.toNat →
      (2 ^ 31 ≤ ExecFloat.Binary.toNatBits x → F32.EnclX (ExecFloat.Binary.ofNatBits a.1.toNat)
        (ExecFloat.Binary.ofNatBits a.2.toNat) f) ∧
      (ExecFloat.Binary.toNatBits x < 2 ^ 31 → F32.EnclX (ExecFloat.Binary.ofNatBits b.1.toNat)
        (ExecFloat.Binary.ofNatBits b.2.toNat) f))
    (hs : F32.EnclX (slow x).1 (slow x).2 f) :
    F32.EnclX (constF lo len (constPair a b) slow x).1 (constF lo len (constPair a b) slow x).2 f := by
  unfold constF
  split_ifs with h
  · rw [row32_range x hl] at h
    obtain ⟨hn, hp⟩ := hc h.1 h.2
    have e : (wordOf x).toNat = ExecFloat.Binary.toNatBits x := by
      unfold wordOf; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (F32.bits32_lt x)
    have l : (0x7fffffff#32).toNat = 2 ^ 31 - 1 := rfl
    unfold constPair
    rw [e, l]
    split_ifs with h31
    · exact hn (by omega)
    · exact hp (by omega)
  · exact hs

/-! ## The sizes -/

/-- `|x|` from its word, from `2^-122` on. -/
private theorem wide_size {x : Binary32} (hw0 : 0x02800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000) :
    F32.Fin32 x ∧ 1 / 2 ^ 122 ≤ |F32.val x| := by
  have hx : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
  obtain ⟨hv, -, -⟩ := Atan.Row.word_ext hx rfl (by omega)
  refine ⟨hx, ?_⟩
  rw [hv, Atan.Row.abs32]
  have h1 : (2 : ℝ) ^ (-145 : ℤ) ≤ 2 ^ (((ExecFloat.Binary.toNatBits x % 2 ^ 31 / 2 ^ 23 : ℕ) : ℤ) - 150) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h2 : (2 : ℝ) ^ 23 ≤ ((2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 31 % 2 ^ 23 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_right _ _
  exact (show (1 : ℝ) / 2 ^ 122 = 2 ^ 23 * 2 ^ (-145 : ℤ) by norm_num).trans_le
    (mul_le_mul h2 h1 (by positivity) (by positivity))

/-- `|x|` against the value of a word. -/
private theorem wide_cmp {x : Binary32} (hx : F32.Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c) {v : ℝ}
    (hv : F32.wordAbs32 c = v) : (ExecFloat.Binary.toNatBits x % 2 ^ 31 < c → |F32.val x| < v) ∧
      (c ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 → v ≤ |F32.val x|) := by
  have k := F32.word_cmp32 hx hc
  rw [hv] at k
  refine ⟨k.1, fun h => ?_⟩
  rcases Nat.lt_or_ge c (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h' | h'
  · exact (k.2.2 h').le
  · exact (k.2.1 (by omega)).ge

/-! ## `atanpi` -/

/-- The kernel near `atanpi x`. -/
private theorem coreW_near {x : Binary32} (hw0 : 0x02800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4b22f984) :
    ∃ y, coreW F64.CR.ZData.Th (wordOf x &&& 0x7fffffff#32) (Atan.Row.word64 (extF x)) = y ∧
      Fin64 y ∧ 1 / 2 ^ 124 ≤ |atanpiR (F32.val x)| ∧ |atanpiR (F32.val x)| ≤ 4 ∧
        |val y - atanpiR (F32.val x)| ≤ 1 / 2 ^ 48 * |atanpiR (F32.val x)| := by
  obtain ⟨hx, h0⟩ := wide_size hw0 (by omega)
  obtain ⟨-, hm, -⟩ := Atan.Row.word_ext hx rfl (by omega)
  obtain ⟨fe, ve⟩ := ext_spec hx
  have h1 := (wide_cmp hx (c := 0x4b22f984) (v := 10680708) (by norm_num)
    (by unfold F32.wordAbs32; norm_num)).1 hw1
  have hm0 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits (extF x) % 2 ^ 63 := by
    rw [hm]; unfold Atan.Row.mag64; omega
  obtain ⟨fa, ta, va, vb⟩ := sp64_abs fe hm0
  have eV : wordAbs (ExecFloat.Binary.toNatBits (extF x) % 2 ^ 63) = |F32.val x| := by
    rw [← vb, ve]
  obtain ⟨fy, hy⟩ := wideAt_near fa ta hm0 va (by rw [va, eV]; exact h0)
    (by rw [va, eV]; exact h1.le.trans (by norm_num))
  rw [va, eV] at hy
  have hb : 1 / 2 ^ 124 ≤ atanpiR |F32.val x| ∧ atanpiR |F32.val x| ≤ 4 := by
    generalize |F32.val x| = a at h0
    have g1 := (Mathri.Real.div_one_add_sq_le_arctan (x := 1 / 2 ^ 122) (by norm_num)).trans
      (arctan_mono h0)
    have g2 : (99 / 100 / 2 ^ 122 : ℝ) ≤ arctan a := le_trans (by norm_num) g1
    have g3 := arctan_lt_pi_div_two a
    have p0 := Real.pi_pos
    have p4 := Real.pi_lt_d2
    unfold atanpiR
    rw [le_div_iff₀ p0, div_le_iff₀ p0]
    exact ⟨by linarith only [g2, p4], by linarith only [g3, p0]⟩
  obtain ⟨fz, ez, hz⟩ := withSign_near (g := atanpiR) atanpiR_neg (ε := 1 / 2 ^ 48) (by norm_num) hx (by omega)
    hb.1 fy hy
  exact ⟨_, rfl, fz, by rw [ez]; exact hb.1, by rw [ez]; exact hb.2, hz⟩

/-- `atanpi a` from `2^25/π` on. -/
private theorem atanpiR_half {a : ℝ} (ha : 10680708 ≤ a) :
    1 / 2 - 1 / 2 ^ 25 < atanpiR a ∧ atanpiR a < 1 / 2 := by
  have ha0 : 0 < a := by linarith only [ha]
  have hpi := Real.pi_gt_d20
  have e := arctan_inv_of_pos ha0
  have hi : arctan a⁻¹ ≤ a⁻¹ := by
    have := Mathri.Real.abs_arctan_le a⁻¹
    rw [abs_of_pos (inv_pos.2 ha0)] at this
    exact (le_abs_self _).trans this
  have hai : a⁻¹ ≤ 1 / 10680708 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) ha
  have h1 := arctan_lt_pi_div_two a
  unfold atanpiR
  constructor
  · rw [lt_div_iff₀ pi_pos]
    norm_num at hpi
    linarith only [e, hi, hai, hpi]
  · rw [div_lt_iff₀ pi_pos]; linarith only [h1]

/-- The slow path of `atanpif_in` around `slow`. -/
def atanWideSlow (slow : Binary32 → Binary32 × Binary32) : Binary32 → Binary32 × Binary32 :=
  constF 0x4b22f984#32 0x345d067c#32 (constPair (0xbf000000#32, 0xbeffffff#32) (0x3effffff#32, 0x3f000000#32)) slow

/-- **`atanpif_in` on every ordinary input**, given a slow path that holds in every mode. -/
theorem atanWide_spec {slow : Fn1I} (hS : ∀ m, AtanpiSpec32In (slow.runM m)) (cold name : String) (m : Mode) :
    AtanpiSpec32In ((wideIn32 0x02800000#32 0x48a2f984#32 (coreWKIR F64.CR.ZData.Th)
      (constSlowIR 0x4b22f984#32 0x345d067c#32 (0xbf000000#32, 0xbeffffff#32) (0x3effffff#32, 0x3f000000#32) slow
        cold) slow cold name).runM m) := by
  refine wideIn32_spec _ cold name ?_ hS m
  obtain ⟨s1, s2, s3, s4, s5⟩ := slow.runM_nearest ▸ hS .nearest
  rw [show Fn1I.run _ = _ from funext (wideIn32RN_run (s := atanWideSlow slow.run)
    (rest_const (fun _ => rfl) slow cold) name (fun aw w x _ => coreWKIR_eval _ aw w x))]
  have out : ∀ {x : Binary32}, ¬ (0x02800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000) →
      rowInF32 0x02800000#32 0x48a2f984#32 (coreW F64.CR.ZData.Th) (atanWideSlow slow.run) x = slow.run x := by
    intro x h
    have l1 : (0x02800000#32).toNat = 0x02800000 ∧ (0x48a2f984#32).toNat = 0x48a2f984 := ⟨rfl, rfl⟩
    have l2 : (0x4b22f984#32).toNat = 0x4b22f984 ∧ (0x345d067c#32).toNat = 0x345d067c := ⟨rfl, rfl⟩
    rw [rowInF32_slow (by decide) _ _ (by rw [l1.1, l1.2]; omega)]
    exact constF_slow (by decide) _ _ (by rw [l2.1, l2.2]; omega)
  refine ⟨fun x hx => rowInF32_encl (by decide) (fun w0 w1 => coreW_near w0 w1)
    (constF_encl (by decide) (fun w0 _ => ?_) (s1 x hx)), ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · have h1 := (wide_cmp hx (c := 0x4b22f984) (v := 10680708) (by norm_num)
      (by unfold F32.wordAbs32; norm_num)).2 w0
    obtain ⟨a1, a2⟩ := atanpiR_half h1
    have hsx := F32.val_word_sign x hx
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have e : atanpiR (F32.val x) = -atanpiR |F32.val x| := by
        rw [abs_of_nonpos (hsx.2.1 h), atanpiR_neg, neg_neg]
      rw [e]
      exact neg_half (by linarith only [a2]) (by linarith only [a1])
    · rw [abs_of_nonneg (hsx.1 h)] at a1 a2
      exact half_below a1 a2
  · rw [out (by decide)]; exact s2
  · rw [out (by decide)]; exact s3
  · have hn := F32.nan_ax hx
    rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    rw [out (by omega)]; exact s4 x hx
  · rw [out (by have := F32.word_zero hx h0; omega)]; exact s5 x hx h0

/-! ## `asinpi` and `acospi` -/

/-- `arcsin a` for `a < 3/2^25`. -/
private theorem arcsin_const {a : ℝ} (h0 : 0 < a) (h1 : a < 3 / 2 ^ 25) :
    0 < arcsin a / π ∧ arcsin a / π < 1 / 2 ^ 25 := by
  refine ⟨div_pos (arcsin_pos.2 h0) pi_pos, ?_⟩
  obtain ⟨-, v1⟩ := Mathri.Real.arcsin_taylor3 h0 (by linarith only [h1])
  rw [div_lt_iff₀ pi_pos]
  have a2 : a ^ 2 ≤ 1 / 2 ^ 40 := (pow_le_pow_left₀ h0.le h1.le 2).trans (by norm_num)
  have a3 := mul_le_mul_of_nonneg_left a2 h0.le
  have a5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg a) a2 2) h0.le
  rw [show a * a ^ 2 = a ^ 3 by ring] at a3
  rw [show a * (a ^ 2) ^ 2 = a ^ 5 by ring] at a5
  linarith only [v1, a3, a5, h1, Real.pi_gt_d2]

/-- The slow path of `acospif_in` around `slow`. -/
def acosWideSlow (slow : Binary32 → Binary32 × Binary32) : Binary32 → Binary32 × Binary32 :=
  constF 0x00000001#32 0x33bfffff#32 (constPair (0x3f000000#32, 0x3f000001#32) (0x3effffff#32, 0x3f000000#32)) slow

/-- **`acospif_in` on every ordinary input**, for a kernel `K` near `acospi x`, `P` its program. -/
theorem acosWide_specK {P : Exp [.u64, .u32, .f32] .f64} {K : BitVec 32 → BitVec 64 → Binary64}
    (hP : ∀ (aw : BitVec 32) (w : BitVec 64) (x : Binary32),
      (aw - 0x33c00000#32).toNat < (0x0bc00000#32).toNat →
      P.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w (.cons aw (.cons x .nil))) = K aw w)
    (hK : ∀ x : Binary32, 0x33c00000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 →
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000 →
      ∃ y, K (wordOf x &&& 0x7fffffff#32) (Atan.Row.word64 (extF x)) = y ∧ Fin64 y ∧
        1 / 2 ^ 124 ≤ |acospiR (F32.val x)| ∧ |acospiR (F32.val x)| ≤ 4 ∧
          |val y - acospiR (F32.val x)| ≤ 1 / 2 ^ 48 * |acospiR (F32.val x)|)
    {slow : Fn1I} (hS : ∀ m, AcospiSpec32In (slow.runM m)) (cold name : String) (m : Mode) : AcospiSpec32In
      ((wideIn32 0x33c00000#32 0x0bc00000#32 P
        (constSlowIR 0x00000001#32 0x33bfffff#32 (0x3f000000#32, 0x3f000001#32) (0x3effffff#32, 0x3f000000#32) slow
          cold) slow cold name).runM m) := by
  refine wideIn32_spec _ cold name ?_ hS m
  obtain ⟨s1, s2⟩ := slow.runM_nearest ▸ hS .nearest
  have l1 : (0x33c00000#32).toNat = 0x33c00000 ∧ (0x0bc00000#32).toNat = 0x0bc00000 := ⟨rfl, rfl⟩
  have l2 : (0x00000001#32).toNat = 1 ∧ (0x33bfffff#32).toNat = 0x33bfffff := ⟨rfl, rfl⟩
  rw [show Fn1I.run _ = _ from funext (wideIn32RN_run (s := acosWideSlow slow.run)
    (rest_const (fun _ => rfl) slow cold) name hP)]
  have out : ∀ {x : Binary32}, ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000 →
      rowInF32 0x33c00000#32 0x0bc00000#32 K (acosWideSlow slow.run) x = slow.run x := by
    intro x h
    rw [rowInF32_slow (by decide) _ _ (by rw [l1.1, l1.2]; omega)]
    exact constF_slow (by decide) _ _ (by rw [l2.1, l2.2]; omega)
  refine ⟨fun x hx h1 => rowInF32_encl (by decide) (fun w0 w1 => hK x w0 w1)
    (constF_encl (by decide) (fun w0 w1 => ?_) (s1 x hx h1)), fun x hx => ?_⟩
  · rw [l2.1] at w0
    rw [l2.1, l2.2] at w1
    have h1 := (wide_cmp hx (c := 0x33c00000) (v := 3 / 2 ^ 25) (by norm_num)
      (by unfold F32.wordAbs32; norm_num)).1 (by omega)
    have hsx := F32.val_word_sign x hx
    obtain ⟨a1, a2⟩ := arcsin_const (abs_pos.2 (hsx.2.2.1 (by omega))) h1
    have e : acospiR (F32.val x) = 1 / 2 - arcsin (F32.val x) / π := by
      unfold acospiR; rw [arccos_eq_pi_div_two_sub_arcsin]; field_simp
    rw [e]
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · rw [abs_of_nonpos (hsx.2.1 hs), arcsin_neg, neg_div] at a1 a2
      exact half_above (by linarith only [a1]) (by linarith only [a2])
    · rw [abs_of_nonneg (hsx.1 hs)] at a1 a2
      exact half_below (by linarith only [a2]) (by linarith only [a1])
  · rw [out fun hr => hx (by
      have hf := (F32.fin_iff_word x).2 (by omega)
      exact ⟨hf, ((wide_cmp hf (c := 0x3f800000) (v := 1) (by norm_num)
        (by unfold F32.wordAbs32; norm_num)).1 hr).le⟩)]
    exact s2 x hx

section
variable {φ : Atan.ArcRow.Fam} (hφ : φ.OK (1 / π)) (hM : φ.M = 48)
  {T : List (BitVec 64)} {Xs : List Atan.ArcRow.Cert}
  (h : ∀ i < 96, Atan.ArcRow.rowOK φ T Xs i = true)
include hφ hM h

/-- The kernels near `asinpi x` and `acospi x`. -/
theorem arcWideK_near {x : Binary32} (hw0 : 0x02800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) :
    (∃ y, arcWideK T none (wordOf x &&& 0x7fffffff#32) (Atan.Row.word64 (extF x)) = y ∧
      Fin64 y ∧ 1 / 2 ^ 124 ≤ |asinpiR (F32.val x)| ∧ |asinpiR (F32.val x)| ≤ 4 ∧
        |val y - asinpiR (F32.val x)| ≤ 1 / 2 ^ 48 * |asinpiR (F32.val x)|) ∧
    ∃ y, arcWideK T (some φ.H) (wordOf x &&& 0x7fffffff#32) (Atan.Row.word64 (extF x)) = y ∧
      Fin64 y ∧ 1 / 2 ^ 124 ≤ |acospiR (F32.val x)| ∧ |acospiR (F32.val x)| ≤ 4 ∧
        |val y - acospiR (F32.val x)| ≤ 1 / 2 ^ 48 * |acospiR (F32.val x)| := by
  have ew : (wordOf x &&& 0x7fffffff#32).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 := F32.ax_toNat x
  have l1 : (0x3c800000#32).toNat = 0x3c800000 := rfl
  unfold arcWideK
  by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3c800000
  · rw [ite_eq_left (by rw [ew, l1]; exact hs), ite_eq_left (by rw [ew, l1]; exact hs)]
    obtain ⟨hx, h0⟩ := wide_size hw0 (by omega)
    obtain ⟨fe, ve⟩ := ext_spec hx
    have h1 := (wide_cmp hx (c := 0x3c800000) (v := 1 / 64) (by norm_num)
      (by unfold F32.wordAbs32; norm_num)).1 hs
    have eW : (ExecFloat.Binary.ofNatBits (Atan.Row.word64 (extF x)).toNat : Binary64) = extF x := by
      rw [Atan.Row.word64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _), ExecFloat.Binary.ofNatBits_toNatBits]
    dsimp only
    rw [eW, ← ve]
    rw [← ve] at h0 h1
    obtain ⟨a, b⟩ := small_near fe h1.le h0
    exact ⟨⟨_, rfl, a⟩, _, rfl, b⟩
  · rw [ite_eq_right (by rw [ew, l1]; exact hs), ite_eq_right (by rw [ew, l1]; exact hs)]
    have hp := one_div_le_one_div_of_le Real.pi_pos Real.pi_le_four
    have a := asinRowK_near hφ hM hp h (not_lt.1 hs) hw1
    have b := acosRowK_near hφ hM hp h (not_lt.1 hs) hw1
    rw [one_div_mul_eq_div] at a b
    exact ⟨a, b⟩

/-- **`asinpif_in` on every ordinary input**. -/
theorem asinWide_spec (hT : T.length = 1024) {slow : Fn1I} (hS : ∀ m, AsinpiSpec32In (slow.runM m))
    (cold name : String) (m : Mode) : AsinpiSpec32In
      ((wideIn32 0x02800000#32 0x3d000000#32 (arcWideKIR T none) (slow.cold cold) slow cold name).runM m) := by
  refine wideIn32_spec _ cold name ?_ hS m
  obtain ⟨s1, s2, s3⟩ := slow.runM_nearest ▸ hS .nearest
  have l1 : (0x02800000#32).toNat = 0x02800000 ∧ (0x3d000000#32).toNat = 0x3d000000 := ⟨rfl, rfl⟩
  rw [show Fn1I.run _ = _ from funext (wideIn32RN_run (rest_cold slow cold) name
    (fun aw w x h => arcWideKIR_eval hT none aw w x (by rw [BitVec.toNat_sub, l1.1, l1.2] at h; omega)))]
  have out : ∀ {x : Binary32}, ¬ (0x02800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) →
      rowInF32 0x02800000#32 0x3d000000#32 (arcWideK T none) slow.run x = slow.run x :=
    fun h => rowInF32_slow (by decide) _ _ h
  refine ⟨fun x hx h1 => rowInF32_encl (by decide) (fun w0 w1 => (arcWideK_near hφ hM h w0 w1).1) (s1 x hx h1),
    fun x hx => ?_, fun x hx h0 => ?_⟩
  · rw [out fun hr => hx (by
      have hf := (wide_size hr.1 (by omega)).1
      exact ⟨hf, ((wide_cmp hf (c := 0x3f800000) (v := 1) (by norm_num)
        (by unfold F32.wordAbs32; norm_num)).1 hr.2).le⟩)]
    exact s2 x hx
  · rw [out (by have := F32.word_zero hx h0; omega)]; exact s3 x hx h0

/-- **`acospif_in` on every ordinary input**, for the rows. -/
theorem acosWide_spec (hT : T.length = 1024) {slow : Fn1I} (hS : ∀ m, AcospiSpec32In (slow.runM m))
    (cold name : String) (m : Mode) : AcospiSpec32In
      ((wideIn32 0x33c00000#32 0x0bc00000#32 (arcWideKIR T (some φ.H))
        (constSlowIR 0x00000001#32 0x33bfffff#32 (0x3f000000#32, 0x3f000001#32) (0x3effffff#32, 0x3f000000#32) slow
          cold) slow cold name).runM m) := by
  have l1 : (0x33c00000#32).toNat = 0x33c00000 ∧ (0x0bc00000#32).toNat = 0x0bc00000 := ⟨rfl, rfl⟩
  exact acosWide_specK
    (fun aw w x h => arcWideKIR_eval hT (some φ.H) aw w x (by rw [BitVec.toNat_sub, l1.1, l1.2] at h; omega))
    (fun x w0 w1 => (arcWideK_near hφ hM h (le_trans (by decide) w0) w1).2) hS cold name m

end

end Mathri.Atanpi
