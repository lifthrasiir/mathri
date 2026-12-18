/-
The reduction of `exp10_cr`'s fast path in the caller's mode (`Mathri.Exp.acZ` on the words of
`exp10`, `Mathri.Exp10.a10E`): for a finite binary64 `x` with `|x| < 307` and any mode `m`,

    s = fma(x, INV, SH)  is  SH + k  with  |k - x·4096·log2 10| ≤ 1 + 2^-30
    z                    within 0.61·2^-64 of  zt = x - k·log10 2/4096,  |zt| ≤ 1/13600

(`a10Red_spec`), as `Mathri.Exp.acRed_spec` for `exp`: `zh` and `z` are two roundings in `m`.
-/
module

public import Mathri.Exp10.F64.CR.AnyFn
public import Mathri.Exp10.F64.Red
import Mathri.Exp.F64.CR.AnyRed
import Mathri.Exp.F64.AnyMode.Red
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.Bits
import Mathri.F64.Err
public import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Exp10

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Exp (acS acKd acZh acZ ac_s fmaM_val)

set_option exponentiation.threshold 2000

/-- The constants against `log2 10` and `log10 2` (as `e10_consts`). -/
private theorem a10_consts {inv : ℚ} {M : ℕ} {l2l : ℚ}
    (hinv : 4096 * (ln10Hi / Mathri.Real.ln2Lo) - 1 / 2 ^ 39 ≤ inv ∧
      inv ≤ 4096 * (ln10Lo / Mathri.Real.ln2Hi) + 1 / 2 ^ 39)
    (hl2 : Mathri.Real.ln2Hi / (4096 * ln10Lo) - 1 / 2 ^ 120 ≤ (M : ℚ) / 2 ^ 66 + l2l ∧
      (M : ℚ) / 2 ^ 66 + l2l ≤ Mathri.Real.ln2Lo / (4096 * ln10Hi) + 1 / 2 ^ 120) :
    |(inv : ℝ) - 4096 * (Real.log 10 / Real.log 2)| ≤ 1 / 2 ^ 39 ∧
      |(M : ℝ) / 2 ^ 66 + l2l - Real.log 2 / Real.log 10 / 4096| ≤ 1 / 2 ^ 120 := by
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  obtain ⟨t1, t2⟩ := ln10_mem
  have hl0 : (0 : ℝ) < Mathri.Real.ln2Lo := by unfold Mathri.Real.ln2Lo; norm_num
  have ht0 : (0 : ℝ) < ln10Lo := by unfold ln10Lo; norm_num
  have hL0 : (0 : ℝ) < Real.log 2 := Mathri.Real.log2_pos
  have a1 : (ln10Lo : ℝ) / Mathri.Real.ln2Hi ≤ Real.log 10 / Real.log 2 :=
    div_le_div₀ (ht0.le.trans t1) t1 hL0 l2
  have a2 : Real.log 10 / Real.log 2 ≤ (ln10Hi : ℝ) / Mathri.Real.ln2Lo :=
    div_le_div₀ (ht0.le.trans (t1.trans t2)) t2 hl0 l1
  have b1 : (Mathri.Real.ln2Lo : ℝ) / (4096 * ln10Hi) ≤ Real.log 2 / Real.log 10 / 4096 := by
    rw [div_div]; exact div_le_div₀ hL0.le l1 (by positivity) (by linarith only [t2])
  have b2 : Real.log 2 / Real.log 10 / 4096 ≤ (Mathri.Real.ln2Hi : ℝ) / (4096 * ln10Lo) := by
    rw [div_div]; exact div_le_div₀ (hl0.le.trans (l1.trans l2)) l2 (by positivity)
      (by linarith only [t1])
  have i1 : 4096 * ((ln10Hi : ℝ) / Mathri.Real.ln2Lo) - 1 / 2 ^ 39 ≤ inv := by
    have := (Rat.cast_le (K := ℝ)).2 hinv.1; push_cast at this; exact this
  have i2 : (inv : ℝ) ≤ 4096 * ((ln10Lo : ℝ) / Mathri.Real.ln2Hi) + 1 / 2 ^ 39 := by
    have := (Rat.cast_le (K := ℝ)).2 hinv.2; push_cast at this; exact this
  have j1 : (Mathri.Real.ln2Hi : ℝ) / (4096 * ln10Lo) - 1 / 2 ^ 120 ≤ (M : ℝ) / 2 ^ 66 + l2l := by
    have := (Rat.cast_le (K := ℝ)).2 hl2.1; push_cast at this; exact this
  have j2 : (M : ℝ) / 2 ^ 66 + l2l ≤ (Mathri.Real.ln2Lo : ℝ) / (4096 * ln10Hi) + 1 / 2 ^ 120 := by
    have := (Rat.cast_le (K := ℝ)).2 hl2.2; push_cast at this; exact this
  constructor
  · rw [abs_le]; constructor
    · linarith only [i1, a2]
    · linarith only [i2, a1]
  · rw [abs_le]; constructor
    · linarith only [j1, b2]
    · linarith only [j2, b1]

private theorem big1023'' {a : ℝ} (h : |a| ≤ 2 ^ 60) : |a| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by norm_num)

/-- The real part of the reduction: `zt = x - k·log10 2/4096`. -/
private theorem a10_zt {X L Y : ℝ} {k : ℤ} (hL1 : 30102 / 100000 < L) (hL2 : L < 30103 / 100000)
    (hY : X = L * Y) (hk : |(k : ℝ) - 4096 * Y| ≤ 1 + 1 / 2 ^ 30) :
    |X - k * L / 4096| ≤ 1 / 13600 := by
  have e : X - k * L / 4096 = L / 4096 * (4096 * Y - k) := by rw [hY]; ring
  rw [e, abs_mul, abs_of_pos (by linarith only [hL1] : (0 : ℝ) < L / 4096), abs_sub_comm]
  have := mul_le_mul (show L / 4096 ≤ 30103 / 100000 / 4096 by linarith only [hL2]) hk
    (abs_nonneg _) (by norm_num)
  linarith only [this]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **The reduction in any mode.** -/
theorem a10Red_spec {E : E10Words} {inv : ℚ} {M : ℕ} {l2l : ℚ} (hR : E10RedInst64 E inv M l2l)
    (m : Mode) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 307) :
    ∃ k : ℤ, -4403200 ≤ k ∧ k ≤ 4194304 ∧
      (ExecFloat.Binary.toNatBits (acS (a10E E) m x) : ℤ) % 4503599627370496 =
        2251799813685248 + k ∧
      Fin64 (acZ (a10E E) m x) ∧
      |val (acZ (a10E E) m x) - (val x - k * (Real.log 2 / Real.log 10) / 4096)| ≤
        61 / 100 / 2 ^ 64 ∧
      |val x - k * (Real.log 2 / Real.log 10) / 4096| ≤ 1 / 13600 := by
  set X := val x with hXd
  set L := Real.log 2 / Real.log 10 with hLd
  obtain ⟨hL1, hL2⟩ := log10_2_mem
  rw [← hLd] at hL1 hL2
  obtain ⟨g1, g2⟩ := log2_10_mem
  have hdec := hR.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨d1, d2⟩, d3⟩ := hdec
  obtain ⟨fI, vI⟩ := of_decodes d1
  obtain ⟨fH, vH⟩ := of_decodes d2
  obtain ⟨fL, vL⟩ := of_decodes d3
  push_cast at vH
  obtain ⟨hinv, hl2⟩ := a10_consts hR.inv hR.l2
  rw [← hLd] at hl2
  have hl2l : |(l2l : ℝ)| ≤ 1 / 2 ^ 67 := by
    have := (Rat.cast_le (K := ℝ)).2 hR.l2l_le; push_cast at this; exact this
  have hXa : |X| ≤ 307 := hxa.le
  have hIa : |(inv : ℝ)| ≤ 13607 := by
    have := abs_le.1 hinv
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, g1, g2]
  have hXC : |X * inv| ≤ 4190000 := (pm hXa hIa).trans (by norm_num)
  obtain ⟨k, hka, hkXC, hkdf, hkdv, hmod⟩ := ac_s m (E := a10E E) hx fI vI hXC
  -- k against X·log2 10
  set Y := X * (Real.log 10 / Real.log 2) with hYd
  have hY : X = L * Y := by
    rw [hYd, hLd]
    have : Real.log 10 ≠ 0 := ne_of_gt log10_pos
    have : Real.log 2 ≠ 0 := ne_of_gt Mathri.Real.log2_pos
    field_simp
  have hk : |(k : ℝ) - 4096 * Y| ≤ 1 + 1 / 2 ^ 30 := by
    have h1 : |X * inv - X * (4096 * (Real.log 10 / Real.log 2))| ≤ 307 * (1 / 2 ^ 39) := by
      rw [← mul_sub]; exact pm hXa hinv
    have e : (k : ℝ) - 4096 * Y = ((k : ℝ) - X * inv) +
        (X * inv - X * (4096 * (Real.log 10 / Real.log 2))) := by rw [hYd]; ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [hkXC, h1]
  have hk1 : -4403200 ≤ k := by
    have : (-4403200 : ℝ) ≤ k := by have := (abs_le.1 hka).1; linarith only [this]
    exact_mod_cast this
  have hk2 : k ≤ 4194304 := by
    have : (k : ℝ) ≤ 4194304 := by have := (abs_le.1 hka).2; linarith only [this]
    exact_mod_cast this
  have hzt := a10_zt hL1 hL2 hY hk
  -- zh
  have hkdn : val (-(acKd (a10E E) m x)) = -k := by rw [val_neg hkdf, hkdv]
  have hdh : |(k : ℝ) * (L / 4096 - (M : ℝ) / 2 ^ 66)| ≤ 4190001 * (1 / 2 ^ 67 + 1 / 2 ^ 120) := by
    refine pm hka ?_
    have e : L / 4096 - (M : ℝ) / 2 ^ 66 = -((M : ℝ) / 2 ^ 66 + l2l - L / 4096) + l2l := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_; rw [abs_neg]; linarith only [hl2, hl2l]
  have hdl : |(k : ℝ) * (L / 4096 - ((M : ℝ) / 2 ^ 66 + l2l))| ≤ 4190001 * (1 / 2 ^ 120) := by
    refine pm hka ?_; rw [abs_sub_comm]; exact hl2
  have ezh : -(k : ℝ) * ((M : ℝ) / 2 ^ 66) + X =
      (X - k * L / 4096) + k * (L / 4096 - (M : ℝ) / 2 ^ 66) := by ring
  have hzha : |-(k : ℝ) * ((M : ℝ) / 2 ^ 66) + X| ≤ 1 / 13599 := by
    rw [ezh]; refine (abs_add_le _ _).trans ?_; linarith only [hzt, hdh]
  obtain ⟨fzh, vzh⟩ := fmaM_val m (neg_fin hkdf) fH hx (by
    rw [hkdn, vH]; exact big1023'' (hzha.trans (by norm_num)))
  rw [hkdn, vH] at vzh
  have hzh : acZh (a10E E) m x = ExecFloat.Binary.fma (-(acKd (a10E E) m x)) (d64 E.wL2H) x m :=
    rfl
  rw [← hzh] at fzh vzh
  have ezh' := weakM (by
    have := roundAtM_err m (-(k : ℝ) * ((M : ℝ) / 2 ^ 66) + X)
    rwa [← vzh] at this)
  have hzhv : |val (acZh (a10E E) m x)| ≤ 1 / 13598 := by
    have := abs_le_of_sub ezh'
    have h2 := mul_le_mul_of_nonneg_left hzha (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [this, hzha, h2]
  -- z
  have hkl : |(k : ℝ) * l2l| ≤ 4190001 * (1 / 2 ^ 67) := pm hka hl2l
  obtain ⟨fz, vz⟩ := fmaM_val m (neg_fin hkdf) fL fzh (by
    rw [hkdn, vL]; refine big1023'' ((abs_add_le _ _).trans ?_)
    rw [show -(k : ℝ) * l2l = -((k : ℝ) * l2l) by ring, abs_neg]
    linarith only [hkl, hzhv])
  rw [hkdn, vL] at vz
  have hz : acZ (a10E E) m x =
      ExecFloat.Binary.fma (-(acKd (a10E E) m x)) (d64 E.wL2L) (acZh (a10E E) m x) m := rfl
  rw [← hz] at fz vz
  have ez' := weakM (by
    have := roundAtM_err m (-(k : ℝ) * l2l + val (acZh (a10E E) m x))
    rwa [← vz] at this)
  have hsa : |-(k : ℝ) * l2l + val (acZh (a10E E) m x)| ≤ 1 / 13597 := by
    refine (abs_add_le _ _).trans ?_
    rw [show -(k : ℝ) * l2l = -((k : ℝ) * l2l) by ring, abs_neg]
    linarith only [hkl, hzhv]
  refine ⟨k, hk1, hk2, hmod, fz, ?_, hzt⟩
  have e : val (acZ (a10E E) m x) - (X - k * L / 4096) =
      (val (acZ (a10E E) m x) - (-(k : ℝ) * l2l + val (acZh (a10E E) m x))) +
        (val (acZh (a10E E) m x) - (-(k : ℝ) * ((M : ℝ) / 2 ^ 66) + X)) +
        k * (L / 4096 - ((M : ℝ) / 2 ^ 66 + l2l)) := by ring
  rw [e]
  have a1 := abs_add_le ((val (acZ (a10E E) m x) - (-(k : ℝ) * l2l + val (acZh (a10E E) m x))) +
    (val (acZh (a10E E) m x) - (-(k : ℝ) * ((M : ℝ) / 2 ^ 66) + X)))
    (k * (L / 4096 - ((M : ℝ) / 2 ^ 66 + l2l)))
  have a2 := abs_add_le (val (acZ (a10E E) m x) - (-(k : ℝ) * l2l + val (acZh (a10E E) m x)))
    (val (acZh (a10E E) m x) - (-(k : ℝ) * ((M : ℝ) / 2 ^ 66) + X))
  have b1 := mul_le_mul_of_nonneg_left hsa (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
  have b2 := mul_le_mul_of_nonneg_left hzha (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
  linarith only [a1, a2, ez', ezh', b1, b2, hdl]

end Mathri.Exp10
