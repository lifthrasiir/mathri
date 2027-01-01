/-
The kernels of `mathri_exp2_p4` and `mathri_exp2_p49` with FMA in every rounding mode: that of `p1`, which
keeps the promise of `p4` (`deg4_spec`, `Mathri.Exp2.Deg4`), and Schraudolph's trick (`sch_spec`).
-/
module

public import Mathri.Exp2.F64.AnyMode.Deg4
public import Mathri.Exp2.F64.AnyMode.Shift
public import Mathri.Exp2.F64.CR.QuickData
public import Mathri.Exp2.F64.PnInst
public import Mathri.Exp2.F64.P49.Gen
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Mode
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2.F64.AnyMode.Deg4Inst

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp2.Deg4 FloatLib.Floats

/-- The kernel of `p1`. -/
def deg4 (name : String) : Fn1D :=
  ⟨name, pn2IR true false true CR.QuickData.C CR.QuickData.T512 (pnYIR true)⟩

private noncomputable def s2 (m : Mode) (x : Binary64) : Binary64 := ExecFloat.Binary.add x (d64 wSH43) m

private noncomputable def z2 (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.sub x (ExecFloat.Binary.sub (s2 m x) (d64 wSH43) m) m

private theorem deg4_runM (name : String) (m : Mode) (x : Binary64) :
    (deg4 name).runM m x =
      (let t := quickTF CR.QuickData.T512 (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (s2 m x)))
      ExecFloat.Binary.fma t (qM m CR.QuickData.C (z2 m x)
        (ExecFloat.Binary.mul (z2 m x) (d64 CR.QuickData.C.wC1) m)) t m) := by
  unfold deg4 pn2IR pnTailIR pnLinIR pnEndIR pnYIR Fn1D.runM
  simp only [Exp.evalM, Env.get]
  rw [pn_idx (quickTab_spec CR.QuickData.tabOK).1]
  rfl

private theorem ln2 : 6931471805599453094 / 10 ^ 19 ≤ Real.log 2 ∧ Real.log 2 ≤ 6931471805599453095 / 10 ^ 19 := by
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  unfold Mathri.Real.ln2Lo at l1; unfold Mathri.Real.ln2Hi at l2
  push_cast at l1 l2
  constructor <;> norm_num at l1 l2 ⊢ <;> linarith only [l1, l2]

private theorem coef : Coef CR.QuickData.C (Real.log 2) := by
  have h2 := of_decodes (w := CR.QuickData.C.wC2) (q := 8655072057804175 / 36028797018963968) (by decide +kernel)
  have h3 := of_decodes (w := CR.QuickData.C.wC3) (q := 7998985218462123 / 144115188075855872) (by decide +kernel)
  have h4 := of_decodes (w := CR.QuickData.C.wC4) (q := 5544473941134967 / 576460752303423488) (by decide +kernel)
  obtain ⟨l1, l2⟩ := ln2
  refine ⟨h2.1, h3.1, h4.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show val (d64 CR.QuickData.C.wC2) = _ from h2.2, div_eq_mul_one_div (Real.log 2 ^ 2) (10 ^ 12)]
    exact near_pow (by norm_num) (by norm_num) l1 l2 (by norm_num) (by norm_num) (by norm_num)
  · rw [show val (d64 CR.QuickData.C.wC3) = _ from h3.2, div_eq_mul_one_div (Real.log 2 ^ 3) (10 ^ 8)]
    exact near_pow (by norm_num) (by norm_num) l1 l2 (by norm_num) (by norm_num) (by norm_num)
  · rw [show val (d64 CR.QuickData.C.wC4) = _ from h4.2, div_eq_mul_one_div (Real.log 2 ^ 4) (10 ^ 8)]
    exact near_pow (by norm_num) (by norm_num) l1 l2 (by norm_num) (by norm_num) (by norm_num)
  · norm_num at l1 ⊢; linarith only [l1]
  · norm_num at l2 ⊢; linarith only [l2]

/-- **Within 16 ulp in every mode**, on finite `|x| < 1012`. -/
theorem deg4_spec (name : String) (m : Mode) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 1012) :
    Fin64 ((deg4 name).runM m x) ∧
      |val ((deg4 name).runM m x) - (2 : ℝ) ^ val x| ≤ 2 ^ (4 : ℤ) * ulp ((2 : ℝ) ^ val x) := by
  obtain ⟨l1, l2⟩ := ln2
  have h1 := of_decodes (w := CR.QuickData.C.wC1) (q := 6243314768165359 / 9007199254740992) (by decide +kernel)
  push_cast at h1
  obtain ⟨fS, vS⟩ : Fin64 (d64 wSH43) ∧ val (d64 wSH43) = 13194139533312 := by
    have := of_decodes (w := wSH43) (q := 13194139533312) (by decide +kernel)
    exact_mod_cast this
  have e9 : (2 : ℝ) ^ (-9 : ℤ) = 1 / 512 := by norm_num
  have big : (13195139533312 : ℝ) ≤ 2 ^ (1023 : ℤ) :=
    le_trans (by norm_num : _ ≤ (2 : ℝ) ^ (44 : ℤ)) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have small : ∀ a : ℝ, |a| ≤ 13195139533312 → |a| ≤ 2 ^ (1023 : ℤ) := fun a h => h.trans big
  obtain ⟨fs, vs⟩ := addM_spec m hx fS (by
    rw [vS]
    refine small _ ((abs_add_le _ _).trans ?_)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 13194139533312)]
    linarith only [hxa])
  rw [vS] at vs
  obtain ⟨n, hn, -, -, hsn, hmod⟩ := shift_spec m (e := -9) (by norm_num) (by norm_num) (p := val x)
    (by rw [e9]; norm_num; linarith only [hxa]) fs (by rw [e9]; norm_num; exact vs)
  rw [e9] at hn hsn
  have hn' : |val x - n * (1 / 512)| ≤ 1 / 512 := by rwa [abs_sub_comm]
  obtain ⟨n1, n2⟩ : -518400 ≤ n ∧ n ≤ 518400 := by
    obtain ⟨a1, a2⟩ := abs_le.1 hn
    obtain ⟨b1, b2⟩ := abs_lt.1 hxa
    constructor
    · have : (-518400 : ℝ) ≤ n := by linarith only [a1, b1]
      exact_mod_cast this
    · have : (n : ℝ) ≤ 518400 := by linarith only [a2, b2]
      exact_mod_cast this
  have ed : val (s2 m x) - val (d64 wSH43) = n * (1 / 512) := by
    rw [vS]; unfold s2; rw [hsn]; ring
  obtain ⟨fd, vd⟩ := subM_exact m fs fS (by
      change |val (s2 m x) - _| ≤ _
      rw [ed]
      refine small _ ?_
      have := abs_le_of_sub hn; linarith only [this, hxa])
    (by
      change OnGrid (val (s2 m x) - _)
      rw [ed, ← e9]; exact onGrid_of_int n (-9) (by rw [abs_lt]; constructor <;> omega) (by norm_num))
  change val (ExecFloat.Binary.sub (s2 m x) (d64 wSH43) m) = val (s2 m x) - _ at vd
  rw [ed] at vd
  obtain ⟨fz, ez⟩ := subM_err m hx fd (by
    change |val x - val (ExecFloat.Binary.sub (s2 m x) (d64 wSH43) m)| ≤ _
    rw [vd]; exact small _ (hn'.trans (by norm_num)))
  change Fin64 (z2 m x) at fz
  change |val (z2 m x) - (val x - val (ExecFloat.Binary.sub (s2 m x) (d64 wSH43) m))| ≤
    2 * u * |val x - val (ExecFloat.Binary.sub (s2 m x) (d64 wSH43) m)| + 2 * η at ez
  rw [vd] at ez
  have ez' := weakM ez
  have ez1 : |val (z2 m x) - (val x - n * (1 / 512))| ≤ 1 / 10 ^ 18 := by
    norm_num at ez' hn' ⊢; linarith only [ez', hn']
  have hza : |val (z2 m x)| ≤ 1 / 500 := by
    have := abs_le_of_sub ez1; norm_num at this hn' ⊢; linarith only [this, hn']
  obtain ⟨fl, el, -⟩ := rm_mul m fz h1.1 hza (B := 1) (by
    rw [show val (d64 CR.QuickData.C.wC1) = _ from h1.2]; norm_num [abs_le]) (by norm_num)
  have el' := weakM el
  rw [show val (d64 CR.QuickData.C.wC1) = _ from h1.2] at el'
  have hlr : |val (ExecFloat.Binary.mul (z2 m x) (d64 CR.QuickData.C.wC1) m) -
      (val x - n * (1 / 512)) * Real.log 2| ≤ 1 / 10 ^ 17 := by
    set c : ℝ := 6243314768165359 / 9007199254740992 with hc
    have hcl : |c - Real.log 2| ≤ 1 / 10 ^ 16 := by
      rw [hc, abs_le]; constructor <;> norm_num at l1 l2 ⊢ <;> linarith only [l1, l2]
    have ca : |c| ≤ 1 := by rw [hc]; norm_num [abs_le]
    have hzc : |val (z2 m x) * c| ≤ 1 / 500 := by
      rw [abs_mul]; exact (mul_le_mul hza ca (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have e : val (ExecFloat.Binary.mul (z2 m x) (d64 CR.QuickData.C.wC1) m) - (val x - n * (1 / 512)) * Real.log 2 =
        (val (ExecFloat.Binary.mul (z2 m x) (d64 CR.QuickData.C.wC1) m) - val (z2 m x) * c) +
        (val (z2 m x) - (val x - n * (1 / 512))) * c + (val x - n * (1 / 512)) * (c - Real.log 2) := by ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul (val (z2 m x) - _), abs_mul (val x - _)]
    have i := mul_le_mul ez1 ca (abs_nonneg _) (by norm_num)
    have j := mul_le_mul hn' hcl (abs_nonneg _) (by norm_num)
    norm_num at el' hzc i j ⊢; linarith only [el', hzc, i, j]
  have key := deg4_all m CR.QuickData.tabOK coef (by ring) n1 n2 hmod fz fl
    (ez1.trans (by norm_num)) hlr (by
      rw [abs_mul, abs_of_pos (by norm_num at l1; linarith only [l1] : 0 < Real.log 2)]
      have := mul_le_mul hn' l2 (by norm_num at l1; linarith only [l1]) (by norm_num)
      norm_num at this ⊢; linarith only [this])
  rw [← Mathri.Real.two_rpow_eq] at key
  rw [deg4_runM]
  exact key

/-- **Schraudolph's trick in every mode**: within `2^49` ulp, on finite `|x| < 1012`. -/
theorem sch_spec (name : String) (m : Mode) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 1012) :
    Fin64 ((schFn wSchA2 name).runM m x) ∧
      |val ((schFn wSchA2 name).runM m x) - (2 : ℝ) ^ val x| ≤ 2 ^ (49 : ℤ) * ulp ((2 : ℝ) ^ val x) := by
  have ha := of_decodes (w := wSchA2) (q := 65536) (by decide +kernel)
  push_cast at ha
  obtain ⟨hf, hb⟩ := sch_ratio m name hx ha.1 ha.2 hxa.le (by norm_num [abs_le]) (by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 65536)]
      linarith only [hxa]) (z := val x) (by
      rw [mul_div_assoc, div_self (by norm_num), mul_one, sub_self, abs_zero]; norm_num)
  exact ⟨hf, sch_ulp (Real.rpow_pos_of_pos (by norm_num) _) hb⟩

end Mathri.Exp2.F64.AnyMode.Deg4Inst
