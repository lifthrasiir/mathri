/-
The kernels of `mathri_exp_p4` and `mathri_exp_p49` with FMA in every rounding mode: that of `p1`, which
keeps the promise of `p4` (`deg4_spec`, `Mathri.Exp2.Deg4`), and Schraudolph's trick (`sch_spec`).
-/
module

public import Mathri.Exp2.F64.AnyMode.Deg4
public import Mathri.Exp2.F64.AnyMode.Shift
public import Mathri.Exp2.F64.CR.QuickData
public import Mathri.Exp.F64.PnInst
public import Mathri.Exp.F64.P49.Gen
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Mode
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp.F64.AnyMode.Deg4

open Mathri.IR Mathri.F64 Mathri.Exp Mathri.Exp2 Mathri.Exp2.Deg4 FloatLib.Floats

/-- The kernel of `p1`. -/
def deg4 (name : String) : Fn1D :=
  ⟨name, pnEIR true true false true (pnEV true PnInst.W) Mathri.Exp2.F64.CR.QuickData.T512 (pnYIR true)⟩

private theorem deg4_runM (name : String) (m : Mode) (x : Binary64) :
    (deg4 name).runM m x =
      (let t := quickTF Mathri.Exp2.F64.CR.QuickData.T512 (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (sM m wQInv x)))
      let z := zM m wQInv wQL2H x
      let l := ExecFloat.Binary.fma (-(kM m wQInv x)) (d64 wQL2L) z m
      ExecFloat.Binary.fma t (qM m PnInst.W z l) t m) := by
  unfold deg4 pnEIR pnTailIR pnLIR pnEndIR pnYIR Fn1D.runM
  simp only [Exp.evalM, Env.get]
  rw [pn_idx (quickTab_spec Mathri.Exp2.F64.CR.QuickData.tabOK).1]
  rfl

private theorem coef : Coef PnInst.W 1 := by
  have h2 := of_decodes (w := wQC2) (q := 1 / 2) (by decide +kernel)
  have h3 := of_decodes (w := wQC3) (q := 750599952838479 / 4503599627370496) (by decide +kernel)
  have h4 := of_decodes (w := wQC4) (q := 6004799503160661 / 144115188075855872) (by decide +kernel)
  refine ⟨h2.1, h3.1, h4.1, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · rw [show val (d64 PnInst.W.wC2) = _ from h2.2]; norm_num
  · rw [show val (d64 PnInst.W.wC3) = _ from h3.2]; norm_num [abs_le]
  · rw [show val (d64 PnInst.W.wC4) = _ from h4.2]; norm_num [abs_le]

/-- **Within 16 ulp in every mode**, on finite `|x| < 700`. -/
theorem deg4_spec (name : String) (m : Mode) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 700) :
    Fin64 ((deg4 name).runM m x) ∧
      |val ((deg4 name).runM m x) - Real.exp (val x)| ≤ 2 ^ (4 : ℤ) * ulp (Real.exp (val x)) := by
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  unfold Mathri.Real.ln2Lo at l1; unfold Mathri.Real.ln2Hi at l2
  push_cast at l1 l2
  norm_num at l1 l2
  have hi := of_decodes (w := wQInv) (q := 3248660424278399 / 4398046511104) (by decide +kernel)
  have hh := of_decodes (w := wQL2H) (q := 6243314768165359 / 4611686018427387904) (by decide +kernel)
  have hl := of_decodes (w := wQL2L) (q := 7525737178955839 / 166153499473114484112975882535043072)
    (by decide +kernel)
  push_cast at hi hh hl
  obtain ⟨n, n1, n2, hna, fk, vk, hmod, fz, ez1, ez2, hr⟩ := deg4_red m (Lam := Real.log 2 / 512) hx hi.1 hi.2
    hh.1 hh.2 (by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3248660424278399 / 4398046511104)]
      have := mul_le_mul_of_nonneg_right hxa.le (by norm_num : (0 : ℝ) ≤ 3248660424278399 / 4398046511104)
      norm_num at this ⊢; linarith only [this])
    (by linarith only [l1]) (by linarith only [l2]) (by
      rw [show val x * (3248660424278399 / 4398046511104) * (Real.log 2 / 512) - val x =
        val x * (3248660424278399 / 4398046511104 * (Real.log 2 / 512) - 1) by ring, abs_mul]
      have h : |3248660424278399 / 4398046511104 * (Real.log 2 / 512) - 1| ≤ 1 / 10 ^ 12 := by
        rw [abs_le]; constructor <;> norm_num <;> linarith only [l1, l2]
      exact (mul_le_mul hxa.le h (abs_nonneg _) (by norm_num)).trans (by norm_num))
    (by rw [abs_le]; constructor <;> norm_num <;> linarith only [l1, l2])
  set z := zM m wQInv wQL2H x
  -- the linear term
  have hza : |val z| ≤ 1 / 300 := by
    have h1 := abs_le_of_sub ez2
    norm_num at h1 hr ⊢; linarith only [h1, hr, l2]
  have vnk : val (-(kM m wQInv x)) = -n := by rw [val_neg fk, vk]
  obtain ⟨fl, el, -⟩ := rm_fma m (neg_fin fk) hl.1 fz (A := 518400) (B := 1) (by rw [vnk, abs_neg]; exact hna)
    (by rw [hl.2]; norm_num [abs_le]) hza (by norm_num)
  have el' := weakM el
  rw [vnk, hl.2] at el'
  have hHL : |(6243314768165359 / 4611686018427387904 : ℝ) +
      7525737178955839 / 166153499473114484112975882535043072 - Real.log 2 / 512| ≤ 1 / 10 ^ 30 := by
    rw [abs_le]; constructor <;> norm_num <;> linarith only [l1, l2]
  have e1 : |val z + -(n : ℝ) * (7525737178955839 / 166153499473114484112975882535043072) -
      (val x - n * (Real.log 2 / 512))| ≤ 2 / 10 ^ 18 := by
    have e : val z + -(n : ℝ) * (7525737178955839 / 166153499473114484112975882535043072) -
      (val x - n * (Real.log 2 / 512)) = (val z - (val x - n * (6243314768165359 / 4611686018427387904))) -
        n * ((6243314768165359 / 4611686018427387904 : ℝ) +
          7525737178955839 / 166153499473114484112975882535043072 - Real.log 2 / 512) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul hna hHL (abs_nonneg _) (by norm_num)
    norm_num at ez1 this ⊢; linarith only [ez1, this]
  have hlr : |val (ExecFloat.Binary.fma (-(kM m wQInv x)) (d64 wQL2L) z m) -
      (val x - n * (Real.log 2 / 512)) * 1| ≤ 1 / 10 ^ 17 := by
    rw [mul_one]
    have b : |-(n : ℝ) * (7525737178955839 / 166153499473114484112975882535043072) + val z| ≤ 1 / 200 := by
      have := abs_le_of_sub e1
      rw [add_comm]; norm_num at this hr ⊢; linarith only [this, hr, l2]
    have t := abs_sub_le (val (ExecFloat.Binary.fma (-(kM m wQInv x)) (d64 wQL2L) z m))
      (-(n : ℝ) * (7525737178955839 / 166153499473114484112975882535043072) + val z)
      (val x - n * (Real.log 2 / 512))
    rw [add_comm] at e1
    norm_num at el' b e1 t ⊢; linarith only [el', b, e1, t]
  have key := deg4_all m Mathri.Exp2.F64.CR.QuickData.tabOK coef (mul_one _) n1 n2 hmod fz fl ez2 hlr
    (by rw [mul_one]; norm_num at hr ⊢; linarith only [hr, l2])
  rw [mul_one] at key
  rw [deg4_runM]
  exact key

/-- **Schraudolph's trick in every mode**: within `2^49` ulp, on finite `|x| < 700`. -/
theorem sch_spec (name : String) (m : Mode) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 700) :
    Fin64 ((schFn wSchAE name).runM m x) ∧
      |val ((schFn wSchAE name).runM m x) - Real.exp (val x)| ≤ 2 ^ (49 : ℤ) * ulp (Real.exp (val x)) := by
  have ha := of_decodes (w := wSchAE) (q := 3248660424278399 / 34359738368) (by decide +kernel)
  push_cast at ha
  have hL1 := Real.log_two_gt_d9
  have hL2 := Real.log_two_lt_d9
  have hl0 : 0 < Real.log 2 := by linarith only [hL1]
  have hlog : |val x * (3248660424278399 / 34359738368) / 65536 - val x / Real.log 2| ≤ 1 / 50000 := by
    have e : val x * (3248660424278399 / 34359738368) / 65536 - val x / Real.log 2 =
        val x * (3248660424278399 / 2251799813685248 * Real.log 2 - 1) / Real.log 2 := by
      field_simp; ring
    have hc : |3248660424278399 / 2251799813685248 * Real.log 2 - 1| ≤ 1 / 10 ^ 8 := by
      rw [abs_le]; constructor <;> norm_num at hL1 hL2 ⊢ <;> linarith only [hL1, hL2]
    rw [e, abs_div, abs_of_pos hl0, div_le_iff₀ hl0, abs_mul]
    have h1 := mul_le_mul hxa.le hc (abs_nonneg _) (by norm_num)
    norm_num at h1 ⊢; linarith only [h1, hL1]
  have hexp : Real.exp (val x) = (2 : ℝ) ^ (val x / Real.log 2) := by
    rw [Mathri.Real.two_rpow_eq, div_mul_cancel₀ _ hl0.ne']
  obtain ⟨hf, hb⟩ := sch_ratio m name hx ha.1 ha.2 (by linarith only [hxa]) (by norm_num [abs_le]) (by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3248660424278399 / 34359738368)]
      have := mul_le_mul_of_nonneg_right hxa.le (by norm_num : (0 : ℝ) ≤ 3248660424278399 / 34359738368)
      norm_num at this ⊢; linarith only [this])
    (z := val x / Real.log 2) (hlog.trans (by norm_num))
  rw [hexp]
  exact ⟨hf, sch_ulp (Real.rpow_pos_of_pos (by norm_num) _) hb⟩

end Mathri.Exp.F64.AnyMode.Deg4
