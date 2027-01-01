/-
The directed roundings of `mathri_exp_cr` with FMA on `2^-55 ≤ |x| < 708` by two stages in the caller's mode
(`quickDir`): the 512-entry kernel with a rounding test (`Mathri.Exp2.DirQuick`), and where that fails the
4096-entry one of `Mathri.Exp.F64.CR.AnyInst.expAltDir`, whose value may be NaN.
-/
module

public import Mathri.Exp2.F64.AnyMode.QuickFn
public import Mathri.Exp2.F64.CR.QuickData
public import Mathri.Exp.F64.CR.AnyInst
import Mathri.Exp.F64.AnyMode.QuickRed
import Mathri.Exp2.F64.AnyMode.Deg4
import Mathri.F64.Bits
import Mathri.Real.Exp
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp.F64.AnyMode.QuickInst

open Mathri.IR Mathri.F64 Mathri.Exp Mathri.Exp2 Mathri.Exp2.Deg4 Mathri.Exp2.DirQuick FloatLib.Floats
open Mathri.Exp.F64.CR.AnyInst Mathri.Exp2.F64.CR.QuickData

/-- `1/2`, `1/6`, `1/24`, `1/120`. -/
def W : Words := ⟨0x3fe0000000000000, 0x3fc5555555555555, 0x3fa5555555555555, 0x3f81111111111111⟩

private theorem coef : Coef5 W.wC2 W.wC3 W.wC4 W.wC5 1 := by
  have h2 := of_decodes (w := W.wC2) (q := 1 / 2) (by decide +kernel)
  have h3 := of_decodes (w := W.wC3) (q := 6004799503160661 / 36028797018963968) (by decide +kernel)
  have h4 := of_decodes (w := W.wC4) (q := 6004799503160661 / 144115188075855872) (by decide +kernel)
  have h5 := of_decodes (w := W.wC5) (q := 4803839602528529 / 576460752303423488) (by decide +kernel)
  refine ⟨h2.1, h3.1, h4.1, h5.1, ?_, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · rw [show val (d64 W.wC2) = _ from h2.2]; norm_num
  · rw [show val (d64 W.wC3) = _ from h3.2]; norm_num [abs_le]
  · rw [show val (d64 W.wC4) = _ from h4.2]; norm_num [abs_le]
  · rw [show val (d64 W.wC5) = _ from h5.2]; norm_num [abs_le]

/-- The two stages. -/
def quick : Fn1D := expFn W T512 expAltDir.alt "exp_cr_any_second" "mathri_exp_cr_any"

/-- **NaN, or `e^x` rounded in the mode**, on finite `|x| < 708`. -/
theorem quick_spec (m : Mode) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 708)
    (hs : expAltDir.alt.runM m x = altNaN64 ∨ Mathri.F64.IsRound m (Real.exp (val x)) (expAltDir.alt.runM m x)) :
    quick.runM m x = altNaN64 ∨ Mathri.F64.IsRound m (Real.exp (val x)) (quick.runM m x) := by
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  unfold Mathri.Real.ln2Lo at l1; unfold Mathri.Real.ln2Hi at l2
  push_cast at l1 l2
  norm_num at l1 l2
  have hi := of_decodes (w := wQInv) (q := 3248660424278399 / 4398046511104) (by decide +kernel)
  have hh := of_decodes (w := wQL2H) (q := 6243314768165359 / 4611686018427387904) (by decide +kernel)
  have hl := of_decodes (w := wQL2L) (q := 7525737178955839 / 166153499473114484112975882535043072)
    (by decide +kernel)
  push_cast at hi hh hl
  obtain ⟨n, n1, n2, hmod, fz, ez, hr⟩ := red5 m (Lam := Real.log 2 / 512) hx hi.1 hi.2 hh.1 hh.2 hl.1 hl.2 (by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3248660424278399 / 4398046511104)]
      have := mul_le_mul_of_nonneg_right hxa.le (by norm_num : (0 : ℝ) ≤ 3248660424278399 / 4398046511104)
      norm_num at this ⊢; linarith only [this])
    (by linarith only [l1]) (by linarith only [l2]) (by
      rw [show val x * (3248660424278399 / 4398046511104) * (Real.log 2 / 512) - val x =
        val x * (3248660424278399 / 4398046511104 * (Real.log 2 / 512) - 1) by ring, abs_mul]
      have h : |3248660424278399 / 4398046511104 * (Real.log 2 / 512) - 1| ≤ 1 / 10 ^ 12 := by
        rw [abs_le]; constructor <;> norm_num <;> linarith only [l1, l2]
      exact (mul_le_mul hxa.le h (abs_nonneg _) (by norm_num)).trans (by norm_num))
    (by norm_num [abs_le])
    (by rw [abs_le]; constructor <;> norm_num <;> linarith only [l1, l2])
  obtain ⟨ft, ht⟩ := tr_le tabOK n1 n2 hmod
  have ez' : |val (rM m wQInv wQL2H wQL2L x) - (val x - n * (Real.log 2 / 512))| ≤ 605 / 10 ^ 21 := by
    norm_num at ez ⊢; linarith only [ez, l2]
  have hr' : |val x - n * (Real.log 2 / 512)| ≤ 1354 / 1000000 := by
    norm_num at hr ⊢; linarith only [hr, l2]
  obtain ⟨fl, el⟩ := lin5_one m fz ft hr' ez' ht
  have hlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ Real.exp (val x * 1) := by
    rw [mul_one, Mathri.Real.exp_eq_two_rpow, ← Real.rpow_intCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [le_div_iff₀ (by linarith only [l1])]
    have hx1 := (abs_lt.1 hxa).1
    push_cast; linarith only [l1, hx1]
  unfold quick
  rw [expFn_runM]
  refine endM_spec (fun hc => ?_) hs
  have key := all5 m tabOK coef (mul_one _) n1 n2 hmod fz fl (ez'.trans (by norm_num)) el
    (by rw [mul_one]; exact hr'.trans (by norm_num)) hlo rfl rfl hc
  rwa [mul_one] at key

/-- `mathri_exp_cr` in the directed modes on `2^-55 ≤ |x| < 708`, in two stages. -/
def quickDir : AltDir64 :=
  { expAltDir with
    alt := quick
    anyMode := fun m hm x hx h1 h2 => by
      have hs := expAltDir.anyMode m hm x hx h1 h2
      change _ ∨ Mathri.F64.IsRound m ((Erased.mk Real.exp).out (val x)) _ at hs
      change _ ∨ Mathri.F64.IsRound m ((Erased.mk Real.exp).out (val x)) _
      rw [Erased.out_mk] at hs ⊢
      exact quick_spec m hx (anyCR_cond h2).2 hs
    -- the lanes, which run both sides of a branch, take the second stage alone
    spmd := some ⟨expAltDir.alt, expAltDir.anyMode⟩
    theorem_ := "Mathri.Exp.F64.AnyMode.QuickInst.quickDir" }

end Mathri.Exp.F64.AnyMode.QuickInst
