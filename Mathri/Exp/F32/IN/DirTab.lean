/-
`mathri_expf_in` with FMA in the directed modes, on the table kernel of `mathri_expf_cr`
(`Mathri.Exp.Tab.kF`) in the caller's mode: `Mathri.FastM.dirInFn`, on `Mathri.Exp.Tab.range`. The inputs that the
axiom `Mathri.TMD.expf_cell` lists there are evaluated in each mode (`evalIn`).
-/
module

public import Mathri.Exp.F32.CR.GenTab
public import Mathri.Exp2.F32.IN.DirFn
public import Mathri.Exp.Spec
import Mathri.F32.Class
import Mathri.Real.Exp2
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Exp.F32.IN.DirTab

open Mathri.IR Mathri.F64 Mathri.FastM Mathri.Exp FloatLib.Floats

set_option maxRecDepth 100000 in
theorem evalIn (m : Mode) : hardIn (Mathri.Exp.Tab.kF m) m CR.GenTab.hard = true := by
  cases m <;> float_decide [hardIn, isF32, F32.tail2FM, rndM, tail8F, est4F, teF, extM, f64w, f32w, wBig, bits32, Mathri.Exp2.Tab.T8, redFS, redKd, Mathri.Exp2.Tab.C2, Mathri.Exp.Tab.wC32, Mathri.Exp.Tab.wC64, Mathri.Exp.Tab.rF, Mathri.Exp.Tab.kF, CR.GenTab.hard]

/-- The program: the kernel in front of `els`, with `slow` for the exact values. -/
def fn (slow : Fn1I) (slowName : String) (els : Fn1I) (name : String) : Fn1I :=
  dirInFn Mathri.Exp.Tab.range Mathri.Exp.Tab.kIR slow slowName els name

/-- **The program encloses strictly** in the mode `m`, as `slow` and `els` do. -/
theorem spec_of (hax : type_of% Mathri.TMD.expf_cell) {m : Mode} {slow els : Fn1I}
    (hs : ExpSpec32In (slow.runM m)) (he : ExpSpec32In (els.runM m)) (slowName name : String) :
    ExpSpec32In ((fn slow slowName els name).runM m) := by
  have hR : Mathri.Exp.Tab.range.ok := by unfold Range.ok Mathri.Exp.Tab.range; norm_num
  have hK := fun ux x => Mathri.Exp.Tab.kIR_evalM m ux x
  have hoff (x : Binary32) (hx : ¬ F32.Fin32 x) : (fn slow slowName els name).runM m x = els.runM m x :=
    dirInFn_off slow els hR hK slowName name hx
  refine ⟨fun x hx => ?_, fun x hx => ?_, (hoff _ (by decide)).trans he.2.2.1, (hoff _ (by decide)).trans he.2.2.2⟩
  · refine dirInFn_fin hR rfl hK (Y := fun x => Real.exp (F32.val x)) hs.1 he.1 (fun x hx hr hlo hhi ht => ?_) x hx
    refine CellKer.enclX CR.GenTab.hardOK m (evalIn m) hr
      (fun m => Mathri.Exp.Tab.fast_cell m hax hx hr hlo hhi) ?_ ht
    rw [show F32.wordAbs32 Mathri.Exp.Tab.range.lo = 1 / 2 ^ 16 by unfold Mathri.Exp.Tab.range F32.wordAbs32; norm_num] at hlo
    rw [show F32.wordAbs32 Mathri.Exp.Tab.range.hi = 32 by unfold Mathri.Exp.Tab.range F32.wordAbs32; norm_num] at hhi
    rw [abs_of_pos (Real.exp_pos _), Mathri.Real.exp_eq_two_rpow, ← Mathri.Real.two_rpow_int]
    refine Mathri.Real.two_rpow_le ?_
    have h2 := Real.log_two_gt_d9
    rw [le_div_iff₀ Mathri.Real.log2_pos]; push_cast; linarith only [(abs_lt.1 hhi).1, h2]
  · rw [hoff x (F32.nan_not_fin hx)]; exact he.2.1 x hx

end Mathri.Exp.F32.IN.DirTab
