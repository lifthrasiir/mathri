/-
`mathri_expm1f_in` with FMA in the directed modes, on the table kernel of `mathri_expm1f_cr`
(`Mathri.Expm1.Tab.kF`) in the caller's mode: `Mathri.FastM.dirInFn`, on `Mathri.Expm1.Tab.range`. The inputs that the
axiom `Mathri.TMD.expm1f_cell` lists there are evaluated in each mode (`evalIn`).
-/
module

public import Mathri.Expm1.F32.CR.GenTab
public import Mathri.Exp2.F32.IN.DirFn
public import Mathri.Expm1.Spec
import Mathri.F32.Class
import Mathri.F32.InM1

@[expose] public section

namespace Mathri.Expm1.F32.IN.DirTab

open Mathri.IR Mathri.F64 Mathri.FastM Mathri.Expm1 FloatLib.Floats

set_option maxRecDepth 100000 in
theorem evalIn (m : Mode) : hardIn (Mathri.Expm1.Tab.kF m) m CR.GenTab.hard = true := by
  cases m <;> float_decide [hardIn, isF32, F32.tail2FM, rndM, tail7F, est4F, teF, tlF, extM, f64w, f32w, wBig, bits32, wOne64, Mathri.Exp2.Tab.T7, Mathri.Exp2.Tab.TL7, redFS, redKd, redInvF, Mathri.Expm1.Tab.CE, Mathri.Expm1.Tab.wC32, Mathri.Expm1.Tab.wL64, Mathri.Expm1.Tab.kF, CR.GenTab.hard]

/-- The program: the kernel in front of `els`, with `slow` for the exact values. -/
def fn (slow : Fn1I) (slowName : String) (els : Fn1I) (name : String) : Fn1I :=
  dirInFn Mathri.Expm1.Tab.range Mathri.Expm1.Tab.kIR slow slowName els name

/-- **The program encloses strictly** in the mode `m`, as `slow` and `els` do. -/
theorem spec_of (hax : type_of% Mathri.TMD.expm1f_cell) {m : Mode} {slow els : Fn1I}
    (hs : Expm1Spec32In (slow.runM m)) (he : Expm1Spec32In (els.runM m)) (slowName name : String) :
    Expm1Spec32In ((fn slow slowName els name).runM m) := by
  have hR : Mathri.Expm1.Tab.range.ok := by unfold Range.ok Mathri.Expm1.Tab.range; norm_num
  have hK := fun ux x => Mathri.Expm1.Tab.kIR_evalM m ux x
  have hoff (x : Binary32) (hx : ¬ F32.Fin32 x) : (fn slow slowName els name).runM m x = els.runM m x :=
    dirInFn_off slow els hR hK slowName name hx
  refine ⟨fun x hx => ?_, fun x hx => ?_, (hoff _ (by decide)).trans he.2.2.1, (hoff _ (by decide)).trans he.2.2.2⟩
  · refine dirInFn_fin hR rfl hK (Y := fun x => Real.exp (F32.val x) - 1) hs.1 he.1 (fun x hx hr hlo hhi ht => ?_) x hx
    refine CellKer.enclX CR.GenTab.hardOK m (evalIn m) hr
      (fun m => Mathri.Expm1.Tab.fast_cell m hax hx hr hlo hhi) ?_ ht
    rw [show F32.wordAbs32 Mathri.Expm1.Tab.range.lo = 1 / 256 by unfold Mathri.Expm1.Tab.range F32.wordAbs32; norm_num] at hlo
    rw [show F32.wordAbs32 Mathri.Expm1.Tab.range.hi = 69 / 4 by unfold Mathri.Expm1.Tab.range F32.wordAbs32; norm_num] at hhi
    exact F32.abs_exp_sub_one_ge (le_trans (by norm_num) hlo)
  · rw [hoff x (F32.nan_not_fin hx)]; exact he.2.1 x hx

end Mathri.Expm1.F32.IN.DirTab
