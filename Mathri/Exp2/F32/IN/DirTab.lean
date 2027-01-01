/-
`mathri_exp2f_in` with FMA in the directed modes, on the table kernel of `mathri_exp2f_cr`
(`Mathri.Exp2.Tab.kF`) in the caller's mode: `Mathri.FastM.dirInFn`, on `Mathri.Exp2.Tab.range`. The inputs that the
axiom `Mathri.TMD.exp2f_cell` lists there are evaluated in each mode (`evalIn`). At an integer the kernel is exact, and the test in front of its ends fails.
-/
module

public import Mathri.Exp2.F32.CR.GenTab
public import Mathri.Exp2.F32.IN.DirFn
public import Mathri.Exp2.Spec
import Mathri.F32.Class
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2.F32.IN.DirTab

open Mathri.IR Mathri.F64 Mathri.FastM Mathri.Exp2 FloatLib.Floats

set_option maxRecDepth 100000 in
theorem evalIn (m : Mode) : hardIn (Mathri.Exp2.Tab.kF m) m CR.GenTab.hard = true := by
  cases m <;> float_decide [hardIn, isF32, F32.tail2FM, rndM, tail8F, est4F, teF, extM, f64w, f32w, wBig, bits32, Mathri.Exp2.Tab.T8, redS, redR, Mathri.Exp2.Tab.C2, Mathri.Exp2.Tab.kF, CR.GenTab.hard]

/-- The program: the kernel in front of `els`, with `slow` for the exact values. -/
def fn (slow : Fn1I) (slowName : String) (els : Fn1I) (name : String) : Fn1I :=
  dirInFn Mathri.Exp2.Tab.range Mathri.Exp2.Tab.kIR slow slowName els name

/-- **The program encloses strictly** in the mode `m`, as `slow` and `els` do. -/
theorem spec_of (hax : type_of% Mathri.TMD.exp2f_cell) {m : Mode} {slow els : Fn1I}
    (hs : Exp2Spec32In (slow.runM m)) (he : Exp2Spec32In (els.runM m)) (slowName name : String) :
    Exp2Spec32In ((fn slow slowName els name).runM m) := by
  have hR : Mathri.Exp2.Tab.range.ok := by unfold Range.ok Mathri.Exp2.Tab.range; norm_num
  have hK := fun ux x => Mathri.Exp2.Tab.kIR_evalM m ux x
  have hoff (x : Binary32) (hx : ¬ F32.Fin32 x) : (fn slow slowName els name).runM m x = els.runM m x :=
    dirInFn_off slow els hR hK slowName name hx
  refine ⟨fun x hx => ?_, fun x hx => ?_, (hoff _ (by decide)).trans he.2.2.1, (hoff _ (by decide)).trans he.2.2.2⟩
  · refine dirInFn_fin hR rfl hK (Y := fun x => (2 : ℝ) ^ F32.val x) hs.1 he.1 (fun x hx hr hlo hhi ht => ?_) x hx
    rw [show F32.wordAbs32 Mathri.Exp2.Tab.range.lo = 1 / 2 ^ 8 by unfold Mathri.Exp2.Tab.range F32.wordAbs32; norm_num] at hlo
    rw [show F32.wordAbs32 Mathri.Exp2.Tab.range.hi = 126 by unfold Mathri.Exp2.Tab.range F32.wordAbs32; norm_num] at hhi
    have hp := Mathri.Real.two_rpow_pos (F32.val x)
    have hlow : (2 : ℝ) ^ (-149 : ℤ) ≤ |(2 : ℝ) ^ F32.val x| := by
      rw [abs_of_pos hp, ← Mathri.Real.two_rpow_int]
      exact Mathri.Real.two_rpow_le (by push_cast; linarith only [(abs_lt.1 hhi).1])
    by_cases hi : ∃ i : ℤ, F32.val x = i
    · obtain ⟨i, hi⟩ := hi
      obtain ⟨yf, yv⟩ := Mathri.Exp2.Tab.kF_int m hx hlo hhi hi
      have hb := abs_lt.1 hhi
      rw [hi] at hb
      have b1 : -126 < i := by exact_mod_cast hb.1
      have b2 : i < 126 := by exact_mod_cast hb.2
      have e : (2 : ℝ) ^ F32.val x = (1 : ℤ) * 2 ^ i := by rw [hi, Mathri.Real.two_rpow_int]; push_cast; ring
      have hM : |(2 : ℝ) ^ F32.val x| ≤ F32.maxR := by
        rw [abs_of_pos hp, hi, Mathri.Real.two_rpow_int, F32.maxR, F32.posMax_eq]
        exact (zpow_le_zpow_right₀ (by norm_num) b2.le).trans (by norm_num)
      obtain ⟨z, zf, zv⟩ := F32.exists_of_grid ⟨1, i, e, by norm_num, by omega⟩ hM
      rw [isF32_of_val m yf (by rw [yv]; exact hM) (by rw [yv]; exact hp.ne') zf (yv.trans zv.symm)] at ht
      exact absurd ht (by decide)
    · exact CellKer.enclX CR.GenTab.hardOK m (evalIn m) hr
        (fun m => Mathri.Exp2.Tab.fast_cell m hax hx hlo hhi hi) hlow ht
  · rw [hoff x (F32.nan_not_fin hx)]; exact he.2.1 x hx

end Mathri.Exp2.F32.IN.DirTab
