/-
`mathri_exp2m1f_in` with FMA in the directed modes, on the table kernel of `mathri_exp2m1f_cr`
(`Mathri.Exp2m1.Tab.kF`) in the caller's mode: `Mathri.FastM.dirInFn`, on `Mathri.Exp2m1.Tab.range`. The inputs that the
axiom `Mathri.TMD.exp2m1f_cell` lists there are evaluated in each mode (`evalIn`). At an integer the kernel is exact, and the test in front of its ends fails.
-/
module

public import Mathri.Exp2m1.F32.CR.GenTab
public import Mathri.Exp2.F32.IN.DirFn
public import Mathri.Exp2m1.Spec
import Mathri.F32.Class
import Mathri.F32.InM1
import Mathri.Real.Exp2
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Exp2m1.F32.IN.DirTab

open Mathri.IR Mathri.F64 Mathri.FastM Mathri.Exp2m1 FloatLib.Floats

set_option maxRecDepth 100000 in
theorem evalIn (m : Mode) : hardIn (Mathri.Exp2m1.Tab.kF m) m CR.GenTab.hard = true := by
  cases m <;> float_decide [hardIn, isF32, F32.tail2FM, rndM, tail7F, est4F, teF, tlF, extM, f64w, f32w, wBig, bits32, wOne64, Mathri.Exp2.Tab.T7, Mathri.Exp2.Tab.TL7, redS, redR, Mathri.Exp2m1.Tab.CE2, Mathri.Exp2m1.Tab.wL64, Mathri.Exp2m1.Tab.kF, CR.GenTab.hard]

/-- `2^i - 1` is a binary32 for the integers of the range. -/
private theorem pow_sub_one_grid {i : ℤ} (h1 : -24 < i) (h2 : i < 24) : F32.OnGrid ((2 : ℝ) ^ (i : ℝ) - 1) := by
  rw [Real.rpow_intCast]
  rcases le_or_gt 0 i with h | h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    refine ⟨2 ^ n - 1, 0, by push_cast; simp, ?_, by norm_num⟩
    have a : (1 : ℤ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have b : (2 : ℤ) ^ n ≤ 2 ^ 23 := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [abs_of_nonneg (by omega)]; omega
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -i by omega)
    obtain rfl : i = -(n : ℤ) := by omega
    refine ⟨1 - 2 ^ n, -(n : ℤ), ?_, ?_, by omega⟩
    · push_cast
      rw [sub_mul, one_mul, zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
    have a : (1 : ℤ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have b : (2 : ℤ) ^ n ≤ 2 ^ 23 := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [abs_sub_comm, abs_of_nonneg (by omega)]; omega

/-- The program: the kernel in front of `els`, with `slow` for the exact values. -/
def fn (slow : Fn1I) (slowName : String) (els : Fn1I) (name : String) : Fn1I :=
  dirInFn Mathri.Exp2m1.Tab.range Mathri.Exp2m1.Tab.kIR slow slowName els name

/-- **The program encloses strictly** in the mode `m`, as `slow` and `els` do. -/
theorem spec_of (hax : type_of% Mathri.TMD.exp2m1f_cell) {m : Mode} {slow els : Fn1I}
    (hs : Exp2m1Spec32In (slow.runM m)) (he : Exp2m1Spec32In (els.runM m)) (slowName name : String) :
    Exp2m1Spec32In ((fn slow slowName els name).runM m) := by
  have hR : Mathri.Exp2m1.Tab.range.ok := by unfold Range.ok Mathri.Exp2m1.Tab.range; norm_num
  have hK := fun ux x => Mathri.Exp2m1.Tab.kIR_evalM m ux x
  have hoff (x : Binary32) (hx : ¬ F32.Fin32 x) : (fn slow slowName els name).runM m x = els.runM m x :=
    dirInFn_off slow els hR hK slowName name hx
  refine ⟨fun x hx => ?_, fun x hx => ?_, (hoff _ (by decide)).trans he.2.2.1, (hoff _ (by decide)).trans he.2.2.2⟩
  · refine dirInFn_fin hR rfl hK (Y := fun x => (2 : ℝ) ^ F32.val x - 1) hs.1 he.1 (fun x hx hr hlo hhi ht => ?_) x hx
    rw [show F32.wordAbs32 Mathri.Exp2m1.Tab.range.lo = 1 / 2 ^ 7 by unfold Mathri.Exp2m1.Tab.range F32.wordAbs32; norm_num] at hlo
    rw [show F32.wordAbs32 Mathri.Exp2m1.Tab.range.hi = 24 by unfold Mathri.Exp2m1.Tab.range F32.wordAbs32; norm_num] at hhi
    have h2 := Real.log_two_gt_d9
    have hlow : (2 : ℝ) ^ (-149 : ℤ) ≤ |(2 : ℝ) ^ F32.val x - 1| := by
      rw [Mathri.Real.two_rpow_eq]
      refine F32.abs_exp_sub_one_ge ?_
      rw [abs_mul, abs_of_pos Mathri.Real.log2_pos]
      refine le_trans (by norm_num) (mul_le_mul hlo (by linarith only [h2] : (1 / 2 : ℝ) ≤ Real.log 2) (by norm_num) (abs_nonneg _))
    have hM : |(2 : ℝ) ^ F32.val x - 1| ≤ F32.maxR := by
      have hv : (2 : ℝ) ^ F32.val x ≤ 2 ^ (24 : ℤ) := by
        rw [← Mathri.Real.two_rpow_int]; exact Mathri.Real.two_rpow_le (by push_cast; exact (abs_lt.1 hhi).2.le)
      refine (abs_sub _ _).trans ?_
      rw [abs_of_pos (Mathri.Real.two_rpow_pos _), abs_one, F32.maxR, F32.posMax_eq]
      exact (add_le_add_left hv 1).trans (by norm_num)
    by_cases hi : ∃ i : ℤ, F32.val x = i
    · obtain ⟨i, hi⟩ := hi
      obtain ⟨yf, yv⟩ := Mathri.Exp2m1.Tab.kF_int m hx hlo hhi hi
      have hb := abs_lt.1 hhi
      rw [hi] at hb
      have b1 : -24 < i := by exact_mod_cast hb.1
      have b2 : i < 24 := by exact_mod_cast hb.2
      have h0 : (2 : ℝ) ^ F32.val x - 1 ≠ 0 := fun h => by
        rw [h, abs_zero] at hlow; exact absurd hlow (not_le.2 (by positivity))
      obtain ⟨z, zf, zv⟩ := F32.exists_of_grid (pow_sub_one_grid b1 b2) (by rw [← hi]; exact hM)
      rw [← hi] at zv
      rw [isF32_of_val m yf (by rw [yv]; exact hM) (by rw [yv]; exact h0) zf (yv.trans zv.symm)] at ht
      exact absurd ht (by decide)
    · exact CellKer.enclX CR.GenTab.hardOK m (evalIn m) hr
        (fun m => Mathri.Exp2m1.Tab.fast_cell m hax hx hlo hhi hi) hlow ht
  · rw [hoff x (F32.nan_not_fin hx)]; exact he.2.1 x hx

end Mathri.Exp2m1.F32.IN.DirTab
