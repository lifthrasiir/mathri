/-
What the binary32 `exp_in`, `exp2_in` and `exp10_in` run outside the range of their fast paths, in every rounding
mode and with no axiom: the ends of `e^(x·L)` at once for a tiny `x ≠ 0` and a huge one, by selects
(`Mathri.F32.outerFn`), else the earlier program:

    |x·L| < 2^-24     1 and its neighbour on the side of x
    x·L ≥ 104         [largest finite, ∞]
    x·L ≤ -104        [0, 2^-149]
-/
module

public import Mathri.Exp2.Spec
public import Mathri.F32.Outer
import Mathri.F32.Class
import Mathri.Real.Exp2
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.F32 FloatLib.Floats

/-- `1` or the word below for a tiny `x`, the largest finite or `0` for a huge one. -/
def expOuter32 : Outer := ⟨some 0x3f800000#32, .neg, 0x7f7fffff#32, 0#32, false⟩

private theorem exp_104 : 2 ^ 128 ≤ Real.exp 104 ∧ Real.exp (-104) < 2 ^ (-149 : ℤ) := by
  have h1 := Real.log_two_lt_d9
  have h2 := Real.log_two_gt_d9
  constructor
  · have e : (2 : ℝ) ^ 128 = Real.exp (128 * Real.log 2) := by
      rw [show (128 : ℝ) = ((128 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log two_pos]
    rw [e]; exact Real.exp_le_exp.2 (by norm_num at h1; linarith only [h1])
  · have e : (2 : ℝ) ^ (-149 : ℤ) = Real.exp (-149 * Real.log 2) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log two_pos, ← Real.rpow_intCast]; norm_num
    rw [e]; exact Real.exp_lt_exp.2 (by norm_num at h1; linarith only [h1])

/-- **`outerFn expOuter32` returns what `slow` does, or strict ends of `e^(x·L)`**, `L > 0`, for a finite `x`, in
any mode. -/
theorem expOuter32_or {S B : ℕ} (hS : 2 ^ 23 ≤ S) (hSB : S < B) (hB : B < 0x7f800000) {L : ℝ} (hL : 0 < L)
    (hSL : wordAbs32 S * L ≤ 1 / 2 ^ 24) (hBL : 104 ≤ wordAbs32 B * L) (mid : Bool) (slow : Fn1I) (slowName name : String)
    (m : IR.Mode) (x : Binary32) :
    (outerFn expOuter32 S B mid slow slowName name).runM m x = slow.runM m x ∨ Fin32 x ∧ val x ≠ 0 ∧
      EnclX ((outerFn expOuter32 S B mid slow slowName name).runM m x).1
        ((outerFn expOuter32 S B mid slow slowName name).runM m x).2 (Real.exp (val x * L)) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := wordVal_consts
  refine outerFn_or (o := expOuter32) (F := fun t => Real.exp (t * L)) hS hSB hB
    (fun w h => by cases h; decide) (fun t neg h0 ht w _ _ => .inl ?_) (fun t neg ht => ?_) mid slow slowName name m x
  · have hv := mul_pos h0 hL
    have h2 : t * L < 1 / 2 ^ 24 := (mul_lt_mul_of_pos_right ht hL).trans_le hSL
    cases neg with
    | false =>
      have h3 := (abs_le.1 (Real.abs_exp_sub_one_le (x := t * L)
        (by rw [abs_of_pos hv]; exact h2.le.trans (by norm_num)))).2
      rw [abs_of_pos hv] at h3
      refine ⟨by change 0x3f800000 + 1 < 0x7f800000; decide, ?_, ?_⟩
      · change wordVal 0x3f800000 < Real.exp (t * L)
        rw [c1]; exact Real.one_lt_exp_iff.2 hv
      · change Real.exp (t * L) < wordVal 0x3f800001
        rw [c2]; linarith only [h2, h3]
    | true =>
      refine ⟨by change 0x3f7fffff + 1 < 0x7f800000; decide, ?_, ?_⟩
      · change wordVal 0x3f7fffff < Real.exp (-t * L)
        rw [c3]; linarith only [h2, Real.add_one_lt_exp (x := -t * L) (by linarith only [hv])]
      · change Real.exp (-t * L) < wordVal 0x3f800000
        rw [c1]; exact Real.exp_lt_one_iff.2 (by linarith only [hv])
  · have h1 := hBL.trans (mul_le_mul_of_nonneg_right ht hL.le)
    cases neg with
    | false => exact .inr ⟨rfl, exp_104.1.trans (Real.exp_le_exp.2 h1)⟩
    | true =>
      refine .inl ⟨by decide, ?_, ?_⟩
      · change wordVal 0 < Real.exp (-t * L)
        rw [c4]; exact Real.exp_pos _
      · change Real.exp (-t * L) < wordVal 1
        rw [c5]; exact (Real.exp_le_exp.2 (by linarith only [h1])).trans_lt exp_104.2

/-- The words of `2^-24` and `151`, for `2^x`, where `L = log 2`. -/
def wOut2 : ℕ := 0x33800000
def wOutB2 : ℕ := 0x43170000

/-- `exp2f_in` outside the fast path. -/
def exp2OuterFn (mid : Bool) (slow : Fn1I) (slowName name : String) : Fn1I :=
  outerFn expOuter32 wOut2 wOutB2 mid slow slowName name

/-- **`exp2OuterFn` encloses strictly in each mode** in which the slow path does. -/
theorem exp2OuterFn_spec (mid : Bool) {slow : Fn1I} {m : IR.Mode} (hS : Exp2Spec32In (slow.runM m)) (slowName name : String) :
    Exp2Spec32In ((exp2OuterFn mid slow slowName name).runM m) := by
  have h1 := Real.log_two_lt_d9
  have h2 := Real.log_two_gt_d9
  have key := expOuter32_or (S := wOut2) (B := wOutB2) (by decide) (by decide) (by decide) Mathri.Real.log2_pos
    (by rw [show wordAbs32 wOut2 = 1 / 2 ^ 24 by unfold wordAbs32 wOut2; norm_num]
        norm_num at h1 ⊢; linarith only [h1])
    (by rw [show wordAbs32 wOutB2 = 151 by unfold wordAbs32 wOutB2; norm_num]
        norm_num at h2; linarith only [h2]) mid slow slowName name m
  obtain ⟨hin, hnan, hinf, hninf⟩ := hS
  have hslow (x : Binary32) (h : ¬ Fin32 x) := (key x).resolve_right fun h' => h h'.1
  refine ⟨fun x hx => ?_, fun x hx => ?_, (hslow _ (by decide)).trans hinf, (hslow _ (by decide)).trans hninf⟩
  · refine (key x).elim (fun e => (congrArg (fun r => EnclX r.1 r.2 _) e).mpr (hin x hx)) fun h => ?_
    have := h.2.2
    rwa [← Mathri.Real.two_rpow_eq] at this
  · exact (congrArg (fun r => ExecFloat.Binary.isNaN r.1 = true ∧ ExecFloat.Binary.isNaN r.2 = true)
      (hslow x (nan_not_fin hx))).mpr (hnan x hx)

end Mathri.Exp2
