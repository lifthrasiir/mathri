/-
What `expm1f_in` runs outside the range of its fast path, in every rounding mode and with no axiom: the ends at
once for a tiny `x ≠ 0` and a huge one, by selects (`Mathri.F32.outerFn`), else the earlier program:

    |x| < 2^-25       x and its neighbour above
    x ≥ 90            [largest finite, ∞]
    x ≤ -90           [-1, -1 + 2^-24]
-/
module

public import Mathri.Expm1.Spec
public import Mathri.F32.Outer
import Mathri.F32.Class

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F32 FloatLib.Floats

/-- The words of `2^-25` and `90`. -/
def wOutM32 : ℕ := 0x33000000
def wOutBM32 : ℕ := 0x42b40000

def expm1Outer32 : Outer := ⟨none, .neg, 0x7f7fffff#32, 0x3f7fffff#32, true⟩

/-- `expm1f_in` outside the fast path. -/
def expm1fOuterFn (mid : Bool) (slow : Fn1I) (slowName name : String) : Fn1I :=
  outerFn expm1Outer32 wOutM32 wOutBM32 mid slow slowName name

private theorem exp_90 {t : ℝ} (h : 90 ≤ t) : 2 ^ 129 ≤ Real.exp t ∧ Real.exp (-t) < 1 / 2 ^ 24 := by
  have h1 := Real.log_two_lt_d9
  have e : (2 : ℝ) ^ 129 = Real.exp (129 * Real.log 2) := by
    rw [show (129 : ℝ) = ((129 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log two_pos]
  have h2 : (2 : ℝ) ^ 129 ≤ Real.exp t := by
    rw [e]; exact Real.exp_le_exp.2 (by norm_num at h1; linarith only [h, h1])
  refine ⟨h2, ?_⟩
  rw [Real.exp_neg, ← one_div]
  exact one_div_lt_one_div_of_lt (by positivity) (lt_of_lt_of_le (by norm_num) h2)

/-- `e^x - 1` within `x²` of `x`, above it. -/
private theorem near_x {t : ℝ} (h0 : 0 < t) (h1 : t < 1 / 2 ^ 25) :
    (t < Real.exp t - 1 ∧ Real.exp t - 1 < t * (1 + 1 / 2 ^ 24)) ∧
      (t * (1 - 1 / 2 ^ 24) < -(Real.exp (-t) - 1) ∧ -(Real.exp (-t) - 1) < t) := by
  have sq : t ^ 2 < t * (1 / 2 ^ 24) := by
    rw [pow_two]; exact mul_lt_mul_of_pos_left (h1.trans (by norm_num)) h0
  have b (s : ℝ) (hs : |s| = t) := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := s) (by
    rw [hs]; exact h1.le.trans (by norm_num)))).2
  have b1 := b t (abs_of_pos h0)
  have b2 := b (-t) (by rw [abs_neg, abs_of_pos h0])
  rw [neg_sq] at b2
  have a1 := Real.add_one_lt_exp h0.ne'
  have a2 := Real.add_one_lt_exp (x := -t) (by linarith only [h0])
  exact ⟨⟨by linarith only [a1], by linarith only [b1, sq]⟩, by linarith only [b2, sq], by linarith only [a2]⟩

/-- **`expm1fOuterFn` encloses strictly in each mode** in which the slow path does. -/
theorem expm1fOuterFn_spec (mid : Bool) {slow : Fn1I} {m : IR.Mode} (hS : Expm1Spec32In (slow.runM m)) (slowName name : String) :
    Expm1Spec32In ((expm1fOuterFn mid slow slowName name).runM m) := by
  obtain ⟨c1, -, c3, -, -⟩ := wordVal_consts
  have w1 : wordAbs32 wOutM32 = 1 / 2 ^ 25 := by unfold wordAbs32 wOutM32; norm_num
  have w2 : wordAbs32 wOutBM32 = 90 := by unfold wordAbs32 wOutBM32; norm_num
  have key := outerFn_or (o := expm1Outer32) (S := wOutM32) (B := wOutBM32) (F := fun t => Real.exp t - 1)
    (by decide) (by decide) (by decide) (fun w h => by cases h)
    (fun t neg h0 ht w hw e => by
      rw [w1] at ht
      obtain ⟨⟨p1, p2⟩, n1, n2⟩ := near_x h0 ht
      obtain ⟨st, st'⟩ := wordVal_step w hw
      rw [e] at st st'
      have hlt : wordVal w < wordVal 0x33000000 := by
        rw [e]; refine ht.trans_eq ?_; unfold wordVal wordAbs32; norm_num
      have hw' : w < 0x33000000 := not_le.1 fun h => absurd (wordVal_le h) (not_le.2 hlt)
      cases neg with
      | false =>
        exact .inl ⟨by change w - 0 + 1 < _; omega, e.trans_lt p1, by
          change _ < wordVal (w - 0 + 1); rw [Nat.sub_zero]; exact p2.trans st⟩
      | true =>
        exact .inl ⟨by change w - 1 + 1 < _; omega, st'.trans_lt n1, by
          change _ < wordVal (w - 1 + 1); rw [Nat.sub_add_cancel hw, e]; exact n2⟩)
    (fun t neg ht => by
      rw [w2] at ht
      obtain ⟨h1, h2⟩ := exp_90 ht
      cases neg with
      | false => exact .inr ⟨rfl, by change _ ≤ Real.exp t - 1; linarith only [h1]⟩
      | true =>
        have h3 := Real.exp_pos (-t)
        refine .inl ⟨by decide, ?_, ?_⟩
        · change wordVal 0x3f7fffff < -(Real.exp (-t) - 1); rw [c3]; linarith only [h2]
        · change -(Real.exp (-t) - 1) < wordVal 0x3f800000; rw [c1]; linarith only [h3]) mid slow slowName name m
  obtain ⟨hin, hnan, hinf, hninf⟩ := hS
  have hslow (x : Binary32) (h : ¬ Fin32 x) := (key x).resolve_right fun h' => h h'.1
  refine ⟨fun x hx => ?_, fun x hx => ?_, (hslow _ (by decide)).trans hinf, (hslow _ (by decide)).trans hninf⟩
  · exact (key x).elim (fun e => (congrArg (fun r => EnclX r.1 r.2 _) e).mpr (hin x hx)) (·.2.2)
  · exact (congrArg (fun r => ExecFloat.Binary.isNaN r.1 = true ∧ ExecFloat.Binary.isNaN r.2 = true)
      (hslow x (nan_not_fin hx))).mpr (hnan x hx)

end Mathri.Expm1
