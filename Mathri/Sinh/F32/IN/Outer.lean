/-
What the binary32 `sinh_in`, `cosh_in` and `tanh_in` run outside the ranges of their fast paths, in every rounding
mode and with no axiom: the ends at once for a tiny `x ≠ 0` and a huge one, by selects (`Mathri.F32.outerFn`), else
the earlier program:

             |x| < 2^-12                                    |x| huge
    sinhf    x and its neighbour away from 0                ≥ 90: ±[largest finite, ∞]
    coshf    1 and its neighbour above                      ≥ 90: [largest finite, ∞]
    tanhf    x and its neighbour toward 0                   ≥ 10: ±[1 - 2^-24, 1]
-/
module

public import Mathri.F32.Outer
public import Mathri.Sinh.Spec
import Mathri.F32.Class
import Mathri.Real.HypTiny
import Mathri.Real.Sinh

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F32 FloatLib.Floats

/-- The words of `2^-12`, `90` and `10`. -/
def wOut32 : ℕ := 0x39800000
def wOutB32 : ℕ := 0x42b40000
def wOutT32 : ℕ := 0x41200000

def sinhOuter32 : Outer := ⟨none, .none, 0x7f7fffff#32, 0x7f7fffff#32, true⟩
def coshOuter32 : Outer := ⟨some 0x3f800000#32, .none, 0x7f7fffff#32, 0x7f7fffff#32, false⟩
def tanhOuter32 : Outer := ⟨none, .one, 0x3f7fffff#32, 0x3f7fffff#32, true⟩

/-- `sinhf_in` outside the fast paths. -/
def sinhfOuterFn (mid : Bool) (slow : Fn1I) (slowName name : String) : Fn1I :=
  outerFn sinhOuter32 wOut32 wOutB32 mid slow slowName name

/-- `coshf_in` outside the fast paths. -/
def coshfOuterFn (mid : Bool) (slow : Fn1I) (slowName name : String) : Fn1I :=
  outerFn coshOuter32 wOut32 wOutB32 mid slow slowName name

/-- `tanhf_in` outside the fast paths. -/
def tanhfOuterFn (mid : Bool) (slow : Fn1I) (slowName name : String) : Fn1I :=
  outerFn tanhOuter32 wOut32 wOutT32 mid slow slowName name

private theorem out_words : wordAbs32 wOut32 = 1 / 4096 ∧ wordAbs32 wOutB32 = 90 ∧ wordAbs32 wOutT32 = 10 := by
  unfold wordAbs32 wOut32 wOutB32 wOutT32; norm_num

private theorem hyp_90 {t : ℝ} (h : 90 ≤ t) : 2 ^ 128 ≤ Real.sinh t ∧ 2 ^ 128 ≤ Real.cosh t := by
  have h1 := Real.log_two_lt_d9
  have e : (2 : ℝ) ^ 129 = Real.exp (129 * Real.log 2) := by
    rw [show (129 : ℝ) = ((129 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log two_pos]
  have h2 : (2 : ℝ) ^ 129 * (1 + 1 / 2) ≤ Real.exp t := by
    have h3 := Real.add_one_le_exp (1 / 2 : ℝ)
    have h4 : Real.exp (129 * Real.log 2) * Real.exp (1 / 2) ≤ Real.exp t := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by norm_num at h1; linarith only [h, h1])
    rw [e]
    exact (mul_le_mul_of_nonneg_left (by linarith only [h3]) (Real.exp_pos _).le).trans h4
  have h5 := Real.exp_pos (-t)
  have h6 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [h])
  rw [Real.sinh_eq, Real.cosh_eq]
  constructor <;> linarith only [h2, h5, h6]

private theorem cube_lt {t : ℝ} (h0 : 0 < t) (h1 : t < 1 / 4096) : t ^ 3 / 2 < t * (1 / 2 ^ 24) := by
  have h2 : t * t < 1 / 4096 * (1 / 4096) := mul_lt_mul h1 h1.le h0 (by norm_num)
  have h3 := mul_lt_mul_of_pos_left h2 h0
  have e : t ^ 3 = t * (t * t) := by ring
  rw [e]; linarith only [h3, h0]

/-- An odd function on the magnitude: its value with the sign put back. -/
private theorem odd_mag {F : ℝ → ℝ} (hF : ∀ t, F (-t) = -F t) (neg : Bool) (t : ℝ) :
    (if true && neg then -F (if neg then -t else t) else F (if neg then -t else t)) = F t := by
  cases neg
  · rfl
  · change -F (-t) = F t
    rw [hF, neg_neg]

theorem sinhfOuterFn_spec (mid : Bool) {slow : Fn1I} {m : IR.Mode} (hS : SinhSpec32In (slow.runM m)) (slowName name : String) :
    SinhSpec32In ((sinhfOuterFn mid slow slowName name).runM m) := by
  obtain ⟨w1, w2, -⟩ := out_words
  have key := outerFn_or (o := sinhOuter32) (S := wOut32) (B := wOutB32) (F := Real.sinh) (by decide) (by decide)
    (by decide) (fun w h => by cases h)
    (fun t neg h0 ht w hw e => by
      rw [show sinhOuter32.odd = true from rfl, odd_mag Real.sinh_neg]
      rw [w1] at ht
      obtain ⟨s1, s2⟩ := Mathri.Real.sinh_tiny h0 ht
      have st := (wordVal_step w hw).1
      have := cube_lt h0 ht
      rw [e] at st
      have hlt : wordVal w < wordVal 0x39800000 := by
        rw [e]; refine ht.trans_eq ?_; unfold wordVal wordAbs32; norm_num
      have hw' : w < 0x39800000 := not_le.1 fun h => absurd (wordVal_le h) (not_le.2 hlt)
      exact .inl ⟨by change w - 0 + 1 < _; omega, e.trans_lt s1, by
        change _ < wordVal (w - 0 + 1); rw [Nat.sub_zero]; linarith only [st, s2, this]⟩)
    (fun t neg ht => by
      rw [show sinhOuter32.odd = true from rfl, odd_mag Real.sinh_neg]
      rw [w2] at ht
      exact .inr ⟨by cases neg <;> rfl, (hyp_90 ht).1⟩) mid slow slowName name m
  obtain ⟨h1, h2, h3, h4, h5⟩ := hS
  have hslow (x : Binary32) (h : ¬ (Fin32 x ∧ val x ≠ 0)) := (key x).resolve_right fun h' => h ⟨h'.1, h'.2.1⟩
  refine ⟨fun x hx => ?_, (hslow _ fun h => absurd h.1 (by decide)).trans h2,
    (hslow _ fun h => absurd h.1 (by decide)).trans h3, fun x hx => ?_,
    fun x hx h => (hslow x fun h' => h'.2 h).trans (h5 x hx h)⟩
  · exact (key x).elim (fun e => (congrArg (fun r => EnclX r.1 r.2 _) e).mpr (h1 x hx)) (·.2.2)
  · exact (congrArg (fun r => ExecFloat.Binary.isNaN r.1 = true ∧ ExecFloat.Binary.isNaN r.2 = true)
      (hslow x fun h => nan_not_fin hx h.1)).mpr (h4 x hx)

theorem tanhfOuterFn_spec (mid : Bool) {slow : Fn1I} {m : IR.Mode} (hS : TanhSpec32In (slow.runM m)) (slowName name : String) :
    TanhSpec32In ((tanhfOuterFn mid slow slowName name).runM m) := by
  obtain ⟨w1, -, w3⟩ := out_words
  obtain ⟨c1, -, c3, -, -⟩ := wordVal_consts
  have key := outerFn_or (o := tanhOuter32) (S := wOut32) (B := wOutT32) (F := Real.tanh) (by decide) (by decide)
    (by decide) (fun w h => by cases h)
    (fun t neg h0 ht w hw e => by
      rw [show tanhOuter32.odd = true from rfl, odd_mag Real.tanh_neg]
      rw [w1] at ht
      obtain ⟨s1, s2⟩ := Mathri.Real.tanh_tiny_pos h0 ht
      have st := (wordVal_step w hw).2
      have := cube_lt h0 ht
      rw [e] at st
      have hlt : wordVal w < wordVal 0x39800000 := by
        rw [e]; refine ht.trans_eq ?_; unfold wordVal wordAbs32; norm_num
      have hw' : w < 0x39800000 := not_le.1 fun h => absurd (wordVal_le h) (not_le.2 hlt)
      exact .inl ⟨by change w - 1 + 1 < _; omega, by
        change wordVal (w - 1) < _; linarith only [st, s1, this], by
        change _ < wordVal (w - 1 + 1); rw [Nat.sub_add_cancel hw, e]; exact s2⟩)
    (fun t neg ht => by
      rw [show tanhOuter32.odd = true from rfl, odd_mag Real.tanh_neg]
      rw [w3] at ht
      obtain ⟨h1, h2⟩ := Mathri.Real.tanh_ge_ten ht
      have e : tanhOuter32.low false neg 0 = 0x3f7fffff := by cases neg <;> rfl
      rw [e]
      exact .inl ⟨by decide, by rw [c3]; linarith only [h1], by
        change _ < wordVal 0x3f800000; rw [c1]; exact h2⟩) mid slow slowName name m
  obtain ⟨h1, h2, h3, h4, h5⟩ := hS
  have hslow (x : Binary32) (h : ¬ (Fin32 x ∧ val x ≠ 0)) := (key x).resolve_right fun h' => h ⟨h'.1, h'.2.1⟩
  refine ⟨fun x hx => ?_, (hslow _ fun h => absurd h.1 (by decide)).trans h2,
    (hslow _ fun h => absurd h.1 (by decide)).trans h3, fun x hx => ?_,
    fun x hx h => (hslow x fun h' => h'.2 h).trans (h5 x hx h)⟩
  · exact (key x).elim (fun e => (congrArg (fun r => EnclX r.1 r.2 _) e).mpr (h1 x hx)) (·.2.2)
  · exact (congrArg (fun r => ExecFloat.Binary.isNaN r.1 = true ∧ ExecFloat.Binary.isNaN r.2 = true)
      (hslow x fun h => nan_not_fin hx h.1)).mpr (h4 x hx)

theorem coshfOuterFn_spec (mid : Bool) {slow : Fn1I} {m : IR.Mode} (hS : CoshSpec32In (slow.runM m)) (slowName name : String) :
    CoshSpec32In ((coshfOuterFn mid slow slowName name).runM m) := by
  obtain ⟨w1, w2, -⟩ := out_words
  obtain ⟨c1, c2, -, -, -⟩ := wordVal_consts
  have ev (neg : Bool) (t : ℝ) : Real.cosh (if neg then -t else t) = Real.cosh t := by
    cases neg
    · rfl
    · exact Real.cosh_neg t
  have key := outerFn_or (o := coshOuter32) (S := wOut32) (B := wOutB32) (F := Real.cosh) (by decide) (by decide)
    (by decide) (fun w h => by cases h; decide)
    (fun t neg h0 ht w hw e => by
      change InCell 0x3f800000 (Real.cosh _)
      rw [ev]
      rw [w1] at ht
      obtain ⟨s1, s2⟩ := Mathri.Real.cosh_tiny h0.ne' (by rwa [abs_of_pos h0])
      exact .inl ⟨by decide, by rwa [c1], by rwa [c2]⟩)
    (fun t neg ht => by
      change InCell _ (Real.cosh _)
      rw [ev]
      rw [w2] at ht
      exact .inr ⟨by cases neg <;> rfl, (hyp_90 ht).2⟩) mid slow slowName name m
  obtain ⟨h1, h2, h3, h4⟩ := hS
  have hslow (x : Binary32) (h : ¬ Fin32 x) := (key x).resolve_right fun h' => h h'.1
  refine ⟨fun x hx => ?_, (hslow _ (by decide)).trans h2, (hslow _ (by decide)).trans h3, fun x hx => ?_⟩
  · exact (key x).elim (fun e => (congrArg (fun r => EnclX r.1 r.2 _) e).mpr (h1 x hx)) (·.2.2)
  · exact (congrArg (fun r => ExecFloat.Binary.isNaN r.1 = true ∧ ExecFloat.Binary.isNaN r.2 = true)
      (hslow x (nan_not_fin hx))).mpr (h4 x hx)

end Mathri.Sinh
