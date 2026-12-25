/-
The faithful binary64 `sinh` and `cosh` (`p0`) on the kernel of the first stages of
`mathri_sinh_cr` and `mathri_cosh_cr` (`Mathri.Sinh.quickHKerIR`), without their rounding test:

    if lo ≤ |x| < 3.4:  h, l  with h + l within 4.83·2^-63·cosh x of the result;  h + l
    else slow(x)                              lo = 1/16 (sinh), 2^-26 (cosh)

`slow` is a whole faithful program, called cold. No axiom.
-/
module

public import Mathri.Promise.Far
public import Mathri.Sinh.F64.CR.HypQuickFn
public import Mathri.Sinh.Spec
public import Mathri.Exp2.F64.CR.QuickTable
import Mathri.Exp.F64.CR.QuickH
import Mathri.Exp2.F64.CR.Quick
import Mathri.Exp2.F64.Err
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Word
import Mathri.Sinh.F64.CR.HypQuick
import Mathri.Sinh.F64.CR.HypQuickRel

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `sinh`. -/
def sinhP0Fn (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) : Fn1D :=
  ⟨name, quickShellIR wQuickLoS wQuickHiH (quickHKerIR true T (.add64 (v# 1) (v# 0)))
    (slow.far slowName (v# 0))⟩

/-- `cosh`. -/
def coshP0Fn (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) : Fn1D :=
  ⟨name, quickShellIR wQuickLoC wQuickHiH (quickHKerIR false T (.add64 (v# 1) (v# 0)))
    (slow.far slowName (v# 0))⟩

theorem sinhP0Fn_run (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) (x : Binary64) :
    (sinhP0Fn T slow slowName name).run x =
      quickShellF wQuickLoS wQuickHiH (fun x => quickSh T x + quickSl T x) slow.run x := by
  unfold sinhP0Fn quickHKerIR quickShellIR quickTabIR quickShellF Fn1D.far Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq, ite_true]
  rfl

theorem coshP0Fn_run (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) (x : Binary64) :
    (coshP0Fn T slow slowName name).run x =
      quickShellF wQuickLoC wQuickHiH (fun x => quickHS T x + quickCl T x) slow.run x := by
  unfold coshP0Fn quickHKerIR quickShellIR quickTabIR quickShellF Fn1D.far Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq, Bool.false_eq_true,
    ite_false]
  rfl

/-- `RN(a + b)` is faithful when `a + b` is within `|Y|·2^-54` of `Y`. -/
theorem add_faithful {a b : Binary64} {Y : ℝ} (fa : Fin64 a) (fb : Fin64 b) (ha : |val a| ≤ 32)
    (hb : |val b| ≤ 32) (hV : |val a + val b - Y| ≤ |Y| / 2 ^ 54) :
    Fin64 (a + b) ∧ |val (a + b) - Y| ≤ ulp Y := by
  obtain ⟨f, -, -⟩ := rn_add fa fb ha hb (by norm_num)
  refine ⟨f, ?_⟩
  rw [add_val f]
  refine faithful (hV.trans ?_)
  have := ulp_ge Y
  rw [zpow_neg] at this
  norm_num at this ⊢; linarith only [this]

/-- **`sinh_p0` is faithful**, given a faithful slow path. -/
theorem sinhP0Fn_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {slow : Fn1D} (hS : SinhSpec64 slow.run 0)
    (slowName name : String) : SinhSpec64 (sinhP0Fn T slow slowName name).run 0 := by
  rw [funext (sinhP0Fn_run T slow slowName name)]
  obtain ⟨hcr, hhi, hlo, hinf, hninf, hnan, h0⟩ := hS
  obtain ⟨wL, -, wH⟩ := wordAbs_hyp
  have hslow : ∀ x : Binary64,
      (Fin64 x → |val x| < 1 / 16 ∨ 7656119366529843 / 2251799813685248 ≤ |val x|) →
      quickShellF wQuickLoS wQuickHiH (fun x => quickSh T x + quickSl T x) slow.run x = slow.run x :=
    fun x hx => quickShell_out (by decide) (by decide) (by decide) wL wH _ _ hx
  refine ⟨fun x hx hb => ?_, fun x hx h => ?_, fun x hx h => ?_, ?_, ?_, fun x hx => ?_,
    fun x hx h => ?_⟩
  · rcases quickShell_ge (lo := wQuickLoS) (by decide) (by decide) (by decide) wL wH
      (fun x => quickSh T x + quickSl T x) slow.run x with ⟨-, hxl, hxa, he⟩ | he
    · rw [he]
      have hxa' := hxa.le.trans (by norm_num : (7656119366529843 / 2251799813685248 : ℝ) ≤ 34 / 10)
      obtain ⟨-, fh, fl, h1, h2, hh, hl, hV⟩ := quickSinhV hT hs hx hxa'
      have hr := (quickSinhV_rel hT hs hx hxa' hxl).1
      rw [zpow_zero, one_mul]
      exact add_faithful fh fl (hh.trans h2) (hl.trans (by linarith only [h2]))
        (hV.trans (by norm_num at hr ⊢; linarith only [hr, abs_nonneg (Real.sinh (val x))]))
    · rw [he]; exact hcr x hx hb
  · rw [hslow x (fun _ => .inr (hyp_big (h.trans (Real.sinh_lt_cosh _).le)))]; exact hhi x hx h
  · rw [hslow x (fun _ => .inr (by
      have h' : (2 : ℝ) ^ 1024 ≤ Real.sinh (-val x) := by rw [Real.sinh_neg]; linarith only [h]
      have := hyp_big (h'.trans (Real.sinh_lt_cosh _).le)
      rwa [abs_neg] at this))]
    exact hlo x hx h
  · rw [hslow inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hf => absurd hf (by decide))]; exact hninf
  · rw [hslow x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [hslow x (fun _ => .inl (by rw [h, abs_zero]; norm_num))]; exact h0 x hx h

/-- **`cosh_p0` is faithful**, given a faithful slow path. -/
theorem coshP0Fn_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {slow : Fn1D} (hS : CoshSpec64 slow.run 0)
    (slowName name : String) : CoshSpec64 (coshP0Fn T slow slowName name).run 0 := by
  rw [funext (coshP0Fn_run T slow slowName name)]
  obtain ⟨hcr, hhi, hnan, hinf, hninf⟩ := hS
  obtain ⟨-, wL, wH⟩ := wordAbs_hyp
  have hslow : ∀ x : Binary64,
      (Fin64 x → |val x| < 1 / 2 ^ 26 ∨ 7656119366529843 / 2251799813685248 ≤ |val x|) →
      quickShellF wQuickLoC wQuickHiH (fun x => quickHS T x + quickCl T x) slow.run x = slow.run x :=
    fun x hx => quickShell_out (by decide) (by decide) (by decide) wL wH _ _ hx
  refine ⟨fun x hx hb => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · rcases quickShell_ge (lo := wQuickLoC) (by decide) (by decide) (by decide) wL wH
      (fun x => quickHS T x + quickCl T x) slow.run x with ⟨-, -, hxa, he⟩ | he
    · rw [he]
      obtain ⟨fS, fl, h1, h2, hl, hV⟩ := quickCoshV hT hs hx (hxa.le.trans (by norm_num))
      have hc := Real.one_le_cosh (val x)
      rw [zpow_zero, one_mul]
      refine add_faithful fS fl (by rw [abs_of_nonneg (by linarith only [h1])]; exact h2)
        (hl.trans (by linarith only [h2])) (hV.trans ?_)
      have e1 := (abs_le.1 hV).2
      have e2 := (abs_le.1 hl).1
      rw [abs_of_nonneg (by linarith only [hc])]
      norm_num at e1 e2 ⊢; linarith only [e1, e2, h1, hc]
    · rw [he]; exact hcr x hx hb
  · rw [hslow x (fun _ => .inr (hyp_big h))]; exact hhi x hx h
  · rw [hslow x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [hslow inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hf => absurd hf (by decide))]; exact hninf

end Mathri.Sinh
