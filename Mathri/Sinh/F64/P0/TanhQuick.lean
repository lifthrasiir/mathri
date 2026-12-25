/-
The faithful binary64 `tanh` (`p0`) on the kernel of `mathri_tanh_cr`'s first stage
(`Mathri.Sinh.tqKerIR`), without its rounding test, on the whole table:

    if 1/16 ≤ |x| < 20:  Ts, l  with Ts + l within 1.45·2^-53·|l| + 2^-101 of tanh x
                         (10·2^-64 for 2^-101 from 4 up);  Ts + l
    else slow(x)

`slow` is a whole faithful program. No axiom.
-/
module

public import Mathri.Promise.Far
public import Mathri.Sinh.F64.CR.TanhQuickFn
public import Mathri.Sinh.Spec
import Mathri.Exp.F64.CR.QuickH
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Err
import Mathri.F64.Word
import Mathri.Sinh.F64.CR.TanhQuick
import Mathri.Sinh.F64.CR.TanhQuickB
import Mathri.Sinh.F64.Wide

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The Lean model. -/
def tanhP0QF (T : List (BitVec 64)) (slow : Binary64 → Binary64) : Binary64 → Binary64 :=
  quickShellF wQuickLoT wWideHiT (fun x => a64Sgn (tqTabF T x 0#64) x + tqLF T x) slow

/-- The program. -/
def tanhP0QFn (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) : Fn1D :=
  ⟨name, quickShellIR wQuickLoT wWideHiT (tqKerIR T (.add64 (v# 0) (v# 1)))
    (slow.far slowName (v# 0))⟩

theorem tanhP0QFn_run (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) (x : Binary64) :
    (tanhP0QFn T slow slowName name).run x = tanhP0QF T slow.run x := by
  unfold tanhP0QFn tqKerIR quickShellIR tanhP0QF quickShellF Fn1D.far Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq]
  rfl

theorem wordAbs_tq : wordAbs wQuickLoT.toNat = 1 / 16 ∧ wordAbs wQuickHiT.toNat = 4 := by
  change wordAbs 0x3fb0000000000000 = 1 / 16 ∧ wordAbs 0x4010000000000000 = 4
  unfold wordAbs; norm_num

/-- **The kernel's value is faithful** on the whole table. -/
theorem tanhWide_faithful {T : List (BitVec 64)} (hT : tqTabOK T = true) (hTB : tqTabBOK T = true)
    {x : Binary64} (hx : Fin64 x) (hxl : 1 / 16 ≤ |val x|) (hxa : |val x| < 20) :
    Fin64 (a64Sgn (tqTabF T x 0#64) x + tqLF T x) ∧
      |val (a64Sgn (tqTabF T x 0#64) x + tqLF T x) - Real.tanh (val x)| ≤ ulp (Real.tanh (val x)) := by
  obtain ⟨fT, fl, t1, l1, hV⟩ : Fin64 (a64Sgn (tqTabF T x 0#64) x) ∧ Fin64 (tqLF T x) ∧
      |val (a64Sgn (tqTabF T x 0#64) x)| ≤ 1 ∧ |val (tqLF T x)| ≤ 34 / 1000 ∧
      |val (a64Sgn (tqTabF T x 0#64) x) + val (tqLF T x) - Real.tanh (val x)| ≤
        |Real.tanh (val x)| / 2 ^ 54 := by
    have e1 := abs_sub_abs_le_abs_sub (val (a64Sgn (tqTabF T x 0#64) x)) (Real.tanh (val x))
    have e2 := abs_sub (val (a64Sgn (tqTabF T x 0#64) x) + val (tqLF T x) - Real.tanh (val x))
      (val (tqLF T x))
    rw [show val (a64Sgn (tqTabF T x 0#64) x) + val (tqLF T x) - Real.tanh (val x) -
      val (tqLF T x) = val (a64Sgn (tqTabF T x 0#64) x) - Real.tanh (val x) by ring] at e2
    rcases lt_or_ge |val x| 4 with h | h
    · obtain ⟨fT, fl, t0, t1, l1, hV, l2⟩ := tqV hT hx hxl h
      refine ⟨fT, fl, t1, l1, ?_⟩
      norm_num at hV ⊢; linarith only [e1, e2, hV, l2, t0]
    · obtain ⟨fT, fl, t0, t1, l1, hV⟩ := tqVB hT hTB hx h hxa
      refine ⟨fT, fl, t1, l1.trans (by norm_num), ?_⟩
      norm_num at hV l1 ⊢; linarith only [e1, e2, hV, l1, t0]
  exact add_faithful_big fT fl ((abs_add_le _ _).trans ((add_le_add t1 l1).trans
    (le_trans (b := (2 : ℝ) ^ (5 : ℤ)) (by norm_num)
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num))))) hV

/-- **`tanh_p0` is faithful**, given a faithful slow path. -/
theorem tanhP0QFn_spec {T : List (BitVec 64)} (hT : tqTabOK T = true) (hTB : tqTabBOK T = true) {slow : Fn1D}
    (hS : TanhSpec64 slow.run 0) (slowName name : String) :
    TanhSpec64 (tanhP0QFn T slow slowName name).run 0 := by
  rw [funext (tanhP0QFn_run T slow slowName name)]
  obtain ⟨hcr, hinf, hninf, hnan, h0⟩ := hS
  obtain ⟨wL, wH⟩ := wordAbs_tqW
  have hslow : ∀ x : Binary64, (Fin64 x → |val x| < 1 / 16 ∨ 20 ≤ |val x|) →
      tanhP0QF T slow.run x = slow.run x :=
    fun x hx => quickShell_out (by decide) (by decide) (by decide) wL wH _ _ hx
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h => ?_⟩
  · unfold tanhP0QF
    rcases quickShell_ge (lo := wQuickLoT) (by decide) (by decide) (by decide) wL wH
      (fun x => a64Sgn (tqTabF T x 0#64) x + tqLF T x) slow.run x with ⟨-, hxl, hxa, he⟩ | he
    · rw [he, zpow_zero, one_mul]; exact tanhWide_faithful hT hTB hx hxl hxa
    · rw [he]; exact hcr x hx
  · rw [hslow inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hf => absurd hf (by decide))]; exact hninf
  · rw [hslow x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [hslow x (fun _ => .inl (by rw [h, abs_zero]; norm_num))]; exact h0 x hx h

end Mathri.Sinh
