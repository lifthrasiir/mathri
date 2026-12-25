/-
The faithful binary64 `exp` (`p0`) on the kernel of `mathri_exp_cr`'s first stage
(`Mathri.Exp.quickEKerIR`), without its rounding test:

    if 2^-54 ≤ |x| < 620:  t, q  with t + t·q within 3.64·2^-63·t of e^x;  fma(t, q, t)
    else slow(x)

`slow` is a whole faithful `exp`, called cold: the special inputs, the ends of the range and the
results near and in the subnormal range. No axiom.
-/
module

public import Mathri.Exp.F64.CR.QuickFn
public import Mathri.Exp.Spec
public import Mathri.Exp2.F64.CR.QuickTable
import Mathri.Exp.F64.CR.Quick
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Scale
import Mathri.F64.TQ

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats

/-- The Lean model. -/
def quickEP0F (T : List (BitVec 64)) (slow : Binary64 → Binary64) : Binary64 → Binary64 :=
  quickShellF wQuickLo wQuickHiE
    (fun x => ExecFloat.Binary.fma (quickETQ T x).1 (quickETQ T x).2 (quickETQ T x).1) slow

/-- The program. -/
def quickEP0Fn (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) : Fn1D :=
  ⟨name, quickShellIR wQuickLo wQuickHiE (quickEKerIR T (.fma64 (v# 3) (v# 0) (v# 3)))
    (slow.cold slowName (v# 0))⟩

theorem quickEP0Fn_run (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String)
    (x : Binary64) : (quickEP0Fn T slow slowName name).run x = quickEP0F T slow.run x := by
  unfold quickEP0Fn quickShellIR quickEKerIR quickTabIR quickEP0F quickShellF Fn1D.cold Fn1D.run
    Exp.eval
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq]
  rfl

private theorem wordAbs_quickE : wordAbs wQuickHiE.toNat = 620 := by
  change wordAbs 0x4083600000000000 = 620
  unfold wordAbs; norm_num

/-- **The program is faithful**, given a faithful slow path. -/
theorem quickEP0Fn_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true) {slow : Fn1D}
    (hS : ExpSpec64 slow.run 0) (slowName name : String) :
    ExpSpec64 (quickEP0Fn T slow slowName name).run 0 := by
  rw [show (quickEP0Fn T slow slowName name).run = quickEP0F T slow.run from
    funext (quickEP0Fn_run T slow slowName name)]
  obtain ⟨hcr, hhi, hlo, hnan, hinf, hninf⟩ := hS
  have hslow : ∀ x : Binary64, (Fin64 x → 620 ≤ |val x|) → quickEP0F T slow.run x = slow.run x :=
    fun x hx => quickShell_slow (by decide) (by decide) (by decide) wordAbs_quickE _ _ hx
  have hL : 6931 / 10000 < Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  refine ⟨fun x hx h1024 => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · unfold quickEP0F
    rcases quickShell_or (lo := wQuickLo) (by decide) (by decide) (by decide) wordAbs_quickE
      (fun x => ExecFloat.Binary.fma (quickETQ T x).1 (quickETQ T x).2 (quickETQ T x).1) slow.run x with
      ⟨-, hxa, he⟩ | he
    · rw [he]
      obtain ⟨ft, fq, h1, h2, hq, hV⟩ := quickETQ_spec hT hx hxa
      rw [zpow_zero, one_mul]
      exact fma_tq_faithful ft fq ((zpow_pos (by norm_num) _).trans_le h1) h2
        (hq.trans (by norm_num)) hV (by norm_num)
    · rw [he]; exact hcr x hx h1024
  · rw [hslow x (fun _ => le_abs.2 (.inl (by linarith only [h, hL])))]; exact hhi x hx h
  · rw [hslow x (fun _ => le_abs.2 (.inr (by linarith only [h, hL])))]; exact hlo x hx h
  · rw [hslow x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [hslow inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hf => absurd hf (by decide))]; exact hninf

end Mathri.Exp
