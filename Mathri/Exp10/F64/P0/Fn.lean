/-
The faithful binary64 `exp10` (`p0`) on the kernel of `mathri_exp10_cr`'s first stage
(`Mathri.Exp10.quick10KerIR`), without its rounding test, as `Mathri.Exp.quickEP0Fn`:

    if 2^-54 ≤ |x| < 270:  t, q  with t + t·q within 5.02·2^-63·t of 10^x;  fma(t, q, t)
    else slow(x)

`slow` is a whole faithful `exp10`, called cold: the special inputs, the ends of the range and the
results near and in the subnormal range. No axiom.
-/
module

public import Mathri.Exp10.F64.CR.QuickFn
public import Mathri.Exp10.Spec
public import Mathri.Exp2.F64.CR.QuickTable
import Mathri.Exp10.F64.CR.Quick
import Mathri.Exp10.Real
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Scale
import Mathri.F64.TQ
import Mathri.Real.Exp

@[expose] public section

namespace Mathri.Exp10

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats

/-- The Lean model. -/
def quick10P0F (T : List (BitVec 64)) (slow : Binary64 → Binary64) : Binary64 → Binary64 :=
  quickShellF wQuickLo wQuickHi10
    (fun x => ExecFloat.Binary.fma (quick10TQ T x).1 (quick10TQ T x).2 (quick10TQ T x).1) slow

/-- The program. -/
def quick10P0Fn (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) : Fn1D :=
  ⟨name, quickShellIR wQuickLo wQuickHi10 (quick10KerIR T (.fma64 (v# 4) (v# 0) (v# 4)))
    (slow.cold slowName (v# 0))⟩

theorem quick10P0Fn_run (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String)
    (x : Binary64) : (quick10P0Fn T slow slowName name).run x = quick10P0F T slow.run x := by
  unfold quick10P0Fn quickShellIR quick10KerIR quickTabIR quickQIR quick10P0F quickShellF Fn1D.cold
    Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq]
  rfl

private theorem wordAbs_quick : wordAbs wQuickHi10.toNat = 270 := by
  change wordAbs 0x4070e00000000000 = 270
  unfold wordAbs; norm_num

/-- **The program is faithful**, given a faithful slow path. -/
theorem quick10P0Fn_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true) {slow : Fn1D}
    (hS : Exp10Spec64 slow.run 0) (slowName name : String) :
    Exp10Spec64 (quick10P0Fn T slow slowName name).run 0 := by
  rw [show (quick10P0Fn T slow slowName name).run = quick10P0F T slow.run from
    funext (quick10P0Fn_run T slow slowName name)]
  obtain ⟨hcr, hhi, hlo, hnan, hinf, hninf⟩ := hS
  have hslow : ∀ x : Binary64, (Fin64 x → 270 ≤ |val x|) → quick10P0F T slow.run x = slow.run x :=
    fun x hx => quickShell_slow (by decide) (by decide) (by decide) wordAbs_quick _ _ hx
  obtain ⟨-, hA⟩ := log2_10_mem
  have hA0 : 0 < Real.log 10 / Real.log 2 := div_pos log10_pos Mathri.Real.log2_pos
  refine ⟨fun x hx h1024 => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · unfold quick10P0F
    rcases quickShell_or (lo := wQuickLo) (by decide) (by decide) (by decide) wordAbs_quick
      (fun x => ExecFloat.Binary.fma (quick10TQ T x).1 (quick10TQ T x).2 (quick10TQ T x).1) slow.run x
      with ⟨-, hxa, he⟩ | he
    · rw [he]
      obtain ⟨ft, fq, h1, h2, hq, hV⟩ := quick10TQ_spec hT hx hxa
      rw [zpow_zero, one_mul]
      exact fma_tq_faithful ft fq ((zpow_pos (by norm_num) _).trans_le h1) h2
        (hq.trans (by norm_num)) hV (by norm_num)
    · rw [he]; exact hcr x hx h1024
  · rw [hslow x (fun _ => le_abs.2 (.inl (by
      have := le_mul_log10_iff.1 h
      by_contra hc
      nlinarith only [this, hc, hA, hA0])))]
    exact hhi x hx h
  · rw [hslow x (fun _ => le_abs.2 (.inr (by
      have := mul_log10_le_iff.1 h
      by_contra hc
      nlinarith only [this, hc, hA, hA0])))]
    exact hlo x hx h
  · rw [hslow x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [hslow inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hf => absurd hf (by decide))]; exact hninf

end Mathri.Exp10
