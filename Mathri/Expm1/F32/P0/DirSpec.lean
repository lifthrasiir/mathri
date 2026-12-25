/-
A program correctly rounded in a mode `m` (`Expm1Spec32RM m`, as `mathri_expm1f_cr` is in every
mode) keeps the promise of `mathri_expm1f_p0` in `m` with `+∞` from `128·log 2` up
(`Mathri.Exp2.e2FnGM`, `|x| < 88` the hot path): `e1FnGM_spec`. Below that threshold `e^x - 1` is
between `-1` and `MAX`, so its rounding in any direction is finite and within one ulp
(`Mathri.Exp2.m1Dir_main`); from it up a rounding toward zero or down would be `MAX`, not the
family's `+∞`.
-/
module

public import Mathri.Exp.F32.Fn
public import Mathri.Exp2.F32.AnyMode.CREnds
public import Mathri.Expm1.Spec
import Mathri.Exp.F32.Spec
import Mathri.Expm1.F32.Bounds
import Mathri.F32.Cmp
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.Exp2 Mathri.Exp FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (inf32 ninf32)

private theorem inf_not_fin : ¬ F32.Fin32 inf32 := by unfold inf32; decide +kernel

private theorem ninf_not_fin : ¬ F32.Fin32 ninf32 := by unfold ninf32; decide +kernel

/-- **The program in the shell**, `e2FnGM` with `|x| < 88` as the test of the hot path, keeps `p0`'s
promise in every mode. -/
theorem e1FnGM_spec {f : Fn1} (h : ∀ m : Mode, Expm1Spec32RM m (f.runM m)) (fname name : String)
    (m : Mode) : Expm1Spec32 ((e2FnGM 0x42b00000 wHiE32 f fname name).runM m) 0 := by
  obtain ⟨hHf, hHv⟩ := wHiE_spec
  have hE := e2FnGM_eq (fw := 0x42b00000) (hi := wHiE32) (f := f) (fname := fname) (name := name) m
    (by norm_num) (by norm_num) hHf (fun x _ ha => by
      have h88 : F32.wordAbs32 0x42b00000 = 88 := by norm_num [F32.wordAbs32]
      have := (abs_lt.1 (ha.trans_eq h88)).2
      rw [hHv]; norm_num; linarith only [this])
  obtain ⟨hr, hnan, hinf, hninf, hz⟩ := h m
  unfold Expm1Spec32 Expm1Ends32
  simp only [hE]
  refine ⟨fun x hx hlt => ?_, fun x hx hge => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · have h1 := ef_hi_of hlt
    rw [ite_eq_right (fun hc => absurd hc.2 (not_le.2 h1)), zpow_zero, one_mul]
    refine m1Dir_main (g := fun v => Real.exp v - 1) hx (hr x hx) (hz x hx) (by simp) ?_
    rw [hHv] at h1
    have h2 := exp_le_top hx h1
    have h3 := Real.exp_pos (F32.val x)
    have h4 : (1 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
    have hM : (2 : ℝ) ^ 128 * (1 - 1 / 2 ^ 20) ≤ F32.maxR := by
      rw [F32.maxR, F32.posMax_eq]; norm_num
    exact abs_le.2 ⟨by linarith only [h3, h4], by linarith only [h2, hM]⟩
  · exact ite_eq_left ⟨hx, ef_hi' hx hge⟩
  · have hf : ¬ F32.Fin32 x := fun hf => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hf)
    rw [ite_eq_right (fun hc => hf hc.1)]; exact hnan x hx
  · rw [ite_eq_right (fun hc => inf_not_fin hc.1)]; exact hinf
  · rw [ite_eq_right (fun hc => ninf_not_fin hc.1)]; exact hninf
  · rw [ite_eq_right (fun hc => by have := hc.2; rw [h0, hHv] at this; norm_num at this)]
    exact hz x hx h0

end Mathri.Expm1
