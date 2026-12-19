/-
A program correctly rounded in a mode `m` (`Exp2m1Spec32RM m`, as `mathri_exp2m1f_cr` is in every
mode) keeps the promise of `mathri_exp2m1f_p0` in `m` with `+∞` from `128` up
(`Mathri.Exp2.e2FnGM`, `|x| < 128` the hot path): `e2m1FnGM_spec`. Below `128`, `2^x - 1` is
between `-1` and `MAX`, so its rounding in any direction is finite and within one ulp
(`Mathri.Exp2.m1Dir_main`); from `128` up a rounding toward zero or down would be `MAX`, not the
family's `+∞`.
-/
module

public import Mathri.Exp2m1.F32.CR.Spec
public import Mathri.Exp2.F32.AnyMode.CREnds
import Mathri.Exp2.F32.Spec
import Mathri.Exp2m1.F32.Shell
import Mathri.Expm1.F32.Word
import Mathri.F32.Cmp
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.IR Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (inf32 ninf32 zero32)

private theorem inf_not_fin : ¬ F32.Fin32 inf32 := by unfold inf32; decide +kernel
private theorem ninf_not_fin : ¬ F32.Fin32 ninf32 := by unfold ninf32; decide +kernel
private theorem zero_val : F32.Fin32 zero32 ∧ F32.val zero32 = 0 := by
  have := Mathri.F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
  exact ⟨this.1, by unfold zero32; rw [this.2]; norm_num⟩
private theorem nzero_val : F32.Fin32 nzero32 ∧ F32.val nzero32 = 0 := by
  have := Mathri.F32.of_decodes (w := 0x80000000) (q := 0) (by decide +kernel)
  exact ⟨this.1, by unfold nzero32; rw [this.2]; norm_num⟩

/-- **The program in the shell**, `e2FnGM` with `|x| < 128` as the test of the hot path, keeps
`p0`'s promise in every mode. -/
theorem e2m1FnGM_spec {f : Fn1} (h : ∀ m : Mode, Exp2m1Spec32RM m (f.runM m))
    (fname name : String) (m : Mode) :
    Exp2m1Spec32 ((e2FnGM 0x43000000 wHi f fname name).runM m) 0 := by
  obtain ⟨hHf, hHv⟩ := vHi
  have hE := e2FnGM_eq (fw := 0x43000000) (hi := wHi) (f := f) (fname := fname) (name := name) m
    (by norm_num) (by norm_num) hHf (fun x _ ha => by
      have h128 : F32.wordAbs32 0x43000000 = 128 := by norm_num [F32.wordAbs32]
      rw [hHv]; exact (abs_lt.1 (ha.trans_eq h128)).2)
  obtain ⟨hr, hnan, hinf, hninf, hz, hnz⟩ := h m
  unfold Exp2m1Spec32 Exp2m1SpecEnds32
  simp only [hE, hHv]
  refine ⟨fun x hx hlt => ?_, fun x hx hge => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · rw [ite_eq_right (fun hc => absurd hc.2 (not_le.2 hlt)), zpow_zero, one_mul]
    refine m1Dir_main (g := fun v => (2 : ℝ) ^ v - 1) hx (hr x hx) (fun h0 => ?_) (by norm_num) ?_
    · rcases Mathri.Expm1.zero_cases hx h0 with e | e
      · rw [e]; exact hz
      · rw [e]; exact hnz
    · have h1 := two_rpow_le_maxR (f32_lt_128 hx hlt)
      have h2 := Mathri.Real.two_rpow_pos (F32.val x)
      have h3 : (1 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
      exact abs_le.2 ⟨by linarith only [h2, h3], by linarith only [h1]⟩
  · exact ite_eq_left ⟨hx, hge⟩
  · have hf : ¬ F32.Fin32 x := fun hf => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hf)
    rw [ite_eq_right (fun hc => hf hc.1)]; exact hnan x hx
  · rw [ite_eq_right (fun hc => inf_not_fin hc.1)]; exact hinf
  · rw [ite_eq_right (fun hc => ninf_not_fin hc.1)]; exact hninf
  · rw [ite_eq_right (fun hc => by have := hc.2; rw [zero_val.2] at this; norm_num at this)]
    exact hz
  · rw [ite_eq_right (fun hc => by have := hc.2; rw [nzero_val.2] at this; norm_num at this)]
    exact hnz

/-- The same in round-to-nearest. -/
theorem e2m1FnGM_spec_rn {f : Fn1} (h : ∀ m : Mode, Exp2m1Spec32RM m (f.runM m)) (fname name : String) :
    Exp2m1Spec32 (e2FnGM 0x43000000 wHi f fname name).run 0 := by
  have := e2m1FnGM_spec h fname name .nearest
  rwa [show (e2FnGM 0x43000000 wHi f fname name).runM .nearest = (e2FnGM 0x43000000 wHi f fname name).run from
    funext (Fn1.runM_nearest _)] at this

end Mathri.Exp2m1
