/-
A program correctly rounded in a mode `m` (`Exp10m1Spec32RM m`, as `mathri_exp10m1f_cr` is in every
mode) keeps the promise of `mathri_exp10m1f_p0` in `m` with `+∞` from `0x1.344136p5` up
(`Mathri.Exp2.e2FnGM`, `|x| < 38` the hot path): `x1FnGM_spec`. Below that threshold `10^x - 1` is
between `-1` and `MAX`, so its rounding in any direction is finite and within one ulp
(`Mathri.Exp2.m1Dir_main`); from it up a rounding toward zero or down would be `MAX`, not the
family's `+∞`.
-/
module

public import Mathri.Exp10m1.Spec
public import Mathri.Exp2.F32.AnyMode.CREnds
import Mathri.Exp10m1.F32.Range
import Mathri.F32.Cmp
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.IR Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (inf32 ninf32)

/-- The overflow threshold of `exp10m1f`, `0x1.344136p5`. -/
def wHiX1 : Nat := 0x421a209b

theorem vHiX1 : F32.Fin32 (ExecFloat.Binary.ofNatBits wHiX1 : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits wHiX1 : Binary32) = 10100891 / 262144 := by
  have := Mathri.F32.of_decodes (w := wHiX1) (q := 10100891 / 262144) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem inf_not_fin : ¬ F32.Fin32 inf32 := by unfold inf32; decide +kernel
private theorem ninf_not_fin : ¬ F32.Fin32 ninf32 := by unfold ninf32; decide +kernel

/-- **The program in the shell**, `e2FnGM` with `|x| < 38` as the test of the hot path, keeps
`p0`'s promise in every mode. -/
theorem x1FnGM_spec {f : Fn1} (h : ∀ m : Mode, Exp10m1Spec32RM m (f.runM m))
    (fname name : String) (m : Mode) :
    Exp10m1Spec32 ((e2FnGM 0x42180000 wHiX1 f fname name).runM m) 0 := by
  obtain ⟨hHf, hHv⟩ := vHiX1
  have hE := e2FnGM_eq (fw := 0x42180000) (hi := wHiX1) (f := f) (fname := fname) (name := name) m
    (by norm_num) (by norm_num) hHf (fun x _ ha => by
      have h38 : F32.wordAbs32 0x42180000 = 38 := by norm_num [F32.wordAbs32]
      rw [hHv]; linarith only [(abs_lt.1 (ha.trans_eq h38)).2])
  obtain ⟨hr, hnan, hinf, hninf, hz⟩ := h m
  unfold Exp10m1Spec32 Exp10m1Ends32
  simp only [hE, hHv]
  have hM : (2 : ℝ) ^ 128 * (1 - 1 / 2 ^ 21) ≤ F32.maxR := by
    rw [F32.maxR, F32.posMax_eq]; norm_num
  refine ⟨fun x hx hlt => ?_, fun x hx hge => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · have h1 : F32.val x < 10100891 / 262144 := by
      by_contra hc; push Not at hc; exact absurd (x1_above hc) (not_le.2 hlt)
    rw [ite_eq_right (fun hc => absurd hc.2 (not_le.2 h1)), zpow_zero, one_mul]
    refine m1Dir_main (g := e10m1) hx (hr x hx) (hz x hx) (by norm_num [e10m1]) ?_
    have h2 := x1_below hx h1
    have h3 : (0 : ℝ) < (10 : ℝ) ^ F32.val x := Real.rpow_pos_of_pos (by norm_num) _
    have h4 : (1 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
    unfold e10m1
    exact abs_le.2 ⟨by linarith only [h3, h4], by linarith only [h2, hM]⟩
  · have h1 : 10100891 / 262144 ≤ F32.val x := by
      by_contra hc; push Not at hc
      have := x1_below hx hc
      unfold e10m1 at hge
      linarith only [this, hge]
    exact ite_eq_left ⟨hx, h1⟩
  · have hf : ¬ F32.Fin32 x := fun hf => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hf)
    rw [ite_eq_right (fun hc => hf hc.1)]; exact hnan x hx
  · rw [ite_eq_right (fun hc => inf_not_fin hc.1)]; exact hinf
  · rw [ite_eq_right (fun hc => ninf_not_fin hc.1)]; exact hninf
  · rw [ite_eq_right (fun hc => by have := hc.2; rw [h0] at this; norm_num at this)]
    exact hz x hx h0

/-- The same in round-to-nearest. -/
theorem x1FnGM_spec_rn {f : Fn1} (h : ∀ m : Mode, Exp10m1Spec32RM m (f.runM m)) (fname name : String) :
    Exp10m1Spec32 (e2FnGM 0x42180000 wHiX1 f fname name).run 0 := by
  have := x1FnGM_spec h fname name .nearest
  rwa [show (e2FnGM 0x42180000 wHiX1 f fname name).runM .nearest = (e2FnGM 0x42180000 wHiX1 f fname name).run from
    funext (Fn1.runM_nearest _)] at this

end Mathri.Exp10m1
