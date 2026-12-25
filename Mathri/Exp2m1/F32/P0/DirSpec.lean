/-
A program correctly rounded in a mode `m` (`Exp2m1Spec32RM m`, as `mathri_exp2m1f_cr` is in every
mode) keeps the promise of `mathri_exp2m1f_p0` in `m` with `+∞` for `MAX` (`Mathri.Exp2.e2FnGM`):
`e2m1FnGM_spec`. Below `128`, `2^x - 1` is between `-1` and `2^128·(1 - 2^-21)`, so its rounding in
any direction is finite, not `MAX`, and within one ulp (`Mathri.Exp2.m1Dir_main`); from there up a
rounding toward zero or down is `MAX`, not the family's `+∞`.
`e2m1DirTop_spec` says it of a program that returns the `+∞` itself.
-/
module

public import Mathri.Exp2m1.F32.CR.Spec
public import Mathri.Exp2.F32.AnyMode.CREnds
import Mathri.Exp2.F32.Spec
import Mathri.Exp2m1.F32.Shell
import Mathri.Expm1.F32.Word
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.IR Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (inf32 ninf32 zero32)

private theorem two_rpow_le_top {X : ℝ} (h : X ≤ 128 - 1 / 2 ^ 17) :
    (2 : ℝ) ^ X ≤ 2 ^ 128 * (1 - 1 / 2 ^ 20) := by
  calc (2 : ℝ) ^ X ≤ 2 ^ ((128 : ℝ) + -(1 / 2 ^ 17)) := Mathri.Real.two_rpow_le (by linarith only [h])
    _ = 2 ^ (128 : ℝ) * 2 ^ (-(1 / 2 ^ 17 : ℝ)) := Mathri.Real.two_rpow_add _ _
    _ ≤ 2 ^ (128 : ℝ) * (1 - 1 / 2 ^ 20) :=
        mul_le_mul_of_nonneg_left two_rpow_m17 (by positivity)
    _ = 2 ^ 128 * (1 - 1 / 2 ^ 20) := by
        rw [show (128 : ℝ) = ((128 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private theorem zero_val : F32.Fin32 zero32 ∧ F32.val zero32 = 0 := by
  have := Mathri.F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
  exact ⟨this.1, by unfold zero32; rw [this.2]; norm_num⟩
private theorem nzero_val : F32.Fin32 nzero32 ∧ F32.val nzero32 = 0 := by
  have := Mathri.F32.of_decodes (w := 0x80000000) (q := 0) (by decide +kernel)
  exact ⟨this.1, by unfold nzero32; rw [this.2]; norm_num⟩

/-- **The program with `+∞` for `MAX`** (`e2FnGM`) keeps `p0`'s promise in every mode. -/
theorem e2m1FnGM_spec {f : Fn1} (h : ∀ m : Mode, Exp2m1Spec32RM m (f.runM m)) (name : String)
    (m : Mode) : Exp2m1Spec32 ((e2FnGM f name).runM m) 0 := by
  obtain ⟨hr, hnan, hinf, hninf, hz, hnz⟩ := h m
  have hM : (2 : ℝ) ^ 128 * (1 - 1 / 2 ^ 21) ≤ F32.maxR := by
    rw [F32.maxR, F32.posMax_eq]; norm_num
  refine ⟨fun x hx hlt => ?_, fun x hx hge => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · have hzx : F32.val x = 0 → f.runM m x = x := fun h0 => by
      rcases Mathri.Expm1.zero_cases hx h0 with e | e
      · rw [e]; exact hz
      · rw [e]; exact hnz
    have hb : |(2 : ℝ) ^ F32.val x - 1| ≤ 2 ^ 128 * (1 - 1 / 2 ^ 21) := by
      have h1 := two_rpow_le_top (f32_lt_128 hx hlt)
      have h2 := Mathri.Real.two_rpow_pos (F32.val x)
      norm_num at h1 ⊢
      exact abs_le.2 ⟨by linarith only [h2], by linarith only [h1]⟩
    have e : (e2FnGM f name).runM m x = f.runM m x := by
      by_cases h0 : F32.val x = 0
      · rw [e2FnGM_zero (hzx h0) h0, hzx h0]
      · exact e2FnGM_main (hr x hx h0) hb
    rw [e, zpow_zero, one_mul]
    exact m1Dir_main (g := fun v => (2 : ℝ) ^ v - 1) hx (hr x hx) hzx (by norm_num) (hb.trans hM)
  · refine e2FnGM_top (hr x hx (fun h0 => by rw [h0] at hge; norm_num at hge)) ?_
    have h1 : (2 : ℝ) ^ (128 : ℝ) ≤ 2 ^ F32.val x := Mathri.Real.two_rpow_le hge
    rw [show (128 : ℝ) = ((128 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
    rw [F32.maxR, F32.posMax_eq]; norm_num at h1 ⊢; linarith only [h1]
  · rw [e2FnGM_nan (hnan x hx)]; exact hnan x hx
  · exact e2FnGM_of_ne hinf (by decide +kernel)
  · exact e2FnGM_of_ne hninf (by decide +kernel)
  · exact e2FnGM_zero hz zero_val.2
  · exact e2FnGM_zero hnz nzero_val.2

/-- A program that is `f` but for `+∞` past the family's end keeps `p0`'s promise in the mode `m`. -/
theorem e2m1DirTop_spec {f : Fn1} (h : ∀ m : Mode, Exp2m1Spec32RM m (f.runM m)) (m : Mode)
    {g : Binary32 → Binary32} (h1 : ∀ x : Binary32, F32.Fin32 x → 128 ≤ F32.val x → g x = F32.inf32)
    (h2 : ∀ x : Binary32, (F32.Fin32 x → F32.val x < 128) → g x = f.runM m x) : Exp2m1Spec32 g 0 := by
  have hs := e2m1FnGM_spec h "" m
  obtain ⟨-, hnan, hinf, hninf, hz, hnz⟩ := h m
  refine ⟨fun x hx hlt => ?_, h1, fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · have e : (e2FnGM f "").runM m x = f.runM m x := by
      have h3 := (hs.1 x hx hlt).1
      rw [e2FnGM_runM] at h3 ⊢
      split_ifs at h3 ⊢
      · exact absurd h3 (by decide)
      · rfl
    rw [h2 x fun _ => hlt, ← e]; exact hs.1 x hx hlt
  · rw [h2 x fun hf => absurd hf (F32.nan_not_fin hx)]; exact hnan x hx
  · rw [h2 _ fun hf => absurd hf (by decide)]; exact hinf
  · rw [h2 _ fun hf => absurd hf (by decide)]; exact hninf
  · rw [h2 _ fun _ => by rw [zero_val.2]; norm_num]; exact hz
  · rw [h2 _ fun _ => by rw [nzero_val.2]; norm_num]; exact hnz

end Mathri.Exp2m1
