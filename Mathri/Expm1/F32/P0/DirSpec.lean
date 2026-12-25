/-
A program correctly rounded in a mode `m` (`Expm1Spec32RM m`, as `mathri_expm1f_cr` is in every
mode) keeps the promise of `mathri_expm1f_p0` in `m` with `+∞` for `MAX` (`Mathri.Exp2.e2FnGM`):
`e1FnGM_spec`. Below `128·log 2`, `e^x - 1` is between `-1` and `2^128·(1 - 2^-21)`, so its rounding
in any direction is finite, not `MAX`, and within one ulp (`Mathri.Exp2.m1Dir_main`); from there up
a rounding toward zero or down is `MAX`, not the family's `+∞`.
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

/-- **The program with `+∞` for `MAX`** (`e2FnGM`) keeps `p0`'s promise in every mode. -/
theorem e1FnGM_spec {f : Fn1} (h : ∀ m : Mode, Expm1Spec32RM m (f.runM m)) (name : String)
    (m : Mode) : Expm1Spec32 ((e2FnGM f name).runM m) 0 := by
  obtain ⟨hr, hnan, hinf, hninf, hz⟩ := h m
  have hM : (2 : ℝ) ^ 128 * (1 - 1 / 2 ^ 21) ≤ F32.maxR := by
    rw [F32.maxR, F32.posMax_eq]; norm_num
  refine ⟨fun x hx hlt => ?_, fun x hx hge => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · have h1 := ef_hi_of hlt
    rw [wHiE_spec.2] at h1
    have h2 := exp_le_top hx h1
    have h3 := Real.exp_pos (F32.val x)
    have hb : |Real.exp (F32.val x) - 1| ≤ 2 ^ 128 * (1 - 1 / 2 ^ 21) := by
      norm_num at h2 ⊢
      exact abs_le.2 ⟨by linarith only [h3], by linarith only [h2]⟩
    have e : (e2FnGM f name).runM m x = f.runM m x := by
      by_cases h0 : F32.val x = 0
      · rw [e2FnGM_zero (hz x hx h0) h0, hz x hx h0]
      · exact e2FnGM_main (hr x hx h0) hb
    rw [e, zpow_zero, one_mul]
    exact m1Dir_main (g := fun v => Real.exp v - 1) hx (hr x hx) (hz x hx) (by simp) (hb.trans hM)
  · have h1 := ef_hi' hx hge
    rw [wHiE_spec.2] at h1
    refine e2FnGM_top (hr x hx (fun h0 => by rw [h0] at h1; norm_num at h1)) (le_trans ?_ (expm1_ge_top h1))
    rw [F32.maxR, F32.posMax_eq]; norm_num
  · rw [e2FnGM_nan (hnan x hx)]; exact hnan x hx
  · exact e2FnGM_of_ne hinf (by decide +kernel)
  · exact e2FnGM_of_ne hninf (by decide +kernel)
  · exact e2FnGM_zero (hz x hx h0) h0

end Mathri.Expm1
