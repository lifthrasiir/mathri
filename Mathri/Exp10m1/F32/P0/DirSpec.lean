/-
A program correctly rounded in a mode `m` (`Exp10m1Spec32RM m`, as `mathri_exp10m1f_cr` is in every
mode) keeps the promise of `mathri_exp10m1f_p0` in `m` with `+∞` for `MAX` (`Mathri.Exp2.e2FnGM`):
`x1FnGM_spec`. Below `0x1.344136p5`, `10^x - 1` is between `-1` and `2^128·(1 - 2^-21)`, so its
rounding in any direction is finite, not `MAX`, and within one ulp (`Mathri.Exp2.m1Dir_main`); from
there up a rounding toward zero or down is `MAX`, not the family's `+∞`.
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

/-- **The program with `+∞` for `MAX`** (`e2FnGM`) keeps `p0`'s promise in every mode. -/
theorem x1FnGM_spec {f : Fn1} (h : ∀ m : Mode, Exp10m1Spec32RM m (f.runM m)) (name : String)
    (m : Mode) : Exp10m1Spec32 ((e2FnGM f name).runM m) 0 := by
  obtain ⟨hr, hnan, hinf, hninf, hz⟩ := h m
  have hM : (2 : ℝ) ^ 128 * (1 - 1 / 2 ^ 21) ≤ F32.maxR := by
    rw [F32.maxR, F32.posMax_eq]; norm_num
  refine ⟨fun x hx hlt => ?_, fun x hx hge => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · have h1 : F32.val x < 10100891 / 262144 := by
      by_contra hc; push Not at hc; exact absurd (x1_above hc) (not_le.2 hlt)
    have hb : |e10m1 (F32.val x)| ≤ 2 ^ 128 * (1 - 1 / 2 ^ 21) := by
      have h2 := x1_below hx h1
      have h3 : (0 : ℝ) < (10 : ℝ) ^ F32.val x := Real.rpow_pos_of_pos (by norm_num) _
      unfold e10m1
      norm_num at h2 ⊢
      exact abs_le.2 ⟨by linarith only [h3], by linarith only [h2]⟩
    have e : (e2FnGM f name).runM m x = f.runM m x := by
      by_cases h0 : F32.val x = 0
      · rw [e2FnGM_zero (hz x hx h0) h0, hz x hx h0]
      · exact e2FnGM_main (hr x hx h0) hb
    rw [e, zpow_zero, one_mul]
    exact m1Dir_main (g := e10m1) hx (hr x hx) (hz x hx) (by norm_num [e10m1]) (hb.trans hM)
  · refine e2FnGM_top (hr x hx (fun h0 => by rw [h0] at hge; norm_num [e10m1] at hge)) (le_trans ?_ hge)
    rw [F32.maxR, F32.posMax_eq]; norm_num
  · rw [e2FnGM_nan (hnan x hx)]; exact hnan x hx
  · exact e2FnGM_of_ne hinf (by decide +kernel)
  · exact e2FnGM_of_ne hninf (by decide +kernel)
  · exact e2FnGM_zero (hz x hx h0) h0

/-- The same in round-to-nearest. -/
theorem x1FnGM_spec_rn {f : Fn1} (h : ∀ m : Mode, Exp10m1Spec32RM m (f.runM m)) (name : String) :
    Exp10m1Spec32 (e2FnGM f name).run 0 := by
  have := x1FnGM_spec h name .nearest
  rwa [show (e2FnGM f name).runM .nearest = (e2FnGM f name).run from
    funext (Fn1.runM_nearest _)] at this

end Mathri.Exp10m1
