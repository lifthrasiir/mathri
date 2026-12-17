/-
Round-to-nearest: a function that rounds `log10(1 + x)` in `.nearest` on its domain
(`Log10p1Spec32RM .nearest`) keeps the family's promise `.cr` (`Log10p1Spec32CR`): the values stay
below `2^127` in magnitude (`l10p1_le`), so their roundings are finite, and the zeros keep `x`.
-/
module

public import Mathri.Log10p1.Spec
import Mathri.Log10p1.F32.CR.Spec
import Mathri.F32.Grid
import Mathri.F32.Cmp

@[expose] public section

namespace Mathri.Log10p1

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- A rounding in `.nearest` of a `v` with `|v| ≤ 2^127` is finite. -/
private theorem l1_rn {v : ℝ} {y : Binary32} (hr : F32.IsRound .nearest v y) (hv : |v| ≤ 2 ^ 127) :
    F32.Fin32 y ∧ F32.val y = Model.roundAt F32.fmt v .nearest := by
  obtain ⟨h1, h2⟩ := abs_le.1 hv
  have gB : Model.roundAt F32.fmt ((2 : ℝ) ^ 127) .nearest = 2 ^ 127 :=
    Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨1, 127, by norm_num, by norm_num, by norm_num⟩) _
  have gmB : Model.roundAt F32.fmt (-(2 : ℝ) ^ 127) .nearest = -2 ^ 127 :=
    Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨-1, 127, by norm_num, by norm_num, by norm_num⟩) _
  have u := gB ▸ Model.roundAt_mono F32.fmt h2 .nearest
  have l := gmB ▸ Model.roundAt_mono F32.fmt h1 .nearest
  have hM : (2 : ℝ) ^ 127 ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  unfold F32.IsRound at hr
  rw [ite_eq_left (abs_le.2 ⟨by linarith only [l, hM], by linarith only [u, hM]⟩)] at hr
  exact ⟨hr.1, hr.2.1⟩

private theorem g0 : Model.roundAt F32.fmt (0 : ℝ) .nearest = 0 :=
  Model.roundAt_of_genericFormat F32.fmt
    ((F32.onGrid_iff _).2 ⟨0, 0, by norm_num, by norm_num, by norm_num⟩) _

/-- **log10p1**, round-to-nearest. -/
theorem log10p1Spec32CR_of_RM {f : Binary32 → Binary32} (h : Log10p1Spec32RM .nearest f) :
    Log10p1Spec32CR f := by
  obtain ⟨hr, hends⟩ := h
  refine ⟨fun x hx h1 => ?_, hends⟩
  by_cases h0 : F32.val x = 0
  · rw [hends.2.2.2 x hx h0, h0]
    unfold l10p1
    rw [add_zero, Real.logb_one]
    exact ⟨hx, g0.symm⟩
  · exact l1_rn (hr x hx h1 h0) (l10p1_le hx h1)

end Mathri.Log10p1
