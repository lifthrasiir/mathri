/-
Round-to-nearest: a function that rounds `log(1 + x)` in `.nearest` (`Log1pSpec32RM .nearest`)
keeps the family's promise `.cr` (`Log1pSpec32CR`): `|log(1 + x)| ≤ 2^25`, so the rounding is
finite, and `±0` keep `x`. `cp_rn` and `g0` are copies of the private lemmas of
`Mathri.Asinh.F32.CR.CellPoly.Nearest`.
-/
module

public import Mathri.Log1p.F32.CR.Spec
import Mathri.F32.Grid
import Mathri.F32.Cmp

@[expose] public section

namespace Mathri.Log1p

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- A rounding in `.nearest` of a `v` with `|v| ≤ 2^127` is finite. -/
private theorem cp_rn {v : ℝ} {y : Binary32} (hr : F32.IsRound .nearest v y) (hv : |v| ≤ 2 ^ 127) :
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

/-- **`log1p`, round-to-nearest.** -/
theorem log1pSpec32CR_of_RM {f : Binary32 → Binary32} (h : Log1pSpec32RM .nearest f) :
    Log1pSpec32CR f := by
  obtain ⟨hr, hends⟩ := h
  refine ⟨fun x hx h1 => ?_, hends⟩
  by_cases h0 : F32.val x = 0
  · rw [hends.2.2.2 x hx h0, h0, add_zero, Real.log_one]
    exact ⟨hx, g0.symm⟩
  · exact cp_rn (hr x hx h1 h0) ((lp_abs_le hx h1).trans (by norm_num))

end Mathri.Log1p
