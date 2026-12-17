/-
Round-to-nearest: a binary32 function that rounds `e^x - 1` in `.nearest` on every finite `x ≠ 0`
(`Expm1Spec32RM .nearest`) keeps the promise `.cr` (`Expm1Spec32CR`): below `128·log 2`,
`-1 < e^x - 1 ≤ 2^128·(1 - 2^-20)`, so its rounding is finite; from `128·log 2` up, the binary32
`x` lies above `0x1.62e43p6`, where `e^x - 1 ≥ 2^128` and the rounding overflows to `+∞`.
-/
module

public import Mathri.Expm1.Spec
import Mathri.Expm1.F32.Bounds
import Mathri.Sinh.F32.CR.CellPoly.Nearest
import Mathri.Exp.F32.Spec
import Mathri.F32.Grid

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.Exp FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

private theorem g0 : Model.roundAt F32.fmt (0 : ℝ) .nearest = 0 :=
  Model.roundAt_of_genericFormat F32.fmt
    ((F32.onGrid_iff _).2 ⟨0, 0, by norm_num, by norm_num, by norm_num⟩) _

/-- **Round-to-nearest keeps `.cr`.** -/
theorem expm1Spec32CR_of_RM {f : Binary32 → Binary32} (h : Expm1Spec32RM .nearest f) :
    Expm1Spec32CR f := by
  obtain ⟨hr, hnan, hi, hn, hz⟩ := h
  refine ⟨fun x hx hlt => ?_, ⟨fun x hx hge => ?_, hnan, hi, hn, hz⟩⟩
  · by_cases h0 : F32.val x = 0
    · rw [hz x hx h0, h0, Real.exp_zero, sub_self]
      exact ⟨hx, g0.symm⟩
    · refine Mathri.Sinh.hcp_rn (hr x hx h0) ?_
      have hl := Real.log_two_lt_d9
      have hH : F32.val x < 11629080 / 2 ^ 17 := by norm_num at hl ⊢; linarith only [hl, hlt]
      have := exp_le_top hx hH
      have he := Real.exp_pos (F32.val x)
      rw [abs_le]; constructor <;> norm_num at this ⊢ <;> linarith only [this, he]
  · have h' := ef_hi' hx hge
    rw [wHiE_spec.2] at h'
    have hX0 : F32.val x ≠ 0 := by intro h0; rw [h0] at h'; norm_num at h'
    exact Mathri.Sinh.hcp_rn_ovf (hr x hx hX0) (expm1_ge_top h')

end Mathri.Expm1
