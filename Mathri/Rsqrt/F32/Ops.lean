/-
Binary32 division in round-to-nearest, as `Mathri.F32.mul_val` for the product (`div_val`), and
the range of a finite positive `x` and of its square root (`val_range`).
-/
module

public import Mathri.F32.Ops
public import Mathri.Rsqrt.Spec
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.DivisionSemantics
import Mathri.Cbrt.F32.Dec

@[expose] public section

namespace Mathri.Rsqrt.F32

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- A quotient of finite values by a nonzero one, within the finite range, is finite and the
rounding of the exact quotient. -/
theorem div_val {a b : Binary32} (ha : Fin32 a) (hb : Fin32 b) (hb0 : val b ≠ 0)
    (hr : |val a / val b| ≤ 2 ^ (127 : ℤ)) :
    Fin32 (a / b) ∧ val (a / b) = Model.roundAt fmt (val a / val b) := by
  unfold Fin32 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal at *
  rw [ExecFloat.Binary.toModel_hDiv]
  have hz : Model.isZero (ExecFloat.Binary.toModel b) = false := by
    cases h : Model.isZero (ExecFloat.Binary.toModel b)
    · rfl
    · exact absurd (Model.toReal_eq_zero_of_isZero _ h) hb0
  exact ⟨Model.isFinite_div_of_abs_div_le_posMaxFinite _ _ fmt_ieee ha hb hz
      (hr.trans big_le_posMax),
    Model.toReal_div_eq_roundAt_of_abs_div_le_posMaxFinite _ _ fmt_ieee ha hb hz
      (hr.trans big_le_posMax)⟩

/-- A finite `x > 0`: `2^-149 ≤ x < 2^128`. -/
theorem val_range {x : Binary32} (hx : Fin32 x) (hpos : 0 < val x) :
    (1 : ℝ) / 2 ^ 149 ≤ val x ∧ val x < 2 ^ 128 := by
  have h1 := Mathri.Cbrt.F32.abs_ge_149 hx hpos.ne'
  have h2 := abs_val_lt x hx
  rw [abs_of_pos hpos] at h1 h2
  constructor
  · norm_num at h1 ⊢; linarith only [h1]
  · norm_num at h2 ⊢; exact h2

end Mathri.Rsqrt.F32
