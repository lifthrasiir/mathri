/-
Bounds on `e^x` shared by the binary32 `expm1` programs: below the overflow threshold
`0x1.62e43p6` (the word `0x42b17218`), `e^x ≤ 2^128·(1 - 2^-20)` (`exp_le_top`).
-/
module

public import Mathri.F32.Ops
import Mathri.Exp.F32.Spec
import Mathri.Exp2.F32.Spec
import Mathri.Real.Exp
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Expm1

open Mathri.Exp Mathri.Exp2 FloatLib.Floats

/-- Below `0x1.62e43p6`, `e^x ≤ 2^128·(1 - 2^-20)`. -/
theorem exp_le_top {x : Binary32} (hx : F32.Fin32 x) (h : F32.val x < 11629080 / 2 ^ 17) :
    Real.exp (F32.val x) ≤ 2 ^ 128 * (1 - 1 / 2 ^ 20) := by
  have hX := ef_hi hx (by rw [wHiE_spec.2]; exact h)
  rw [Mathri.Real.exp_eq_two_rpow]
  calc (2 : ℝ) ^ (F32.val x / Real.log 2) ≤ 2 ^ ((128 : ℝ) + -(1 / 2 ^ 17)) :=
        Mathri.Real.two_rpow_le (by linarith only [hX])
    _ = 2 ^ (128 : ℝ) * 2 ^ (-(1 / 2 ^ 17 : ℝ)) := Mathri.Real.two_rpow_add _ _
    _ ≤ 2 ^ (128 : ℝ) * (1 - 1 / 2 ^ 20) :=
        mul_le_mul_of_nonneg_left two_rpow_m17 (by positivity)
    _ = 2 ^ 128 * (1 - 1 / 2 ^ 20) := by
        rw [show (128 : ℝ) = ((128 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- From `0x1.62e43p6` up, `e^x - 1 ≥ 2^128`. -/
theorem expm1_ge_top {X : ℝ} (h : 11629080 / 2 ^ 17 ≤ X) : 2 ^ 128 ≤ Real.exp X - 1 := by
  have hl := Real.log_two_lt_d9
  have hd : 1 / 2 ^ 30 ≤ X - 128 * Real.log 2 := by norm_num at hl ⊢; linarith only [hl, h]
  have e : Real.exp X = 2 ^ 128 * Real.exp (X - 128 * Real.log 2) := by
    have e2 : Real.exp (128 * Real.log 2) = 2 ^ 128 := by
      rw [← Real.log_rpow (by norm_num), Real.exp_log (by positivity)]; norm_num
    rw [Real.exp_sub, e2]
    field_simp
  have h1 := Real.add_one_le_exp (X - 128 * Real.log 2)
  have h2 : (2 : ℝ) ^ 128 * (1 + 1 / 2 ^ 30) ≤ 2 ^ 128 * Real.exp (X - 128 * Real.log 2) :=
    mul_le_mul_of_nonneg_left (by linarith only [h1, hd]) (by norm_num)
  rw [e]
  norm_num at h2 ⊢
  linarith only [h2]

end Mathri.Expm1
