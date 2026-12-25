/-
`sin` and `cos` away from their zeros on the binary64 values: `|cos y| ≥ 2^-61` on all of them, and
`|sin y| ≥ 2^-61` or `≥ |y|/2` on the nonzero ones.
-/
module

public import Mathri.F64.Ops
import Mathri.Cos.F64.Lower

@[expose] public section

namespace Mathri.Complex

open FloatLib.Floats
open Mathri.F64 (Fin64 val)

private theorem val_lt {y : Binary64} (hy : Fin64 y) : |val y| < 2 ^ (1024 : ℤ) :=
  (Formats.BinaryInterchange.Model.abs_toReal_le_posMaxFinite_of_isFinite _ hy).trans_lt
    (lt_of_eq_of_lt F64.posMax_eq (by
      rw [show (2 : ℝ) ^ (1024 : ℤ) = 2 ^ (53 : ℤ) * 2 ^ (971 : ℤ) by
        rw [← zpow_add₀ (by norm_num)]; norm_num]
      exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)))

theorem cos_lower {y : Binary64} (hy : Fin64 y) : 1 / 2 ^ 61 ≤ |Real.cos (val y)| :=
  Cos.d1_cos_lower (F64.onGrid_val hy) (val_lt hy)

theorem sin_lower {y : Binary64} (hy : Fin64 y) :
    1 / 2 ^ 61 ≤ |Real.sin (val y)| ∨ |val y| / 2 ≤ |Real.sin (val y)| ∧ |val y| < 1 / 2 ^ 26 := by
  rcases le_or_gt (1 / 2 ^ 26) |val y| with h | h
  · exact .inl (Sin.d1_sin_lower (F64.onGrid_val hy) h (val_lt hy))
  · right
    refine ⟨?_, h⟩
    rcases eq_or_ne (val y) 0 with h0 | h0
    · rw [h0]; simp
    have hp := abs_pos.2 h0
    have h1 := Real.sin_gt_sub_cube (x := |val y|) hp
    have h2 : |Real.sin (val y)| = |Real.sin (|val y|)| := by
      rcases abs_choice (val y) with e | e <;> rw [e]
      rw [Real.sin_neg, abs_neg]
    rw [h2]
    refine le_trans ?_ (le_abs_self _)
    have h3 : |val y| ^ 3 ≤ |val y| * 1 := by
      rw [pow_succ']
      refine mul_le_mul_of_nonneg_left ?_ hp.le
      exact pow_le_one₀ hp.le (h.le.trans (by norm_num))
    linarith only [h1, h3, hp]

theorem sin_ne_zero {y : Binary64} (hy : Fin64 y) (h0 : val y ≠ 0) : Real.sin (val y) ≠ 0 := by
  have hp := abs_pos.2 h0
  rcases sin_lower hy with h | ⟨h, -⟩ <;> refine abs_pos.1 (lt_of_lt_of_le ?_ h)
  · positivity
  · linarith only [hp]

theorem cos_ne_zero {y : Binary64} (hy : Fin64 y) : Real.cos (val y) ≠ 0 :=
  abs_pos.1 (lt_of_lt_of_le (by positivity) (cos_lower hy))

end Mathri.Complex
