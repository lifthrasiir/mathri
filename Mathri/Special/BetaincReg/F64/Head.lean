/-
The head of a kernel's result (`Hb`): 0, or far from the least numbers and from an overflow, so that another number scaled like it keeps its digits.
-/
module

public import Mathri.Special.BetaincReg.F64.DW
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

set_option exponentiation.threshold 2000

open Mathri.F64 Mathri.Special.F64 FloatLib.Floats

/-- 0 and not scaled, or within `2^±900`; `K` is the exponent of the scale. -/
def Hb (K : ℤ) (v : ℝ) : Prop := |v| ≤ 2 ^ 900 ∧ (v = 0 ∧ K = 0 ∨ 1 / 2 ^ 900 ≤ |v|)

theorem hb_zero {v : ℝ} (h : v = 0) : Hb 0 v := ⟨by rw [h, abs_zero]; positivity, .inl ⟨h, rfl⟩⟩

/-- The head of a pair of moderate size. -/
theorem Da.hb {E X : ℝ} {p : Pair} (h : Da E p X) (hE : E ≤ 1 / 2 * |X|) (h0 : 1 / 2 ^ 890 ≤ |X|) (h1 : |X| ≤ 2 ^ 300) (K : ℤ) : Hb K (val p.1) := by
  have a1 := abs_sub_abs_le_abs_sub (val p.1) (-val p.2)
  rw [abs_neg, sub_neg_eq_add] at a1
  have a2 := abs_sub_abs_le_abs_sub (val p.1 + val p.2) X
  have a3 := abs_sub_abs_le_abs_sub X (val p.1 + val p.2)
  rw [abs_sub_comm] at a3
  have a4 := abs_add_le (val p.1) (val p.2)
  have e := h.err
  have s := h.sh
  have n := abs_nonneg (val p.1)
  refine ⟨?_, .inr ?_⟩
  · linarith only [a1, a2, e, s, h1, hE, n, (by norm_num : ((2 : ℝ) ^ 300 + 1) * 4 ≤ 2 ^ 900)]
  · linarith only [a3, a4, e, s, h0, hE, n, (by norm_num : (4 : ℝ) * (1 / 2 ^ 900) ≤ 1 / 2 ^ 890)]

end Mathri.Special.BetaincReg.F64
