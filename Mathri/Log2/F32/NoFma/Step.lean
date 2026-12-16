/-
Single binary32 operations of the FMA-free `log2f` and `logf` programs (`Mathri.Log2.F32.P1.NoFma`,
`Mathri.Log2.F32.NoFma.PnFn`): a product or a sum below `2000` is finite and rounded once
(`mul_stepN32`, `add_stepN32`); one of value `0` gives `0` (`mul0_32`, `add0_32`).
-/
module

public import Mathri.Log2.F32.P1.Kernel

@[expose] public section

namespace Mathri.Log2

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- A product below `B ≤ 2000`: finite, one rounding. -/
theorem mul_stepN32 {a b : Binary32} (fa : Fin32 a) (fb : Fin32 b) {B : ℝ}
    (hB : |val a * val b| ≤ B) (hB1 : B ≤ 2000) :
    Fin32 (a * b) ∧ |val (a * b) - val a * val b| ≤ 1 / 2 ^ 24 * |val a * val b| + 1 / 2 ^ 150 := by
  have f := mul_fin fa fb (big32 (hB.trans (by linarith only [hB1])))
  have e := mul_err f
  rw [uη32] at e
  exact ⟨f, e⟩

/-- A sum below `B ≤ 2000`: finite, one rounding. -/
theorem add_stepN32 {a b : Binary32} (fa : Fin32 a) (fb : Fin32 b) {B : ℝ}
    (hB : |val a + val b| ≤ B) (hB1 : B ≤ 2000) :
    Fin32 (a + b) ∧ |val (a + b) - (val a + val b)| ≤ 1 / 2 ^ 24 * |val a + val b| + 1 / 2 ^ 150 := by
  have f := add_fin fa fb (big32 (hB.trans (by linarith only [hB1])))
  have e := (ExecFloat.Binary.abs_toReal_add_sub_le f).trans (halfUlp_le _)
  rw [uη32] at e
  exact ⟨f, e⟩

/-- A product of value `0`: `0`. -/
theorem mul0_32 {a b : Binary32} (fa : Fin32 a) (fb : Fin32 b) (h : val a * val b = 0) :
    Fin32 (a * b) ∧ val (a * b) = 0 := by
  have f := mul_fin fa fb (by rw [h, abs_zero]; positivity)
  refine ⟨f, ?_⟩
  rw [mul_val f, h]; exact roundAt_of_onGrid (by simpa using onGrid_of_int 0 0 (by norm_num) (by norm_num))

/-- A sum of value `0`: `0`. -/
theorem add0_32 {a b : Binary32} (fa : Fin32 a) (fb : Fin32 b) (h : val a + val b = 0) :
    Fin32 (a + b) ∧ val (a + b) = 0 := by
  have f := add_fin fa fb (by rw [h, abs_zero]; positivity)
  refine ⟨f, ?_⟩
  rw [add_val f, h]; exact roundAt_of_onGrid (by simpa using onGrid_of_int 0 0 (by norm_num) (by norm_num))

end Mathri.Log2
