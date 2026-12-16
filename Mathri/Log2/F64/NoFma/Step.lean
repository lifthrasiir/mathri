/-
One step of the FMA-free binary64 `log2_pN` and `log_pN` kernels (`Mathri.Log2.F64.P26.NoFma.Fn`,
`Mathri.Log2.F64.P3.NoFma.Fn`): a product rounded before its sum (`mul_add_two`).
-/
module

public import Mathri.Log2.F64.P1.Kernel

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- A product rounded before its sum, both below `B ≤ 1500`: within `2u·|a·b| + u·|a·b + c| + 3η`
of `a·b + c`. -/
theorem mul_add_two {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c) {B : ℝ}
    (hB : |val a * val b| ≤ B) (hB' : |val a * val b + val c| ≤ B) (hB1 : B ≤ 1500) :
    Fin64 (a * b + c) ∧
      |val (a * b + c) - (val a * val b + val c)| ≤
        2 / 2 ^ 53 * |val a * val b| + 1 / 2 ^ 53 * |val a * val b + val c| + 3 / 2 ^ 1075 := by
  obtain ⟨fm, em, -⟩ := mul_step fa fb hB (by linarith only [hB1])
  have h0 := abs_nonneg (val a * val b)
  have h1 : |val (a * b) + val c| ≤ |val a * val b + val c| + |val (a * b) - val a * val b| := by
    have := abs_add_le (val a * val b + val c) (val (a * b) - val a * val b)
    rwa [show val a * val b + val c + (val (a * b) - val a * val b) = val (a * b) + val c by ring]
      at this
  have f := add_fin fm fc (big4096 (by linarith only [h1, em, hB, hB', hB1, h0]))
  have es := rn64 (val (a * b) + val c)
  rw [← add_val f] at es
  refine ⟨f, ?_⟩
  have e : val (a * b + c) - (val a * val b + val c) =
      (val (a * b + c) - (val (a * b) + val c)) + (val (a * b) - val a * val b) := by ring
  rw [e]
  have h2 := abs_add_le (val (a * b + c) - (val (a * b) + val c)) (val (a * b) - val a * val b)
  have h3 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
  linarith only [es, em, h2, h3, h0]

/-- A sum below `B ≤ 2000`: finite, one rounding. -/
theorem add_step64 {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) {B : ℝ}
    (hB : |val a + val b| ≤ B) (hB1 : B ≤ 2000) :
    Fin64 (a + b) ∧ |val (a + b) - (val a + val b)| ≤ 1 / 2 ^ 53 * |val a + val b| + 1 / 2 ^ 1075 := by
  have f := add_fin fa fb (big4096 (hB.trans (by linarith only [hB1])))
  have e := rn64 (val a + val b)
  rw [← add_val f] at e
  exact ⟨f, e⟩

end Mathri.Log2
