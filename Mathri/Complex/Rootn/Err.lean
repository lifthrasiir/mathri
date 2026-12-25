/-
The relative error of an approximation of an approximation, for the complex `n`-th roots.
-/
module

public import Mathri.Complex.Err

@[expose] public section

namespace Mathri.Complex.Rootn

open FloatLib.Floats
open Mathri.F64 (val)

/-- Relative errors one after the other. -/
theorem rel_trans {w : Binary64} {a v j k l : ℝ} (h : Rel w a j) (h' : |a - v| ≤ k * |v|)
    (hj : 0 ≤ j) (hl : j + k + j * k ≤ l) : Rel w v l := by
  refine ⟨h.1, ?_⟩
  have h1 := abs_sub_le (val w) a v
  have h2 := abs_sub_abs_le_abs_sub a v
  have h3 := mul_le_mul_of_nonneg_left (show |a| ≤ (1 + k) * |v| by linarith only [h2, h']) hj
  have h4 := mul_le_mul_of_nonneg_right hl (abs_nonneg v)
  linarith only [h1, h3, h4, h.2, h']

end Mathri.Complex.Rootn
