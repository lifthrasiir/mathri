/-
**`hypot_in` encloses `√(x² + y²)` strictly** (`Mathri.F64.EnclX`) on every pair of finite inputs
whose `√(x² + y²)` is no binary64, from its promise (`HypotSpec64In`, an enclosure): such a value is
at least the larger of `|x|` and `|y|`, one of which is a nonzero binary64, so at least `2^-1074`.

The promise leaves out the pairs whose `√(x² + y²)` is a binary64, where it does not state
`[v, v]`.
-/
module

public import Mathri.Hypot.Spec
public import Mathri.F64.Directed
import Mathri.F64.EndsX

@[expose] public section

namespace Mathri.Hypot

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `√(vx² + vy²)` is no binary64: where `hypot` is inexact. -/
def Inexact64 (vx vy : ℝ) : Prop := ∀ z : Binary64, Fin64 z → val z ≠ norm vx vy

/-- **`hypot_in` encloses `√(x² + y²)` strictly** wherever it is no binary64. -/
theorem hypot_strict {f : Binary64 → Binary64 → Binary64 × Binary64} (h : HypotSpec64In f)
    (x y : Binary64) (hx : Fin64 x) (hy : Fin64 y)
    (hd : Inexact64 (val x) (val y)) :
    EnclX (f x y).1 (f x y).2 (norm (val x) (val y)) := by
  refine enclX_of_ne (h.1 x y hx hy) hd ?_
  rw [norm, abs_of_nonneg (Real.sqrt_nonneg _)]
  by_cases h0 : val x = 0
  · have hy0 : val y ≠ 0 := fun hy0 => hd x hx (by rw [norm, h0, hy0]; simp)
    refine (abs_ge_of_grid (onGrid_val hy) hy0).trans ?_
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith only)
  · refine (abs_ge_of_grid (onGrid_val hx) h0).trans ?_
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith only)

end Mathri.Hypot
