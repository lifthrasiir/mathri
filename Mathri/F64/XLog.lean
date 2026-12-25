/-
`x·g(y)` in binary64, `g` a logarithm: the promise shared by `xlogy` (`g = log`) and `xlog1py`
(`g y = log(1 + y)`), with the special inputs.

`g` is defined above `lo` (0, or -1), where it goes to `-∞`, and vanishes at `pt` alone (1, or 0).
`x = ±0` gives `+0` whatever `y` is, but for a NaN: that is what these functions are for. Otherwise
the result is the limit: an infinity, with the sign of `x·g(y)`, for an infinite `x`, for `y = lo` and for
`y = +∞`. A NaN gives NaN, and so do `y` below `lo` and `∞·g(pt)`, for `x ≠ 0`.
-/
module

public import Mathri.F64.Special
public import Mathri.F64.Directed
public import Mathri.F64.Result
public import Mathri.IR

@[expose] public section

namespace Mathri.F64.XLog

open Mathri.F64 FloatLib.Floats

/-- `x > 0`, `+∞` included. -/
def Pos (x : Binary64) : Prop := x = inf64 ∨ (Fin64 x ∧ 0 < val x)

/-- `x < 0`, `-∞` included. -/
def Neg (x : Binary64) : Prop := x = ninf64 ∨ (Fin64 x ∧ val x < 0)

/-- The special inputs. -/
def Ends (lo pt : ℝ) (f : Binary64 → Binary64 → Binary64) : Prop :=
  (∀ x y : Binary64, ExecFloat.Binary.isNaN x = true ∨ ExecFloat.Binary.isNaN y = true →
    ExecFloat.Binary.isNaN (f x y) = true) ∧
  (∀ x y : Binary64, Fin64 x → val x = 0 → ExecFloat.Binary.isNaN y = false → f x y = zero64) ∧
  (∀ x y : Binary64, Pos x ∨ Neg x → y = ninf64 ∨ (Fin64 y ∧ val y < lo) →
    ExecFloat.Binary.isNaN (f x y) = true) ∧
  (∀ x y : Binary64, x = inf64 ∨ x = ninf64 → Fin64 y → val y = pt →
    ExecFloat.Binary.isNaN (f x y) = true) ∧
  (∀ x y : Binary64, (x = inf64 ∨ x = ninf64) ∧ Fin64 y ∧ lo < val y ∨ Fin64 y ∧ val y = lo →
    val y < pt → (Pos x → f x y = ninf64) ∧ (Neg x → f x y = inf64)) ∧
  (∀ x y : Binary64, y = inf64 ∨ (x = inf64 ∨ x = ninf64) ∧ Fin64 y ∧ pt < val y →
    (Pos x → f x y = inf64) ∧ (Neg x → f x y = ninf64))

/-- Within `2^p` ulp of `x·g(y)` for finite `x` and finite `y > lo`; and the special inputs. -/
def Spec64 (g : ℝ → ℝ) (lo pt : ℝ) (f : Binary64 → Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x y : Binary64, Fin64 x → Fin64 y → lo < val y → Close64 (f x y) (val x * g (val y)) p) ∧
  Ends lo pt f

/-- Correct rounding for finite `x` and finite `y > lo`; and the special inputs. -/
def Spec64CR (g : ℝ → ℝ) (lo pt : ℝ) (f : Binary64 → Binary64 → Binary64) : Prop :=
  (∀ x y : Binary64, Fin64 x → Fin64 y → lo < val y → RN64 (f x y) (val x * g (val y))) ∧
  Ends lo pt f

end Mathri.F64.XLog
