/-
`x·g(y)` in binary32, `g` a logarithm: the promise shared by `xlogyf` (`g = log`) and `xlog1pyf`
(`g y = log(1 + y)`), with the special inputs.

`g` is defined above `lo` (0, or -1), where it goes to `-∞`, and vanishes at `pt` alone (1, or 0).
`x = ±0` gives `+0` whatever `y` is, but for a NaN: that is what these functions are for. Otherwise
the result is the limit: an infinity, with the sign of `x·g(y)`, for an infinite `x`, for `y = lo` and for
`y = +∞`. A NaN gives NaN, and so do `y` below `lo` and `∞·g(pt)`, for `x ≠ 0`.
-/
module

public import Mathri.F32.Special
public import Mathri.F32.Directed
public import Mathri.IR

@[expose] public section

namespace Mathri.F32.XLog

open Mathri.F32 FloatLib.Floats

/-- `x > 0`, `+∞` included. -/
def Pos (x : Binary32) : Prop := x = inf32 ∨ (Fin32 x ∧ 0 < val x)

/-- `x < 0`, `-∞` included. -/
def Neg (x : Binary32) : Prop := x = ninf32 ∨ (Fin32 x ∧ val x < 0)

/-- `r` is within `2^p` ulp of `s`, or an infinity where a value within `2^p` ulp of `s` lies beyond
the largest finite one. -/
def Close (r : Binary32) (s : ℝ) (p : ℤ) : Prop :=
  (Fin32 r ∧ |val r - s| ≤ 2 ^ p * ulp s) ∨
  (r = inf32 ∧ maxR < s + 2 ^ p * ulp s) ∨ (r = ninf32 ∧ s - 2 ^ p * ulp s < -maxR)

/-- `r` is `s` correctly rounded to nearest-even: an infinity from the overflow threshold
`2^128 - 2^103` on. -/
def Round (r : Binary32) (s : ℝ) : Prop :=
  (|s| < 340282356779733661637539395458142568448 →
    Fin32 r ∧ val r = Formats.BinaryInterchange.Model.roundAt fmt s) ∧
  (340282356779733661637539395458142568448 ≤ s → r = inf32) ∧
  (s ≤ -340282356779733661637539395458142568448 → r = ninf32)

/-- The special inputs. -/
def Ends (lo pt : ℝ) (f : Binary32 → Binary32 → Binary32) : Prop :=
  (∀ x y : Binary32, ExecFloat.Binary.isNaN x = true ∨ ExecFloat.Binary.isNaN y = true →
    ExecFloat.Binary.isNaN (f x y) = true) ∧
  (∀ x y : Binary32, Fin32 x → val x = 0 → ExecFloat.Binary.isNaN y = false → f x y = zero32) ∧
  (∀ x y : Binary32, Pos x ∨ Neg x → y = ninf32 ∨ (Fin32 y ∧ val y < lo) →
    ExecFloat.Binary.isNaN (f x y) = true) ∧
  (∀ x y : Binary32, x = inf32 ∨ x = ninf32 → Fin32 y → val y = pt →
    ExecFloat.Binary.isNaN (f x y) = true) ∧
  (∀ x y : Binary32, (x = inf32 ∨ x = ninf32) ∧ Fin32 y ∧ lo < val y ∨ Fin32 y ∧ val y = lo →
    val y < pt → (Pos x → f x y = ninf32) ∧ (Neg x → f x y = inf32)) ∧
  (∀ x y : Binary32, y = inf32 ∨ (x = inf32 ∨ x = ninf32) ∧ Fin32 y ∧ pt < val y →
    (Pos x → f x y = inf32) ∧ (Neg x → f x y = ninf32))

/-- Within `2^p` ulp of `x·g(y)` for finite `x` and finite `y > lo`; and the special inputs. -/
def Spec32 (g : ℝ → ℝ) (lo pt : ℝ) (f : Binary32 → Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x y : Binary32, Fin32 x → Fin32 y → lo < val y → Close (f x y) (val x * g (val y)) p) ∧
  Ends lo pt f

/-- Correct rounding for finite `x` and finite `y > lo`; and the special inputs. -/
def Spec32CR (g : ℝ → ℝ) (lo pt : ℝ) (f : Binary32 → Binary32 → Binary32) : Prop :=
  (∀ x y : Binary32, Fin32 x → Fin32 y → lo < val y → Round (f x y) (val x * g (val y))) ∧
  Ends lo pt f

end Mathri.F32.XLog
