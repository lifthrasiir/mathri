/-
The promise of `logcoshf`, `log(cosh x)`.

It is even, about `x²/2` near `0` and `|x| - log 2` for large `|x|`: every finite input has a finite
result. NaN gives NaN, `±∞` gives `+∞`, `±0` gives `+0`.
-/
module

public import Mathri.F32.Special
public import Mathri.F32.Directed
public import Mathri.IR
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

namespace Mathri.Special.Logcosh

open Mathri.F32 FloatLib.Floats

/-- `log(cosh x)`. -/
noncomputable def logcosh (x : ℝ) : ℝ := Real.log (Real.cosh x)

/-- The other inputs, common to every binary32 promise. -/
def Ends32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf32 = inf32 ∧
  f ninf32 = inf32 ∧
  f zero32 = zero32 ∧
  f (ExecFloat.Binary.ofNatBits 0x80000000) = ExecFloat.Binary.ofNatBits 0

/-- Within `2^p` binary32 ulp of `logcosh x` on every finite input, and the other inputs. -/
def Spec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x →
    Fin32 (f x) ∧ |val (f x) - logcosh (val x)| ≤ 2 ^ p * ulp (logcosh (val x))) ∧
  Ends32 f

/-- A binary32 MathriIR function together with its `Spec32`. -/
structure Certified32 where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : Spec32 fn.run p

end Mathri.Special.Logcosh
