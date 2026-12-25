/-
The promise of `invgdf`, the inverse Gudermannian function `gd⁻¹ x = arsinh(tan x)` on `|x| < π/2`.

It is odd. No binary32 is `±π/2`, and the result is below `18` in magnitude. Outside `(-π/2, π/2)` the
result is NaN; `±0` gives `±0`.
-/
module

public import Mathri.F32.Special
public import Mathri.F32.Directed
public import Mathri.IR
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace Mathri.Special.Invgd

open Mathri.F32 FloatLib.Floats

/-- **The inverse Gudermannian function**, `arsinh(tan x)` for `|x| < π/2`. -/
noncomputable def invgd (x : ℝ) : ℝ := Real.arsinh (Real.tan x)

/-- The other inputs, common to every binary32 promise. -/
def Ends32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, ¬ (Fin32 x ∧ |val x| < Real.pi / 2) → ExecFloat.Binary.isNaN (f x) = true) ∧
  f zero32 = zero32 ∧
  f (ExecFloat.Binary.ofNatBits 0x80000000) = ExecFloat.Binary.ofNatBits 0x80000000

/-- Within `2^p` binary32 ulp of `invgd x` on every finite input of `(-π/2, π/2)`, and the other inputs. -/
def Spec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → |val x| < Real.pi / 2 →
    Fin32 (f x) ∧ |val (f x) - invgd (val x)| ≤ 2 ^ p * ulp (invgd (val x))) ∧
  Ends32 f

/-- A binary32 MathriIR function together with its `Spec32`. -/
structure Certified32 where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : Spec32 fn.run p

end Mathri.Special.Invgd
