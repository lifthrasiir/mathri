/-
The promise of `gdf`, the Gudermannian function `gd x = arctan(sinh x) = 2·arctan(tanh(x/2))`.

It is odd and increases from `-π/2` to `π/2`. NaN gives NaN, `±∞` gives `±π/2` rounded to nearest, `±0`
gives `±0`.
-/
module

public import Mathri.F32.Special
public import Mathri.F32.Directed
public import Mathri.IR
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

@[expose] public section

namespace Mathri.Special.Gd

open Mathri.F32 FloatLib.Floats

/-- **The Gudermannian function**, `arctan(sinh x)`. -/
noncomputable def gd (x : ℝ) : ℝ := Real.arctan (Real.sinh x)

/-- The other inputs, common to every binary32 promise. -/
def Ends32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf32 = ExecFloat.Binary.ofNatBits 0x3fc90fdb ∧
  f ninf32 = ExecFloat.Binary.ofNatBits 0xbfc90fdb ∧
  f zero32 = zero32 ∧
  f (ExecFloat.Binary.ofNatBits 0x80000000) = ExecFloat.Binary.ofNatBits 0x80000000

/-- Within `2^p` binary32 ulp of `gd x` on every finite input, and the other inputs. -/
def Spec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x →
    Fin32 (f x) ∧ |val (f x) - gd (val x)| ≤ 2 ^ p * ulp (gd (val x))) ∧
  Ends32 f

/-- A binary32 MathriIR function together with its `Spec32`. -/
structure Certified32 where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : Spec32 fn.run p

end Mathri.Special.Gd
