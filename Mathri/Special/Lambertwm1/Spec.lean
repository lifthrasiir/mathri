/-
The promises of `lambertwm1`, the branch `W₋₁` of Lambert's `W`
(`Mathri.Special.Lambertw0.lambertWm1`: `y = W₋₁ x` is the `y ≤ -1` with `y·e^y = x`).

`W₋₁` is defined for `-1/e ≤ x < 0` and decreasing. `-0` gives `-∞`, and `+0`, `x < -1/e`, `x > 0`, `±∞` and
NaN give NaN.
-/
module

public import Mathri.F32.Special
public import Mathri.F32.Directed
public import Mathri.IR
public import Mathri.Special.Lambertw0.Real

@[expose] public section

namespace Mathri.Special.Lambertwm1

open Mathri.F32 FloatLib.Floats Mathri.Special.Lambertw0

/-- `lambertwm1f` off the open domain, at `±∞` and NaN. -/
def Lambertwm1Ends32 (f : Binary32 → Binary32) : Prop :=
  f (ExecFloat.Binary.ofNatBits 0x80000000) = ninf32 ∧
  ExecFloat.Binary.isNaN (f zero32) = true ∧
  (∀ x : Binary32, Fin32 x → val x < -(Real.exp 1)⁻¹ ∨ 0 < val x → ExecFloat.Binary.isNaN (f x) = true) ∧
  ExecFloat.Binary.isNaN (f inf32) = true ∧ ExecFloat.Binary.isNaN (f ninf32) = true ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary32 ulp of `W₋₁ x` for `-1/e ≤ x < 0`, and the ends. -/
def Lambertwm1Spec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → -(Real.exp 1)⁻¹ ≤ val x → val x < 0 →
    Fin32 (f x) ∧ |val (f x) - lambertWm1 (val x)| ≤ 2 ^ p * ulp (lambertWm1 (val x))) ∧
  Lambertwm1Ends32 f

/-- Correct rounding: `RN(W₋₁ x)` for `-1/e ≤ x < 0`, and the ends. -/
def Lambertwm1Spec32CR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → -(Real.exp 1)⁻¹ ≤ val x → val x < 0 →
    Fin32 (f x) ∧ val (f x) = Formats.BinaryInterchange.Model.roundAt fmt (lambertWm1 (val x))) ∧
  Lambertwm1Ends32 f

/-- A binary32 MathriIR function together with its `Lambertwm1Spec32`. -/
structure CertifiedLambertwm1f where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : Lambertwm1Spec32 fn.run p

end Mathri.Special.Lambertwm1
