/-
The promises of `lambertw0`, the principal branch `W₀` of Lambert's `W`
(`Mathri.Special.Lambertw0.lambertW0`: `y = W₀ x` is the `y ≥ -1` with `y·e^y = x`).

`W₀` is defined for `x ≥ -1/e` and increasing, and every finite result is finite. `±0` give `±0`, `+∞`
gives `+∞`, and `x < -1/e`, `-∞` and NaN give NaN. No binary floating-point number is `-1/e`.
-/
module

public import Mathri.F32.Special
public import Mathri.F32.Directed
public import Mathri.IR
public import Mathri.Special.Lambertw0.Real

@[expose] public section

namespace Mathri.Special.Lambertw0

open Mathri.F32 FloatLib.Floats Mathri.Special.Lambertw0

/-- `lambertw0f` off the open domain, at `±∞` and NaN. -/
def Lambertw0Ends32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = x) ∧ f inf32 = inf32 ∧
  (∀ x : Binary32, Fin32 x → val x < -(Real.exp 1)⁻¹ → ExecFloat.Binary.isNaN (f x) = true) ∧
  ExecFloat.Binary.isNaN (f ninf32) = true ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary32 ulp of `W₀ x` for `x ≥ -1/e`, and the ends. -/
def Lambertw0Spec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → -(Real.exp 1)⁻¹ ≤ val x →
    Fin32 (f x) ∧ |val (f x) - lambertW0 (val x)| ≤ 2 ^ p * ulp (lambertW0 (val x))) ∧
  Lambertw0Ends32 f

/-- Correct rounding: `RN(W₀ x)` for `x ≥ -1/e`, and the ends. -/
def Lambertw0Spec32CR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → -(Real.exp 1)⁻¹ ≤ val x →
    Fin32 (f x) ∧ val (f x) = Formats.BinaryInterchange.Model.roundAt fmt (lambertW0 (val x))) ∧
  Lambertw0Ends32 f

/-- A binary32 MathriIR function together with its `Lambertw0Spec32`. -/
structure CertifiedLambertw0f where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : Lambertw0Spec32 fn.run p

end Mathri.Special.Lambertw0
