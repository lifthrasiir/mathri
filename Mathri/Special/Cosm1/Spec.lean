/-
The promises of `cosm1` in binary32 and binary64.

`cosm1 x` is `cos x - 1 = -2·sin²(x/2)`, in `[-2, 0]`, with a relative accuracy down to the
underflow range (`-x²/2` near `0`). `±0` give `+0`, as `cos x - 1` does, `±∞` and NaN give NaN.
-/
module

public import Mathri.F32.Special
public import Mathri.F64.Special
public import Mathri.IR
public import Mathri.F32.EFT
public import Mathri.F64.EFT
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace Mathri.Special.Cosm1

open FloatLib.Floats

/-- `cos v - 1`. -/
noncomputable def cosm1R (v : ℝ) : ℝ := Real.cos v - 1

/-- `cosm1` on `±0`, `±∞` and NaN (binary32). -/
def Cosm1Ends32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → F32.val x = 0 → f x = F32.zero32) ∧
  ExecFloat.Binary.isNaN (f F32.inf32) = true ∧
  ExecFloat.Binary.isNaN (f F32.ninf32) = true ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary32 ulp of `cosm1 x` on every finite input, and the ends. -/
def Cosm1Spec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, F32.Fin32 x →
    F32.Fin32 (f x) ∧ |F32.val (f x) - cosm1R (F32.val x)| ≤ 2 ^ p * F32.ulp (cosm1R (F32.val x))) ∧
  Cosm1Ends32 f

/-- A binary32 MathriIR function together with its `Cosm1Spec32`. -/
structure CertifiedCosm132 where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : Cosm1Spec32 fn.run p

/-- `cosm1` on `±0`, `±∞` and NaN (binary64). -/
def Cosm1Ends64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = F64.zero64) ∧
  ExecFloat.Binary.isNaN (f F64.inf64) = true ∧
  ExecFloat.Binary.isNaN (f F64.ninf64) = true ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary64 ulp of `cosm1 x` on every finite input, and the ends. -/
def Cosm1Spec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x →
    F64.Fin64 (f x) ∧ |F64.val (f x) - cosm1R (F64.val x)| ≤ 2 ^ p * F64.ulp (cosm1R (F64.val x))) ∧
  Cosm1Ends64 f

/-- A binary64 MathriIR function together with its `Cosm1Spec64`. -/
structure CertifiedCosm164 where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : Cosm1Spec64 fn.run p

end Mathri.Special.Cosm1
