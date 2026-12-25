/-
The promises of `acsc`, the inverse cosecant `arcsin(1/x)`.

`acsc x` is defined for `|x| ≥ 1`, with values in `[-π/2, π/2]`. `±∞` give `±0`, every `x` in `(-1, 1)`
(`±0` included) and NaN give NaN. On a finite binary64 `x` near the largest the result is subnormal.
-/
module

public import Mathri.IR
public import Mathri.F32.EFT
public import Mathri.F32.Special
public import Mathri.F64.EFT
public import Mathri.F64.Special

@[expose] public section

namespace Mathri.Special.Acsc

open FloatLib.Floats

/-- `arcsin(1/v)`. -/
noncomputable def acscR (v : ℝ) : ℝ := Real.arcsin v⁻¹

/-- `acscf` on `±∞`, inside `(-1, 1)` and on NaN. -/
def AcscEnds32 (f : Binary32 → Binary32) : Prop :=
  f F32.inf32 = F32.zero32 ∧ f F32.ninf32 = ExecFloat.Binary.ofNatBits 0x80000000 ∧
  (∀ x : Binary32, F32.Fin32 x → |F32.val x| < 1 → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary32 ulp of `acsc x` on every finite `|x| ≥ 1`, and the ends. -/
def AcscSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → 1 ≤ |F32.val x| →
    F32.Fin32 (f x) ∧ |F32.val (f x) - acscR (F32.val x)| ≤ 2 ^ p * F32.ulp (acscR (F32.val x))) ∧
  AcscEnds32 f

/-- `acsc` on `±∞`, inside `(-1, 1)` and on NaN. -/
def AcscEnds64 (f : Binary64 → Binary64) : Prop :=
  f F64.inf64 = F64.zero64 ∧ f F64.ninf64 = ExecFloat.Binary.ofNatBits 0x8000000000000000 ∧
  (∀ x : Binary64, F64.Fin64 x → |F64.val x| < 1 → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary64 ulp of `acsc x` on every finite `|x| ≥ 1`, and the ends. -/
def AcscSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → 1 ≤ |F64.val x| →
    F64.Fin64 (f x) ∧ |F64.val (f x) - acscR (F64.val x)| ≤ 2 ^ p * F64.ulp (acscR (F64.val x))) ∧
  AcscEnds64 f

/-- A binary32 MathriIR function together with its `AcscSpec32`. -/
structure CertifiedAcscf where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : AcscSpec32 fn.run p

/-- A binary64 MathriIR function together with its `AcscSpec64`. -/
structure CertifiedAcsc where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : AcscSpec64 fn.run p

end Mathri.Special.Acsc
