/-
The promises of `acoth`, the inverse hyperbolic cotangent `artanh(1/x)`.

`acoth x` is defined for `|x| > 1`. `±1` are poles and give `±∞`, `±∞` give `±0`, every `x` in
`(-1, 1)` (`±0` included) and NaN give NaN. On a finite binary64 `x` near the largest the result is
subnormal; it never overflows.
-/
module

public import Mathri.IR
public import Mathri.F32.EFT
public import Mathri.F32.Special
public import Mathri.F64.EFT
public import Mathri.F64.Special

@[expose] public section

namespace Mathri.Special.Acoth

open FloatLib.Floats

/-- `artanh(1/v)`. -/
noncomputable def acothR (v : ℝ) : ℝ := Real.artanh v⁻¹

/-- `acothf` on `±1`, `±∞`, inside `(-1, 1)` and on NaN. -/
def AcothEnds32 (f : Binary32 → Binary32) : Prop :=
  f (ExecFloat.Binary.ofNatBits 0x3f800000) = F32.inf32 ∧
  f (ExecFloat.Binary.ofNatBits 0xbf800000) = F32.ninf32 ∧
  f F32.inf32 = F32.zero32 ∧ f F32.ninf32 = ExecFloat.Binary.ofNatBits 0x80000000 ∧
  (∀ x : Binary32, F32.Fin32 x → |F32.val x| < 1 → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary32 ulp of `acoth x` on every finite `|x| > 1`, and the ends. -/
def AcothSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → 1 < |F32.val x| →
    F32.Fin32 (f x) ∧ |F32.val (f x) - acothR (F32.val x)| ≤ 2 ^ p * F32.ulp (acothR (F32.val x))) ∧
  AcothEnds32 f

/-- `acoth` on `±1`, `±∞`, inside `(-1, 1)` and on NaN. -/
def AcothEnds64 (f : Binary64 → Binary64) : Prop :=
  f (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) = F64.inf64 ∧
  f (ExecFloat.Binary.ofNatBits 0xbff0000000000000) = F64.ninf64 ∧
  f F64.inf64 = F64.zero64 ∧ f F64.ninf64 = ExecFloat.Binary.ofNatBits 0x8000000000000000 ∧
  (∀ x : Binary64, F64.Fin64 x → |F64.val x| < 1 → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary64 ulp of `acoth x` on every finite `|x| > 1`, and the ends. -/
def AcothSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → 1 < |F64.val x| →
    F64.Fin64 (f x) ∧ |F64.val (f x) - acothR (F64.val x)| ≤ 2 ^ p * F64.ulp (acothR (F64.val x))) ∧
  AcothEnds64 f

/-- A binary32 MathriIR function together with its `AcothSpec32`. -/
structure CertifiedAcothf where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : AcothSpec32 fn.run p

/-- A binary64 MathriIR function together with its `AcothSpec64`. -/
structure CertifiedAcoth where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : AcothSpec64 fn.run p

end Mathri.Special.Acoth
