/-
The promises of `acsch`, the inverse hyperbolic cosecant `arsinh(1/x)`.

`acsch x` is defined for `x ≠ 0`; `±0` are poles and give `±∞`, `±∞` give `±0`, NaN gives NaN. The
result never overflows (below `746` for the least subnormal), and is subnormal for a binary64 `x`
near the largest.
-/
module

public import Mathri.IR
public import Mathri.F32.EFT
public import Mathri.F32.Special
public import Mathri.F64.EFT
public import Mathri.F64.Special

@[expose] public section

namespace Mathri.Special.Acsch

open FloatLib.Floats

/-- `arsinh(1/v)`. -/
noncomputable def acschR (v : ℝ) : ℝ := Real.arsinh v⁻¹

/-- `acschf` on `±0`, `±∞` and NaN. -/
def AcschEnds32 (f : Binary32 → Binary32) : Prop :=
  f F32.zero32 = F32.inf32 ∧ f (ExecFloat.Binary.ofNatBits 0x80000000) = F32.ninf32 ∧
  f F32.inf32 = F32.zero32 ∧ f F32.ninf32 = ExecFloat.Binary.ofNatBits 0x80000000 ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary32 ulp of `acsch x` on every finite `x ≠ 0`, and the ends. -/
def AcschSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → F32.val x ≠ 0 →
    F32.Fin32 (f x) ∧ |F32.val (f x) - acschR (F32.val x)| ≤ 2 ^ p * F32.ulp (acschR (F32.val x))) ∧
  AcschEnds32 f

/-- `acsch` on `±0`, `±∞` and NaN. -/
def AcschEnds64 (f : Binary64 → Binary64) : Prop :=
  f F64.zero64 = F64.inf64 ∧ f (ExecFloat.Binary.ofNatBits 0x8000000000000000) = F64.ninf64 ∧
  f F64.inf64 = F64.zero64 ∧ f F64.ninf64 = ExecFloat.Binary.ofNatBits 0x8000000000000000 ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary64 ulp of `acsch x` on every finite `x ≠ 0`, and the ends. -/
def AcschSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.val x ≠ 0 →
    F64.Fin64 (f x) ∧ |F64.val (f x) - acschR (F64.val x)| ≤ 2 ^ p * F64.ulp (acschR (F64.val x))) ∧
  AcschEnds64 f

/-- A binary32 MathriIR function together with its `AcschSpec32`. -/
structure CertifiedAcschf where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : AcschSpec32 fn.run p

/-- A binary64 MathriIR function together with its `AcschSpec64`. -/
structure CertifiedAcsch where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : AcschSpec64 fn.run p

end Mathri.Special.Acsch
