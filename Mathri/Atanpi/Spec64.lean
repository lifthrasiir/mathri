/-
The promises of the binary64 `asinpi` and `acospi` (C23 7.12.4.9, 7.12.4.7; F.10.1.9, F.10.1.7),
as those of `asinpif` and `acospif` (`Mathri.Atanpi.Spec`): `asinpi` is odd on `[-1, 1]`, `±0`
give `±0`, `±1` give `±1/2`; `acospi` is defined on `[-1, 1]`; every other input gives NaN.
-/
module

public import Mathri.Atanpi.Spec

@[expose] public section

namespace Mathri.Atanpi

open FloatLib.Floats

/-- `asinpi` off its domain, on `±0` and `±1`. -/
def AsinpiEnds64 (f : Binary64 → Binary64) : Prop :=
  Mathri.Atan.ArcNaN64 f ∧ (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = x) ∧
  f (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) = ExecFloat.Binary.ofNatBits 0x3fe0000000000000 ∧
  f (ExecFloat.Binary.ofNatBits 0xbff0000000000000) = ExecFloat.Binary.ofNatBits 0xbfe0000000000000

/-- Within `2^p` binary64 ulp of `asinpi x` on every finite input of `[-1, 1]`. -/
def AsinpiSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → |F64.val x| ≤ 1 →
    F64.Fin64 (f x) ∧ |F64.val (f x) - asinpiR (F64.val x)| ≤ 2 ^ p * F64.ulp (asinpiR (F64.val x))) ∧
  AsinpiEnds64 f

/-- Correct rounding: `RN(asinpi x)` on every finite input of `[-1, 1]`. -/
def AsinpiSpec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → |F64.val x| ≤ 1 →
    F64.Fin64 (f x) ∧
      F64.val (f x) = Formats.BinaryInterchange.Model.roundAt F64.fmt (asinpiR (F64.val x))) ∧
  AsinpiEnds64 f

/-- A binary64 MathriIR function together with its `AsinpiSpec64`. -/
structure CertifiedAsinpi where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : AsinpiSpec64 fn.run p

/-- A binary64 MathriIR function together with its `AsinpiSpec64CR`. -/
structure CertifiedAsinpiCR where
  fn : Mathri.IR.Fn1D
  theorem_ : String
  sound : AsinpiSpec64CR fn.run

/-- The binary64 interval version of `asinpi`: on every finite input of `[-1, 1]` a strict
enclosure of `asinpi x` (`Mathri.F64.EnclX`), `[x, x]` at the signed zeros, `[NaN, NaN]` on every
other input. -/
def AsinpiSpec64In (f : Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → |F64.val x| ≤ 1 → F64.EnclX (f x).1 (f x).2 (asinpiR (F64.val x))) ∧
  (∀ x : Binary64, ¬ (F64.Fin64 x ∧ |F64.val x| ≤ 1) →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = (x, x))

/-- A binary64 MathriIR interval function together with its `AsinpiSpec64In`. -/
structure CertifiedAsinpiIn where
  fn : Mathri.IR.Fn1DI
  theorem_ : String
  sound : AsinpiSpec64In fn.run

/-- Within `2^p` binary64 ulp of `acospi x` on every finite input of `[-1, 1]`. -/
def AcospiSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → |F64.val x| ≤ 1 →
    F64.Fin64 (f x) ∧ |F64.val (f x) - acospiR (F64.val x)| ≤ 2 ^ p * F64.ulp (acospiR (F64.val x))) ∧
  Mathri.Atan.ArcNaN64 f

/-- Correct rounding: `RN(acospi x)` on every finite input of `[-1, 1]`. -/
def AcospiSpec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → |F64.val x| ≤ 1 →
    F64.Fin64 (f x) ∧
      F64.val (f x) = Formats.BinaryInterchange.Model.roundAt F64.fmt (acospiR (F64.val x))) ∧
  Mathri.Atan.ArcNaN64 f

/-- A binary64 MathriIR function together with its `AcospiSpec64`. -/
structure CertifiedAcospi where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : AcospiSpec64 fn.run p

/-- A binary64 MathriIR function together with its `AcospiSpec64CR`. -/
structure CertifiedAcospiCR where
  fn : Mathri.IR.Fn1D
  theorem_ : String
  sound : AcospiSpec64CR fn.run

/-- The binary64 interval version of `acospi`: on every finite input of `[-1, 1]` a strict
enclosure of `acospi x` (`Mathri.F64.EnclX`), `[NaN, NaN]` on every other input. -/
def AcospiSpec64In (f : Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → |F64.val x| ≤ 1 → F64.EnclX (f x).1 (f x).2 (acospiR (F64.val x))) ∧
  (∀ x : Binary64, ¬ (F64.Fin64 x ∧ |F64.val x| ≤ 1) →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true)

/-- A binary64 MathriIR interval function together with its `AcospiSpec64In`. -/
structure CertifiedAcospiIn where
  fn : Mathri.IR.Fn1DI
  theorem_ : String
  sound : AcospiSpec64In fn.run

end Mathri.Atanpi
