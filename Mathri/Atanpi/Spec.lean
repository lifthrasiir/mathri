/-
The promises of `atanpi`, `asinpi` and `acospi` (C23 7.12.4.11, 7.12.4.9, 7.12.4.7; F.10.1.11,
F.10.1.9, F.10.1.7): `atanpi(x) = arctan(x)/π`, `asinpi(x) = arcsin(x)/π`,
`acospi(x) = arccos(x)/π`.

`atanpi` is defined everywhere and odd: `±0` give `±0`, `±∞` give `±1/2` (exact: the limit is a
binary32), NaN gives NaN. Its value is a binary32 only at `0`, `±1` (`±1/4`) and in the limit.

`asinpi` is defined on `[-1, 1]` and odd: `±0` give `±0`, `±1` give `±1/2`, every other input NaN.

`acospi` is defined on `[-1, 1]`: `±0` give `1/2`, `1` gives `+0`, `-1` gives `1`, every other
input NaN.
-/
module

public import Mathri.F32.Directed
public import Mathri.IR
public import Mathri.Atan.Spec
public import Mathri.F64.Directed

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F32 FloatLib.Floats

/-- `atanpi x = arctan x / π`. -/
noncomputable def atanpiR (x : ℝ) : ℝ := Real.arctan x / Real.pi

/-- `atanpif` on NaN, `±∞` and `±0`. -/
def AtanpiEnds32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f (ExecFloat.Binary.ofNatBits 0x7f800000) = ExecFloat.Binary.ofNatBits 0x3f000000 ∧
  f (ExecFloat.Binary.ofNatBits 0xff800000) = ExecFloat.Binary.ofNatBits 0xbf000000 ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = x)

/-- Within `2^p` binary32 ulp of `atanpi x` on every finite input. -/
def AtanpiSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x →
    Fin32 (f x) ∧ |val (f x) - atanpiR (val x)| ≤ 2 ^ p * ulp (atanpiR (val x))) ∧
  AtanpiEnds32 f

/-- Correct rounding: `RN(atanpi x)` on every finite input. -/
def AtanpiSpec32CR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x →
    Fin32 (f x) ∧ val (f x) = Formats.BinaryInterchange.Model.roundAt fmt (atanpiR (val x))) ∧
  AtanpiEnds32 f

/-- A binary32 MathriIR function together with its `AtanpiSpec32`. -/
structure CertifiedAtanpif where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : AtanpiSpec32 fn.run p

/-- A binary32 MathriIR function together with its `AtanpiSpec32CR`. -/
structure CertifiedAtanpifCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : AtanpiSpec32CR fn.run

/-- `asinpi x = arcsin x / π`. -/
noncomputable def asinpiR (x : ℝ) : ℝ := Real.arcsin x / Real.pi

/-- `asinpif` off its domain, on `±0` and `±1`. -/
def AsinpiEnds32 (f : Binary32 → Binary32) : Prop :=
  Mathri.Atan.ArcNaN32 f ∧ (∀ x : Binary32, Fin32 x → val x = 0 → f x = x) ∧
  f (ExecFloat.Binary.ofNatBits 0x3f800000) = ExecFloat.Binary.ofNatBits 0x3f000000 ∧
  f (ExecFloat.Binary.ofNatBits 0xbf800000) = ExecFloat.Binary.ofNatBits 0xbf000000

/-- Within `2^p` binary32 ulp of `asinpi x` on every finite input of `[-1, 1]`. -/
def AsinpiSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → |val x| ≤ 1 →
    Fin32 (f x) ∧ |val (f x) - asinpiR (val x)| ≤ 2 ^ p * ulp (asinpiR (val x))) ∧
  AsinpiEnds32 f

/-- Correct rounding: `RN(asinpi x)` on every finite input of `[-1, 1]`. -/
def AsinpiSpec32CR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → |val x| ≤ 1 →
    Fin32 (f x) ∧ val (f x) = Formats.BinaryInterchange.Model.roundAt fmt (asinpiR (val x))) ∧
  AsinpiEnds32 f

/-- A binary32 MathriIR function together with its `AsinpiSpec32`. -/
structure CertifiedAsinpif where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : AsinpiSpec32 fn.run p

/-- A binary32 MathriIR function together with its `AsinpiSpec32CR`. -/
structure CertifiedAsinpifCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : AsinpiSpec32CR fn.run

/-- `acospi x = arccos x / π`. -/
noncomputable def acospiR (x : ℝ) : ℝ := Real.arccos x / Real.pi

/-- Within `2^p` binary32 ulp of `acospi x` on every finite input of `[-1, 1]`. -/
def AcospiSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → |val x| ≤ 1 →
    Fin32 (f x) ∧ |val (f x) - acospiR (val x)| ≤ 2 ^ p * ulp (acospiR (val x))) ∧
  Mathri.Atan.ArcNaN32 f

/-- Correct rounding: `RN(acospi x)` on every finite input of `[-1, 1]`. -/
def AcospiSpec32CR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → |val x| ≤ 1 →
    Fin32 (f x) ∧ val (f x) = Formats.BinaryInterchange.Model.roundAt fmt (acospiR (val x))) ∧
  Mathri.Atan.ArcNaN32 f

/-- A binary32 MathriIR function together with its `AcospiSpec32`. -/
structure CertifiedAcospif where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : AcospiSpec32 fn.run p

/-- A binary32 MathriIR function together with its `AcospiSpec32CR`. -/
structure CertifiedAcospifCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : AcospiSpec32CR fn.run

/-- The interval version of `atanpif`: on every finite input a strict enclosure of `atanpi x`
(`Mathri.F32.EnclX`: no binary32 strictly between the ends, which differ only when `atanpi x` is no
binary32; `[±1/4, ±1/4]` at `±1`), `[x, x]` at the signed zeros, `[±1/2, ±1/2]` at `±∞`, NaN for
NaN. -/
def AtanpiSpec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → EnclX (f x).1 (f x).2 (atanpiR (val x))) ∧
  f (ExecFloat.Binary.ofNatBits 0x7f800000) =
    (ExecFloat.Binary.ofNatBits 0x3f000000, ExecFloat.Binary.ofNatBits 0x3f000000) ∧
  f (ExecFloat.Binary.ofNatBits 0xff800000) =
    (ExecFloat.Binary.ofNatBits 0xbf000000, ExecFloat.Binary.ofNatBits 0xbf000000) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = (x, x))

/-- The interval version of `asinpif`: on every finite input of `[-1, 1]` a strict enclosure of
`asinpi x` (`[±1/2, ±1/2]` at `±1`), `[x, x]` at the signed zeros, `[NaN, NaN]` on every other
input. -/
def AsinpiSpec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → |val x| ≤ 1 → EnclX (f x).1 (f x).2 (asinpiR (val x))) ∧
  (∀ x : Binary32, ¬ (Fin32 x ∧ |val x| ≤ 1) →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = (x, x))

/-- The interval version of `acospif`: on every finite input of `[-1, 1]` a strict enclosure of
`acospi x` (`[1/2, 1/2]` at `±0`, `[+0, +0]` at `1`, `[1, 1]` at `-1`), `[NaN, NaN]` on every other
input. -/
def AcospiSpec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → |val x| ≤ 1 → EnclX (f x).1 (f x).2 (acospiR (val x))) ∧
  (∀ x : Binary32, ¬ (Fin32 x ∧ |val x| ≤ 1) →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true)

/-- A binary32 MathriIR interval function together with its `AtanpiSpec32In`. -/
structure CertifiedAtanpifIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : AtanpiSpec32In fn.run

/-- A binary32 MathriIR interval function together with its `AsinpiSpec32In`. -/
structure CertifiedAsinpifIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : AsinpiSpec32In fn.run

/-- A binary32 MathriIR interval function together with its `AcospiSpec32In`. -/
structure CertifiedAcospifIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : AcospiSpec32In fn.run

/-! ## binary64 -/

/-- `atanpi` on NaN, `±∞` and `±0`. -/
def AtanpiEnds64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f (ExecFloat.Binary.ofNatBits 0x7ff0000000000000) = ExecFloat.Binary.ofNatBits 0x3fe0000000000000 ∧
  f (ExecFloat.Binary.ofNatBits 0xfff0000000000000) = ExecFloat.Binary.ofNatBits 0xbfe0000000000000 ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = x)

/-- Within `2^p` binary64 ulp of `atanpi x` on every finite input. -/
def AtanpiSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x →
    F64.Fin64 (f x) ∧ |F64.val (f x) - atanpiR (F64.val x)| ≤ 2 ^ p * F64.ulp (atanpiR (F64.val x))) ∧
  AtanpiEnds64 f

/-- Correct rounding: `RN(atanpi x)` on every finite input. -/
def AtanpiSpec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x →
    F64.Fin64 (f x) ∧
      F64.val (f x) = Formats.BinaryInterchange.Model.roundAt F64.fmt (atanpiR (F64.val x))) ∧
  AtanpiEnds64 f

/-- A binary64 MathriIR function together with its `AtanpiSpec64`. -/
structure CertifiedAtanpi where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : AtanpiSpec64 fn.run p

/-- A binary64 MathriIR function together with its `AtanpiSpec64CR`. -/
structure CertifiedAtanpiCR where
  fn : Mathri.IR.Fn1D
  theorem_ : String
  sound : AtanpiSpec64CR fn.run

/-- The binary64 interval version of `atanpi`: on every finite input a strict enclosure of
`atanpi x` (`Mathri.F64.EnclX`), `[x, x]` at the signed zeros, `[±1/4, ±1/4]` at `±1`, `[±1/2, ±1/2]`
at `±∞`, `[NaN, NaN]` on NaNs. -/
def AtanpiSpec64In (f : Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.EnclX (f x).1 (f x).2 (atanpiR (F64.val x))) ∧
  f (ExecFloat.Binary.ofNatBits 0x7ff0000000000000) =
    (ExecFloat.Binary.ofNatBits 0x3fe0000000000000, ExecFloat.Binary.ofNatBits 0x3fe0000000000000) ∧
  f (ExecFloat.Binary.ofNatBits 0xfff0000000000000) =
    (ExecFloat.Binary.ofNatBits 0xbfe0000000000000, ExecFloat.Binary.ofNatBits 0xbfe0000000000000) ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = (x, x))

/-- A binary64 MathriIR interval function together with its `AtanpiSpec64In`. -/
structure CertifiedAtanpiIn where
  fn : Mathri.IR.Fn1DI
  theorem_ : String
  sound : AtanpiSpec64In fn.run

end Mathri.Atanpi
