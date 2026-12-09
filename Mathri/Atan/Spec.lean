/-
The promises of `atan`, `asin` and `acos`.

`atan` is defined everywhere: `±∞` give `±RN(π/2)`, as `RN` of the limit. `asin` and `acos` are
defined on `[-1, 1]`; outside it, and on `±∞`, they return a NaN, as in ISO C. Every function
returns a NaN on a NaN, and the odd ones (`atan`, `asin`) return `±0` on `±0`.
-/
import Mathri.F32.Ops
import Mathri.F64.EFT
import Mathri.IR

namespace Mathri.Atan

open Mathri.F32 FloatLib.Floats

/-- `atanf` on NaN, `±∞` and `±0`. -/
def AtanEnds32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f (ExecFloat.Binary.ofNatBits 0x7f800000) = ExecFloat.Binary.ofNatBits 0x3fc90fdb ∧
  f (ExecFloat.Binary.ofNatBits 0xff800000) = ExecFloat.Binary.ofNatBits 0xbfc90fdb ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = x)

/-- Within `2^p` binary32 ulp of `arctan x` on every finite input. -/
def AtanSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x →
    Fin32 (f x) ∧ |val (f x) - Real.arctan (val x)| ≤ 2 ^ p * ulp (Real.arctan (val x))) ∧
  AtanEnds32 f

/-- Correct rounding: `RN(arctan x)` on every finite input. -/
def AtanSpec32CR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x →
    Fin32 (f x) ∧ val (f x) = Formats.BinaryInterchange.Model.roundAt fmt (Real.arctan (val x))) ∧
  AtanEnds32 f

/-- `asinf` and `acosf` outside `[-1, 1]`: a NaN on every input that is not a finite one of
`[-1, 1]`. -/
def ArcNaN32 (f : Binary32 → Binary32) : Prop :=
  ∀ x : Binary32, ¬ (Fin32 x ∧ |val x| ≤ 1) → ExecFloat.Binary.isNaN (f x) = true

/-- `asinf` off its domain and on `±0`. -/
def AsinEnds32 (f : Binary32 → Binary32) : Prop :=
  ArcNaN32 f ∧ ∀ x : Binary32, Fin32 x → val x = 0 → f x = x

/-- Within `2^p` binary32 ulp of `arcsin x` on every finite input of `[-1, 1]`. -/
def AsinSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → |val x| ≤ 1 →
    Fin32 (f x) ∧ |val (f x) - Real.arcsin (val x)| ≤ 2 ^ p * ulp (Real.arcsin (val x))) ∧
  AsinEnds32 f

/-- Correct rounding: `RN(arcsin x)` on every finite input of `[-1, 1]`. -/
def AsinSpec32CR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → |val x| ≤ 1 →
    Fin32 (f x) ∧ val (f x) = Formats.BinaryInterchange.Model.roundAt fmt (Real.arcsin (val x))) ∧
  AsinEnds32 f

/-- Within `2^p` binary32 ulp of `arccos x` on every finite input of `[-1, 1]`. -/
def AcosSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → |val x| ≤ 1 →
    Fin32 (f x) ∧ |val (f x) - Real.arccos (val x)| ≤ 2 ^ p * ulp (Real.arccos (val x))) ∧
  ArcNaN32 f

/-- Correct rounding: `RN(arccos x)` on every finite input of `[-1, 1]`. -/
def AcosSpec32CR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → |val x| ≤ 1 →
    Fin32 (f x) ∧ val (f x) = Formats.BinaryInterchange.Model.roundAt fmt (Real.arccos (val x))) ∧
  ArcNaN32 f

/-- A binary32 MathriIR function together with its `AtanSpec32`. -/
structure CertifiedAtanf where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : AtanSpec32 fn.run p

structure CertifiedAtanfCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : AtanSpec32CR fn.run

structure CertifiedAsinf where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : AsinSpec32 fn.run p

structure CertifiedAsinfCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : AsinSpec32CR fn.run

structure CertifiedAcosf where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : AcosSpec32 fn.run p

structure CertifiedAcosfCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : AcosSpec32CR fn.run

end Mathri.Atan
