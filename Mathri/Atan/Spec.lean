/-
The promises of `atan`, `asin` and `acos`.

`atan` is defined everywhere: `±∞` give `±RN(π/2)`, as `RN` of the limit. `asin` and `acos` are
defined on `[-1, 1]`; outside it, and on `±∞`, they return a NaN, as in ISO C. Every function
returns a NaN on a NaN, and the odd ones (`atan`, `asin`) return `±0` on `±0`.
-/
module

import Mathri.F32.Ops
public import Mathri.F32.Directed
public import Mathri.F64.EFT
public import Mathri.F64.Interval
public import Mathri.F64.Directed
public import Mathri.IR

@[expose] public section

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

/-- The interval version of `atanf`: on every finite input a strict enclosure of `arctan x`
(`Mathri.F32.EnclX`: no binary32 strictly between the ends, which differ only when `arctan x` is no
binary32), `[x, x]` at the signed zeros, the ends `[RD(±π/2), RU(±π/2)]` at `±∞` (the binary32
words around `π/2`), NaN for NaN. -/
def AtanSpec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → EnclX (f x).1 (f x).2 (Real.arctan (val x))) ∧
  f (ExecFloat.Binary.ofNatBits 0x7f800000) =
    (ExecFloat.Binary.ofNatBits 0x3fc90fda, ExecFloat.Binary.ofNatBits 0x3fc90fdb) ∧
  f (ExecFloat.Binary.ofNatBits 0xff800000) =
    (ExecFloat.Binary.ofNatBits 0xbfc90fdb, ExecFloat.Binary.ofNatBits 0xbfc90fda) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = (x, x))

/-- The interval version of `asinf`: on every finite input of `[-1, 1]` a strict enclosure of
`arcsin x`, `[x, x]` at the signed zeros, `[NaN, NaN]` on every other input. -/
def AsinSpec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → |val x| ≤ 1 → EnclX (f x).1 (f x).2 (Real.arcsin (val x))) ∧
  (∀ x : Binary32, ¬ (Fin32 x ∧ |val x| ≤ 1) →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = (x, x))

/-- The interval version of `acosf`: on every finite input of `[-1, 1]` a strict enclosure of
`arccos x` (`[+0, +0]` at `1`), `[NaN, NaN]` on every other input. -/
def AcosSpec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → |val x| ≤ 1 → EnclX (f x).1 (f x).2 (Real.arccos (val x))) ∧
  (∀ x : Binary32, ¬ (Fin32 x ∧ |val x| ≤ 1) →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true)

/-- A binary32 MathriIR interval function together with its `AtanSpec32In`. -/
structure CertifiedAtanfIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : AtanSpec32In fn.run

/-- A binary32 MathriIR interval function together with its `AsinSpec32In`. -/
structure CertifiedAsinfIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : AsinSpec32In fn.run

/-- A binary32 MathriIR interval function together with its `AcosSpec32In`. -/
structure CertifiedAcosfIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : AcosSpec32In fn.run

/-! ## binary64 -/

/-- `atan` on NaN, `±∞` and `±0`. -/
def AtanEnds64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f (ExecFloat.Binary.ofNatBits 0x7ff0000000000000) = ExecFloat.Binary.ofNatBits 0x3ff921fb54442d18 ∧
  f (ExecFloat.Binary.ofNatBits 0xfff0000000000000) = ExecFloat.Binary.ofNatBits 0xbff921fb54442d18 ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = x)

/-- Within `2^p` binary64 ulp of `arctan x` on every finite input. -/
def AtanSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x →
    F64.Fin64 (f x) ∧
      |F64.val (f x) - Real.arctan (F64.val x)| ≤ 2 ^ p * F64.ulp (Real.arctan (F64.val x))) ∧
  AtanEnds64 f

/-- Correct rounding: `RN(arctan x)` on every finite input. -/
def AtanSpec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x →
    F64.Fin64 (f x) ∧
      F64.val (f x) = Formats.BinaryInterchange.Model.roundAt F64.fmt (Real.arctan (F64.val x))) ∧
  AtanEnds64 f

/-- `asin` and `acos` outside `[-1, 1]`: a NaN on every input that is not a finite one of
`[-1, 1]`. -/
def ArcNaN64 (f : Binary64 → Binary64) : Prop :=
  ∀ x : Binary64, ¬ (F64.Fin64 x ∧ |F64.val x| ≤ 1) → ExecFloat.Binary.isNaN (f x) = true

/-- `asin` off its domain and on `±0`. -/
def AsinEnds64 (f : Binary64 → Binary64) : Prop :=
  ArcNaN64 f ∧ ∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = x

/-- Within `2^p` binary64 ulp of `arcsin x` on every finite input of `[-1, 1]`. -/
def AsinSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → |F64.val x| ≤ 1 →
    F64.Fin64 (f x) ∧
      |F64.val (f x) - Real.arcsin (F64.val x)| ≤ 2 ^ p * F64.ulp (Real.arcsin (F64.val x))) ∧
  AsinEnds64 f

/-- Correct rounding: `RN(arcsin x)` on every finite input of `[-1, 1]`. -/
def AsinSpec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → |F64.val x| ≤ 1 →
    F64.Fin64 (f x) ∧
      F64.val (f x) = Formats.BinaryInterchange.Model.roundAt F64.fmt (Real.arcsin (F64.val x))) ∧
  AsinEnds64 f

/-- Within `2^p` binary64 ulp of `arccos x` on every finite input of `[-1, 1]`. -/
def AcosSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → |F64.val x| ≤ 1 →
    F64.Fin64 (f x) ∧
      |F64.val (f x) - Real.arccos (F64.val x)| ≤ 2 ^ p * F64.ulp (Real.arccos (F64.val x))) ∧
  ArcNaN64 f

/-- Correct rounding: `RN(arccos x)` on every finite input of `[-1, 1]`. -/
def AcosSpec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → |F64.val x| ≤ 1 →
    F64.Fin64 (f x) ∧
      F64.val (f x) = Formats.BinaryInterchange.Model.roundAt F64.fmt (Real.arccos (F64.val x))) ∧
  ArcNaN64 f

structure CertifiedAtan where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : AtanSpec64 fn.run p

structure CertifiedAtanCR where
  fn : Mathri.IR.Fn1D
  theorem_ : String
  sound : AtanSpec64CR fn.run

structure CertifiedAsin where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : AsinSpec64 fn.run p

structure CertifiedAsinCR where
  fn : Mathri.IR.Fn1D
  theorem_ : String
  sound : AsinSpec64CR fn.run

structure CertifiedAcos where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : AcosSpec64 fn.run p

structure CertifiedAcosCR where
  fn : Mathri.IR.Fn1D
  theorem_ : String
  sound : AcosSpec64CR fn.run

/-- The binary64 interval version of `acos`: on every finite input of `[-1, 1]` a strict enclosure
of `arccos x` (`Mathri.F64.EnclX`: `[+0, +0]` at `x = 1`, the only exact value), `[NaN, NaN]` on
every other input. -/
def AcosSpec64In (f : Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → |F64.val x| ≤ 1 → F64.EnclX (f x).1 (f x).2 (Real.arccos (F64.val x))) ∧
  (∀ x : Binary64, ¬ (F64.Fin64 x ∧ |F64.val x| ≤ 1) →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true)

/-- A binary64 MathriIR interval function together with its `AcosSpec64In`. -/
structure CertifiedAcosIn where
  fn : Mathri.IR.Fn1DI
  theorem_ : String
  sound : AcosSpec64In fn.run

/-- The binary64 interval version of `atan`: on every finite input a strict enclosure of
`arctan x` (`Mathri.F64.EnclX`; `[+0, 2^-1074]` at `2^-1074`), `[x, x]` at the signed zeros, the
binary64 numbers around `±π/2` at `±∞`, and `[NaN, NaN]` on NaNs. -/
def AtanSpec64In (f : Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.EnclX (f x).1 (f x).2 (Real.arctan (F64.val x))) ∧
  f (ExecFloat.Binary.ofNatBits 0x7ff0000000000000) =
    (ExecFloat.Binary.ofNatBits 0x3ff921fb54442d18, ExecFloat.Binary.ofNatBits 0x3ff921fb54442d19) ∧
  f (ExecFloat.Binary.ofNatBits 0xfff0000000000000) =
    (ExecFloat.Binary.ofNatBits 0xbff921fb54442d19, ExecFloat.Binary.ofNatBits 0xbff921fb54442d18) ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = (x, x))

/-- A binary64 MathriIR interval function together with its `AtanSpec64In`. -/
structure CertifiedAtanIn where
  fn : Mathri.IR.Fn1DI
  theorem_ : String
  sound : AtanSpec64In fn.run

/-- The binary64 interval version of `asin`: on every finite input of `[-1, 1]` a strict enclosure
of `arcsin x` (`Mathri.F64.EnclX`), `[x, x]` at the signed zeros, `[NaN, NaN]` on every other
input. -/
def AsinSpec64In (f : Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → |F64.val x| ≤ 1 → F64.EnclX (f x).1 (f x).2 (Real.arcsin (F64.val x))) ∧
  (∀ x : Binary64, ¬ (F64.Fin64 x ∧ |F64.val x| ≤ 1) →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = (x, x))

/-- A binary64 MathriIR interval function together with its `AsinSpec64In`. -/
structure CertifiedAsinIn where
  fn : Mathri.IR.Fn1DI
  theorem_ : String
  sound : AsinSpec64In fn.run

end Mathri.Atan
