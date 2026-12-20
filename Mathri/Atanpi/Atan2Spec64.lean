/-
The promises of the binary64 `atan2pi` (C23 7.12.4.5, F.10.1.5), first argument `y`:
`atan2pi(y, x) = atan2(y, x)/π` (`Mathri.Atanpi.atan2piR`), in `(-1, 1]`, with the special values
of `atan2pif` (`Mathri.Atanpi.Atan2piEnds32`) in binary64: `±0`, `±1`, `±1/2`, `±1/4`, `±3/4`.
-/
module

public import Mathri.Atanpi.Atan2Spec

@[expose] public section

namespace Mathri.Atanpi

open FloatLib.Floats
open Mathri.Atan2 (A2Words A2Ends)

/-- The words of `1`, `1/2`, `1/4`, `3/4` and the sign bit, in the places of `π`, `π/2`, `π/4`,
`3π/4` of `atan2`. -/
def a2pw64 : A2Words :=
  ⟨0x3ff0000000000000, 0x3fe0000000000000, 0x3fd0000000000000, 0x3fe8000000000000,
    0x8000000000000000⟩

/-- `atan2pi` on NaN, zeros and infinities. -/
def Atan2piEnds64 (f : Binary64 → Binary64 → Binary64) : Prop :=
  A2Ends ExecFloat.Binary.isNaN ExecFloat.Binary.isFinite F64.val ExecFloat.Binary.toNatBits
    ExecFloat.Binary.ofNatBits a2pw64 f

/-- Within `2^p` binary64 ulp of `atan2pi(y, x)` on finite `y ≠ 0`, `x ≠ 0`. -/
def Atan2piSpec64 (f : Binary64 → Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ y x : Binary64, F64.Fin64 y → F64.Fin64 x → F64.val y ≠ 0 → F64.val x ≠ 0 →
    F64.Fin64 (f y x) ∧
      |F64.val (f y x) - atan2piR (F64.val y) (F64.val x)| ≤
        2 ^ p * F64.ulp (atan2piR (F64.val y) (F64.val x))) ∧
  Atan2piEnds64 f

/-- Correct rounding: `RN(atan2pi(y, x))` on finite `y ≠ 0`, `x ≠ 0`. -/
def Atan2piSpec64CR (f : Binary64 → Binary64 → Binary64) : Prop :=
  (∀ y x : Binary64, F64.Fin64 y → F64.Fin64 x → F64.val y ≠ 0 → F64.val x ≠ 0 →
    F64.Fin64 (f y x) ∧
      F64.val (f y x) =
        Formats.BinaryInterchange.Model.roundAt F64.fmt (atan2piR (F64.val y) (F64.val x))) ∧
  Atan2piEnds64 f

/-- A binary64 `atan2pi` (first argument `y`) with its `Atan2piSpec64`. -/
structure CertifiedAtan2pi where
  fn : Mathri.IR.Fn2D
  p : ℤ
  theorem_ : String
  sound : Atan2piSpec64 fn.run p

/-- A correctly rounded binary64 `atan2pi` that may fail (`Mathri.IR.Exp.fail`): `sound` and
`noFail` on the axiom, `exact` (a run that does not fail is correctly rounded) on none. -/
structure CertifiedAtan2piCR where
  fn : Mathri.IR.Fn2D
  theorem_ : String
  sound : Atan2piSpec64CR fn.run
  noFail : ∀ y x, fn.fails y x = false
  exact : ∀ y x : Binary64, fn.fails y x = false → F64.Fin64 y → F64.Fin64 x → F64.val y ≠ 0 →
    F64.val x ≠ 0 → F64.Fin64 (fn.run y x) ∧
      F64.val (fn.run y x) =
        Formats.BinaryInterchange.Model.roundAt F64.fmt (atan2piR (F64.val y) (F64.val x))

/-- The interval version of the binary64 `atan2pi`: on finite nonzero `y`, `x` a strict enclosure
of `atan2pi(y, x)` (`Mathri.F64.EnclX`: `[v, v]` where the value `v` is a binary64, at
`|y| = |x|`); both ends are the result of `Atan2piEnds64` on NaN, zeros and infinities. -/
def Atan2piSpec64In (f : Binary64 → Binary64 → Binary64 × Binary64) : Prop :=
  (∀ y x, F64.Fin64 y → F64.Fin64 x → F64.val y ≠ 0 → F64.val x ≠ 0 →
    F64.EnclX (f y x).1 (f y x).2 (atan2piR (F64.val y) (F64.val x))) ∧
  Atan2piEnds64 (fun y x => (f y x).1) ∧ Atan2piEnds64 (fun y x => (f y x).2)

/-- A binary64 interval `atan2pi` (first argument `y`) with its `Atan2piSpec64In`. -/
structure CertifiedAtan2piIn where
  fn : Mathri.IR.Fn2DI
  theorem_ : String
  sound : Atan2piSpec64In fn.run

end Mathri.Atanpi
