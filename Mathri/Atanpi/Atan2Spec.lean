/-
The promises of `atan2pi` (C23 7.12.4.5, F.10.1.5), first argument `y`:
`atan2pi(y, x) = atan2(y, x)/π` (`Mathri.Real.atan2R`), in `(-1, 1]`.

The special values are those of `atan2` (`Mathri.Atan2.A2Ends`) divided by `π`, all binary32:
`atan2pi(±0, x)` is `±0` for `x` with a clear sign bit and `±1` otherwise; a finite `y ≠ 0`
gives `±1/2` at `x = ±0`, `±0` at `x = +∞` and `±1` at `x = -∞`; `y = ±∞` gives `±1/2` for a
finite `x`, `±1/4` at `x = +∞` and `±3/4` at `x = -∞`. A NaN in gives a NaN.
-/
module

public import Mathri.Atan2.Spec

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F32 FloatLib.Floats
open Mathri.Real (atan2R)
open Mathri.Atan2 (A2Words A2Ends)

/-- `atan2pi(y, x) = atan2(y, x)/π`. -/
noncomputable def atan2piR (y x : ℝ) : ℝ := atan2R y x / Real.pi

/-- The words of `1`, `1/2`, `1/4`, `3/4` and the sign bit, in the places of `π`, `π/2`, `π/4`,
`3π/4` of `atan2`. -/
def a2pw32 : A2Words := ⟨0x3f800000, 0x3f000000, 0x3e800000, 0x3f400000, 0x80000000⟩

/-- `atan2pif` on NaN, zeros and infinities. -/
def Atan2piEnds32 (f : Binary32 → Binary32 → Binary32) : Prop :=
  A2Ends ExecFloat.Binary.isNaN ExecFloat.Binary.isFinite val ExecFloat.Binary.toNatBits
    ExecFloat.Binary.ofNatBits a2pw32 f

/-- Within `2^p` binary32 ulp of `atan2pi(y, x)` on finite `y ≠ 0`, `x ≠ 0`. -/
def Atan2piSpec32 (f : Binary32 → Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ y x : Binary32, Fin32 y → Fin32 x → val y ≠ 0 → val x ≠ 0 →
    Fin32 (f y x) ∧
      |val (f y x) - atan2piR (val y) (val x)| ≤ 2 ^ p * ulp (atan2piR (val y) (val x))) ∧
  Atan2piEnds32 f

/-- Correct rounding: `RN(atan2pi(y, x))` on finite `y ≠ 0`, `x ≠ 0`. -/
def Atan2piSpec32CR (f : Binary32 → Binary32 → Binary32) : Prop :=
  (∀ y x : Binary32, Fin32 y → Fin32 x → val y ≠ 0 → val x ≠ 0 →
    Fin32 (f y x) ∧
      val (f y x) = Formats.BinaryInterchange.Model.roundAt fmt (atan2piR (val y) (val x))) ∧
  Atan2piEnds32 f

/-- The interval version of `atan2pif`: on finite nonzero `y`, `x` a strict enclosure of
`atan2pi(y, x)` (`Mathri.F32.EnclX`: `[v, v]` where the value `v` is a binary32, at `|y| = |x|`);
both ends are the result of `Atan2piEnds32` on NaN, zeros and infinities. -/
def Atan2piSpec32In (f : Binary32 → Binary32 → Binary32 × Binary32) : Prop :=
  (∀ y x, Fin32 y → Fin32 x → val y ≠ 0 → val x ≠ 0 →
    EnclX (f y x).1 (f y x).2 (atan2piR (val y) (val x))) ∧
  A2Ends ExecFloat.Binary.isNaN ExecFloat.Binary.isFinite val ExecFloat.Binary.toNatBits
    ExecFloat.Binary.ofNatBits a2pw32 (fun y x => (f y x).1) ∧
  A2Ends ExecFloat.Binary.isNaN ExecFloat.Binary.isFinite val ExecFloat.Binary.toNatBits
    ExecFloat.Binary.ofNatBits a2pw32 (fun y x => (f y x).2)

/-- A binary32 `atan2pi` (first argument `y`) with its `Atan2piSpec32`. -/
structure CertifiedAtan2pif where
  fn : Mathri.IR.Fn2
  p : ℤ
  theorem_ : String
  sound : Atan2piSpec32 fn.run p

structure CertifiedAtan2pifCR where
  fn : Mathri.IR.Fn2
  theorem_ : String
  sound : Atan2piSpec32CR fn.run

structure CertifiedAtan2pifIn where
  fn : Mathri.IR.Fn2I
  theorem_ : String
  sound : Atan2piSpec32In fn.run

end Mathri.Atanpi
