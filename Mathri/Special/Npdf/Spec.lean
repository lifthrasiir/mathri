/-
The promises of `npdf` and `npdff`, the density of the normal distribution `e^(-x²/2)/√(2π)`.

The result lies in `(0, 0.3989…]`: every finite input has a finite result. NaN gives NaN, `±∞`
gives `+0`.
-/
module

public import Mathri.F32.Special
public import Mathri.F32.Directed
public import Mathri.F64.Directed
public import Mathri.F64.Special
public import Mathri.IR

@[expose] public section

namespace Mathri.Special.Npdf

open Mathri.F32 FloatLib.Floats

/-- **The density of the normal distribution**, `e^(-x²/2)/√(2π)`. -/
noncomputable def npdf (x : ℝ) : ℝ := Real.exp (-(x ^ 2 / 2)) / √(2 * Real.pi)

/-- The special inputs, common to every binary32 promise. -/
def Ends32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf32 = ExecFloat.Binary.ofNatBits 0 ∧
  f ninf32 = ExecFloat.Binary.ofNatBits 0

/-- Within `2^p` binary32 ulp of `e^(-x²/2)/√(2π)` on every finite input, and the special
inputs. -/
def Spec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x →
    Fin32 (f x) ∧ |val (f x) - npdf (val x)| ≤ 2 ^ p * ulp (npdf (val x))) ∧
  Ends32 f

/-- Correct rounding: `RN(e^(-x²/2)/√(2π))` on every finite input, and the special inputs. -/
def Spec32CR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x →
    Fin32 (f x) ∧ val (f x) = Formats.BinaryInterchange.Model.roundAt fmt (npdf (val x))) ∧
  Ends32 f

/-- Correct rounding in the mode `m`: on every finite input the rounding of `e^(-x²/2)/√(2π)` in `m`
(`F32.IsRound`), and the special inputs. -/
def Spec32RM (m : Mode) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → IsRound m (npdf (val x)) (f x)) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf32 = ExecFloat.Binary.ofNatBits 0 ∧
  f ninf32 = ExecFloat.Binary.ofNatBits 0

/-- A binary32 MathriIR function together with its `Spec32CR`. -/
structure Certified32CR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : Spec32CR fn.run

/-- The interval version: on every finite input a strict enclosure of `e^(-x²/2)/√(2π)`
(`Mathri.F32.EnclX`: the ends differ only when the value is no binary32, so that they are its
directed roundings), and at the special inputs both ends are the result. -/
def Spec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → EnclX (f x).1 (f x).2 (npdf (val x))) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  f inf32 = (ExecFloat.Binary.ofNatBits 0, ExecFloat.Binary.ofNatBits 0) ∧
  f ninf32 = (ExecFloat.Binary.ofNatBits 0, ExecFloat.Binary.ofNatBits 0)

/-- A binary32 MathriIR interval function together with its `Spec32In`. -/
structure Certified32In where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : Spec32In fn.run

/-! ## binary64 -/

/-- The special inputs, common to every binary64 promise. -/
def Ends64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f F64.inf64 = ExecFloat.Binary.ofNatBits 0 ∧
  f F64.ninf64 = ExecFloat.Binary.ofNatBits 0

/-- Within `2^p` binary64 ulp of `e^(-x²/2)/√(2π)` on every finite input, and the special
inputs. -/
def Spec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x →
    F64.Fin64 (f x) ∧ |F64.val (f x) - npdf (F64.val x)| ≤ 2 ^ p * F64.ulp (npdf (F64.val x))) ∧
  Ends64 f

/-- Correct rounding: `RN(e^(-x²/2)/√(2π))` on every finite input, and the special inputs. No
program is proved to keep it. -/
def Spec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x →
    F64.Fin64 (f x) ∧
      F64.val (f x) = Formats.BinaryInterchange.Model.roundAt F64.fmt (npdf (F64.val x))) ∧
  Ends64 f

/-- A binary64 MathriIR function together with its `Spec64`. -/
structure Certified64 where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : Spec64 fn.run p

end Mathri.Special.Npdf
