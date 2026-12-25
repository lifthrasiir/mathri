/-
The promises of `ndtr` and `ndtrf`, the normal distribution function
`Φ(x) = 1/√(2π)·∫_{-∞}^x e^(-t²/2) dt` (`Mathri.Special.Ndtr.ndtr`), which is `erfc(-x/√2)/2`.

`Φ` increases from `0` to `1`: every finite input has a finite result, `1/2` at `±0`. NaN gives NaN,
`+∞` gives `1`, `-∞` gives `+0`.
-/
module

public import Mathri.F32.Special
public import Mathri.F32.Directed
public import Mathri.F64.Directed
public import Mathri.F64.Special
public import Mathri.IR
public import Mathri.Special.Ndtr.Real

@[expose] public section

namespace Mathri.Special.Ndtr

open Mathri.F32 FloatLib.Floats

/-- The special inputs, common to every binary32 promise. -/
def Ends32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf32 = ExecFloat.Binary.ofNatBits 0x3f800000 ∧
  f ninf32 = ExecFloat.Binary.ofNatBits 0

/-- Within `2^p` binary32 ulp of `Φ(x)` on every finite input, and the special
inputs. -/
def Spec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x →
    Fin32 (f x) ∧ |val (f x) - ndtr (val x)| ≤ 2 ^ p * ulp (ndtr (val x))) ∧
  Ends32 f

/-- Correct rounding: `RN(Φ(x))` on every finite input, and the special inputs. -/
def Spec32CR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x →
    Fin32 (f x) ∧ val (f x) = Formats.BinaryInterchange.Model.roundAt fmt (ndtr (val x))) ∧
  Ends32 f

/-- Correct rounding in the mode `m`: on every finite input the rounding of `Φ(x)` in `m`
(`F32.IsRound`), and the special inputs. -/
def Spec32RM (m : Mode) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → IsRound m (ndtr (val x)) (f x)) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf32 = ExecFloat.Binary.ofNatBits 0x3f800000 ∧
  f ninf32 = ExecFloat.Binary.ofNatBits 0

/-- A binary32 MathriIR function together with its `Spec32CR`. -/
structure Certified32CR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : Spec32CR fn.run

/-- The interval version: on every finite input a strict enclosure of `Φ(x)`
(`Mathri.F32.EnclX`: the ends differ only when the value is no binary32, so that they are its
directed roundings), and at the special inputs both ends are the result. -/
def Spec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → EnclX (f x).1 (f x).2 (ndtr (val x))) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  f inf32 = (ExecFloat.Binary.ofNatBits 0x3f800000, ExecFloat.Binary.ofNatBits 0x3f800000) ∧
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
  f F64.inf64 = ExecFloat.Binary.ofNatBits 0x3ff0000000000000 ∧
  f F64.ninf64 = ExecFloat.Binary.ofNatBits 0

/-- Within `2^p` binary64 ulp of `Φ(x)` on every finite input, and the special inputs. -/
def Spec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x →
    F64.Fin64 (f x) ∧ |F64.val (f x) - ndtr (F64.val x)| ≤ 2 ^ p * F64.ulp (ndtr (F64.val x))) ∧
  Ends64 f

/-- Correct rounding: `RN(Φ(x))` on every finite input, and the special inputs. No
program is proved to keep it. -/
def Spec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x →
    F64.Fin64 (f x) ∧
      F64.val (f x) = Formats.BinaryInterchange.Model.roundAt F64.fmt (ndtr (F64.val x))) ∧
  Ends64 f

/-- A binary64 MathriIR function together with its `Spec64`. -/
structure Certified64 where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : Spec64 fn.run p

end Mathri.Special.Ndtr
