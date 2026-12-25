/-
The promises of `expx2` and `expx2f`, `e^(x²)`.

The result is at least `1` (`1` at `±0`) and overflows to `+∞` from `x² = 128·log 2` up in binary32
(no binary32 `x` gives equality). NaN gives NaN, `±∞` gives `+∞`.
-/
module

public import Mathri.F32.Special
public import Mathri.F32.Directed
public import Mathri.F64.Directed
public import Mathri.F64.Special
public import Mathri.IR

@[expose] public section

namespace Mathri.Special.Expx2

open Mathri.F32 FloatLib.Floats

/-- `e^(x²)`. -/
noncomputable def expx2 (x : ℝ) : ℝ := Real.exp (x ^ 2)

/-- The special inputs, common to every binary32 promise. -/
def Ends32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → 128 * Real.log 2 ≤ val x ^ 2 → f x = inf32) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf32 = ExecFloat.Binary.ofNatBits 0x7f800000 ∧
  f ninf32 = ExecFloat.Binary.ofNatBits 0x7f800000

/-- Within `2^p` binary32 ulp of `e^(x²)` on every finite input with `x² < 128·log 2`, and the special
inputs. -/
def Spec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → val x ^ 2 < 128 * Real.log 2 →
    Fin32 (f x) ∧ |val (f x) - expx2 (val x)| ≤ 2 ^ p * ulp (expx2 (val x))) ∧
  Ends32 f

/-- Correct rounding: `RN(e^(x²))` on every finite input with `x² < 128·log 2`, and the special inputs. -/
def Spec32CR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → val x ^ 2 < 128 * Real.log 2 →
    Fin32 (f x) ∧ val (f x) = Formats.BinaryInterchange.Model.roundAt fmt (expx2 (val x))) ∧
  Ends32 f

/-- Correct rounding in the mode `m`: on every finite input the rounding of `e^(x²)` in `m`
(`F32.IsRound`, overflow included), and the special inputs. -/
def Spec32RM (m : Mode) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → IsRound m (expx2 (val x)) (f x)) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf32 = ExecFloat.Binary.ofNatBits 0x7f800000 ∧
  f ninf32 = ExecFloat.Binary.ofNatBits 0x7f800000

/-- A binary32 MathriIR function together with its `Spec32CR`. -/
structure Certified32CR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : Spec32CR fn.run

/-- The interval version: on every finite input a strict enclosure of `e^(x²)`
(`Mathri.F32.EnclX`: the ends differ only when the value is no binary32, so that they are its
directed roundings), and at the special inputs both ends are the result. -/
def Spec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → EnclX (f x).1 (f x).2 (expx2 (val x))) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  f inf32 = (ExecFloat.Binary.ofNatBits 0x7f800000, ExecFloat.Binary.ofNatBits 0x7f800000) ∧
  f ninf32 = (ExecFloat.Binary.ofNatBits 0x7f800000, ExecFloat.Binary.ofNatBits 0x7f800000)

/-- A binary32 MathriIR interval function together with its `Spec32In`. -/
structure Certified32In where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : Spec32In fn.run

/-! ## binary64 -/

/-- The special inputs, common to every binary64 promise. -/
def Ends64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → 1024 * Real.log 2 ≤ F64.val x ^ 2 →
    f x = ExecFloat.Binary.ofNatBits 0x7ff0000000000000) ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f F64.inf64 = ExecFloat.Binary.ofNatBits 0x7ff0000000000000 ∧
  f F64.ninf64 = ExecFloat.Binary.ofNatBits 0x7ff0000000000000

/-- Within `2^p` binary64 ulp of `e^(x²)` on every finite input with `x² < 1024·log 2`, and the special
inputs. -/
def Spec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.val x ^ 2 < 1024 * Real.log 2 →
    F64.Fin64 (f x) ∧ |F64.val (f x) - expx2 (F64.val x)| ≤ 2 ^ p * F64.ulp (expx2 (F64.val x))) ∧
  Ends64 f

/-- Correct rounding: `RN(e^(x²))` on every finite input with `x² < 1024·log 2`, and the special inputs. No
program is proved to keep it. -/
def Spec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.val x ^ 2 < 1024 * Real.log 2 →
    F64.Fin64 (f x) ∧
      F64.val (f x) = Formats.BinaryInterchange.Model.roundAt F64.fmt (expx2 (F64.val x))) ∧
  Ends64 f

/-- A binary64 MathriIR function together with its `Spec64`. -/
structure Certified64 where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : Spec64 fn.run p

end Mathri.Special.Expx2
