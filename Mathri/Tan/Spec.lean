/-
What a `tan` implementation promises: within `2^p` units in the last place of the true value, as
`Mathri.Sin.Spec` for `sin`. `tan` is odd, so signed zeros are returned as they are. No binary32 or
binary64 input is an odd multiple of `π/2`, so `tan` is finite on every finite input.
-/
module

public import Mathri.Sin.Spec
public import Mathri.F64.Directed

@[expose] public section

namespace Mathri.Tan

open FloatLib.Floats

/-- The binary64 `Full` promise: within `2^p` binary64 ulp of `tan` on every finite input, NaN on
NaN and infinities, and signed zeros returned as they are. -/
def TanSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x →
    F64.Fin64 (f x) ∧
      |F64.val (f x) - Real.tan (F64.val x)| ≤ 2 ^ p * F64.ulp (Real.tan (F64.val x))) ∧
  (∀ x : Binary64, ¬ F64.Fin64 x → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = x)

/-- A binary64 MathriIR function together with its `TanSpec64`. -/
structure CertifiedTan64 where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : TanSpec64 fn.run p

/-- The binary64 correctly rounded promise: `RN(tan x)` on every finite input, NaN on NaN and
infinities, and signed zeros returned as they are. -/
def TanSpec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x →
    F64.Fin64 (f x) ∧
      F64.val (f x) = Formats.BinaryInterchange.Model.roundAt F64.fmt (Real.tan (F64.val x))) ∧
  (∀ x : Binary64, ¬ F64.Fin64 x → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = x)

/-- A binary64 MathriIR function together with its `TanSpec64CR`. -/
structure CertifiedTan64CR where
  fn : Mathri.IR.Fn1D
  theorem_ : String
  sound : TanSpec64CR fn.run

/-- The binary64 interval version: on every finite input a strict enclosure of `tan x`
(`Mathri.F64.EnclX`: the ends differ only when `tan x` is no binary64, so that they are its directed
roundings), NaN for NaN and the infinities, and `[x, x]` at the signed zeros. -/
def TanSpec64In (f : Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.EnclX (f x).1 (f x).2 (Real.tan (F64.val x))) ∧
  (∀ x : Binary64, ¬ F64.Fin64 x →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = (x, x))

/-- A binary64 MathriIR interval function together with its `TanSpec64In`. -/
structure CertifiedTan64In where
  fn : Mathri.IR.Fn1DI
  theorem_ : String
  sound : TanSpec64In fn.run

/-! ## binary32 -/

/-- The binary32 `Full` promise: within `2^p` binary32 ulp of `tan` on every finite input, NaN on
NaN and infinities, and signed zeros returned as they are. -/
def TanSpecFull (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, F32.Fin32 x →
    F32.Fin32 (f x) ∧
      |F32.val (f x) - Real.tan (F32.val x)| ≤ 2 ^ p * F32.ulp (Real.tan (F32.val x))) ∧
  (∀ x : Binary32, ¬ F32.Fin32 x → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary32, F32.Fin32 x → F32.val x = 0 → f x = x)

/-- A binary32 MathriIR function together with its `TanSpecFull`. -/
structure CertifiedTanFull where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : TanSpecFull fn.run p

/-- The binary32 correctly rounded promise. -/
def TanSpecCR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x →
    F32.Fin32 (f x) ∧
      F32.val (f x) = Formats.BinaryInterchange.Model.roundAt F32.fmt (Real.tan (F32.val x))) ∧
  (∀ x : Binary32, ¬ F32.Fin32 x → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary32, F32.Fin32 x → F32.val x = 0 → f x = x)

/-- A binary32 MathriIR function together with its `TanSpecCR`. -/
structure CertifiedTanCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : TanSpecCR fn.run

/-- The interval version: on every finite input a strict enclosure of `tan x` (`Mathri.F32.EnclX`:
the ends differ only when `tan x` is no binary32, so that they are its directed roundings), NaN for
NaN and the infinities, and `[x, x]` at the signed zeros. -/
def TanSpec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → F32.EnclX (f x).1 (f x).2 (Real.tan (F32.val x))) ∧
  (∀ x : Binary32, ¬ F32.Fin32 x →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  (∀ x : Binary32, F32.Fin32 x → F32.val x = 0 → f x = (x, x))

/-- A binary32 MathriIR interval function together with its `TanSpec32In`. -/
structure CertifiedTanfIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : TanSpec32In fn.run

end Mathri.Tan
