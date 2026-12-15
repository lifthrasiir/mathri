/-
The promises of the exponential functions.

`e^x` leaves the finite range: from `x ≥ 128·log 2` (binary32) on, `e^x ≥ 2^128` lies above the
largest finite value and half its ulp, and the functions return `+∞` there, as `RN` does under
IEEE 754. Below, `RN(e^x)` is finite and the functions return it (or a value within the stated ulps
of `e^x`); from `x ≤ -150·log 2` down, `e^x ≤ 2^-150 = (0 + 2^-149)/2` rounds to the even `+0`, and
the functions return `+0` there. NaN gives NaN, `+∞` gives `+∞` and `-∞` gives `+0`, as in ISO C.
For binary64 the ends are `1024·log 2` and `-1075·log 2`.

The ends are irrational, and no binary32 or binary64 lies on them; the programs test `x` against the
nearest values of the format (`Mathri.Exp.F32.Fn`, `Mathri.Exp.F64.Fn`).
-/
module

public import Mathri.Exp2.Spec
public import Mathri.F64.Directed

@[expose] public section

namespace Mathri.Exp

open Mathri.F32 FloatLib.Floats
open Mathri.F64 (inf64 ninf64 zero64)

/-- The special inputs and the ends of the range, common to every binary32 promise. -/
def ExpSpecEnds32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → 128 * Real.log 2 ≤ val x → f x = inf32) ∧
  (∀ x : Binary32, Fin32 x → val x ≤ -150 * Real.log 2 → f x = zero32) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf32 = inf32 ∧ f ninf32 = zero32

/-- Within `2^p` binary32 ulp of `e^x` on every finite input below `128·log 2`, and the ends. -/
def ExpSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → val x < 128 * Real.log 2 →
    Fin32 (f x) ∧ |val (f x) - Real.exp (val x)| ≤ 2 ^ p * ulp (Real.exp (val x))) ∧
  ExpSpecEnds32 f

/-- A binary32 MathriIR function together with its `ExpSpec32`. -/
structure CertifiedExpf where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : ExpSpec32 fn.run p

/-- Correct rounding: `RN(e^x)` on every finite input below `128·log 2`, and the ends. -/
def ExpSpec32CR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → val x < 128 * Real.log 2 →
    Fin32 (f x) ∧ val (f x) = Formats.BinaryInterchange.Model.roundAt fmt (Real.exp (val x))) ∧
  ExpSpecEnds32 f

/-- A binary32 MathriIR function together with its `ExpSpec32CR`. -/
structure CertifiedExpfCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : ExpSpec32CR fn.run

/-- The interval version: on every finite input a strict enclosure of `e^x` (`Mathri.F32.EnclX`:
the ends differ only when `e^x` is no binary32, so that they are its directed roundings), and at
the special inputs both ends are the result: NaN for NaN, `+∞` for `+∞`, `+0` for `-∞`. -/
def ExpSpec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → EnclX (f x).1 (f x).2 (Real.exp (val x))) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  f inf32 = (inf32, inf32) ∧ f ninf32 = (zero32, zero32)

/-- A binary32 MathriIR interval function together with its `ExpSpec32In`. -/
structure CertifiedExpfIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : ExpSpec32In fn.run

/-! ## binary64 -/

/-- The special inputs and the ends of the range, common to every binary64 promise. -/
def ExpSpecEnds64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → 1024 * Real.log 2 ≤ F64.val x → f x = inf64) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x ≤ -1075 * Real.log 2 → f x = zero64) ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf64 = inf64 ∧ f ninf64 = zero64

/-- Within `2^p` binary64 ulp of `e^x` on every finite input below `1024·log 2`, and the ends. -/
def ExpSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.val x < 1024 * Real.log 2 →
    F64.Fin64 (f x) ∧
      |F64.val (f x) - Real.exp (F64.val x)| ≤ 2 ^ p * F64.ulp (Real.exp (F64.val x))) ∧
  ExpSpecEnds64 f

/-- A binary64 MathriIR function together with its `ExpSpec64`. -/
structure CertifiedExp where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : ExpSpec64 fn.run p

/-- Correct rounding: `RN(e^x)` on every finite input below `1024·log 2`, and the ends. -/
def ExpSpec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.val x < 1024 * Real.log 2 →
    F64.Fin64 (f x) ∧
      F64.val (f x) = Formats.BinaryInterchange.Model.roundAt F64.fmt (Real.exp (F64.val x))) ∧
  ExpSpecEnds64 f

/-- A binary64 MathriIR function together with its `ExpSpec64CR`. -/
structure CertifiedExpCR where
  fn : Mathri.IR.Fn1D
  theorem_ : String
  sound : ExpSpec64CR fn.run

/-- The binary64 interval version: on every finite input a strict enclosure of `e^x`
(`Mathri.F64.EnclX`: `[1, 1]` at `x = ±0`, the only exact value, and `[+0, 2^-1074]` below
`2^-1074`), and at the special inputs both ends are the result: NaN for NaN, `+∞` for `+∞`, `+0` for
`-∞`. -/
def ExpSpec64In (f : Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.EnclX (f x).1 (f x).2 (Real.exp (F64.val x))) ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  f inf64 = (inf64, inf64) ∧ f ninf64 = (zero64, zero64)

/-- A binary64 MathriIR interval function together with its `ExpSpec64In`. -/
structure CertifiedExpIn where
  fn : Mathri.IR.Fn1DI
  theorem_ : String
  sound : ExpSpec64In fn.run

end Mathri.Exp
