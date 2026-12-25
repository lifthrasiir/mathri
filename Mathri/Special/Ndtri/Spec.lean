/-
The promises of `ndtri`, the inverse of the distribution function `Φ` of the standard normal law
(`FloatLib.Numerics.ndtri`, the inverse function of `FloatLib.Numerics.ndtr`): the quantile function, or
probit.

`Φ⁻¹` is defined on `(0, 1)` and increasing, and every binary32 or binary64 in there has a finite result
(below `15` and `39` in magnitude). `±0` give `-∞`, `1` gives `+∞`, `1/2` gives `+0`; `x < 0`, `x > 1`, `±∞` and
NaN give NaN.
-/
module

public import Mathri.F32.Special
public import Mathri.F32.Directed
public import Mathri.F64.Directed
public import Mathri.IR
public import FloatLib.Numerics.SpecialFunctions.Ndtri

@[expose] public section

namespace Mathri.Special.Ndtri

open Mathri.F32 FloatLib.Floats FloatLib.Numerics

/-- `ndtrif` at `(1 / 2)`, at the poles `±0` and `1`, off the domain, at `±∞` and NaN. -/
def NdtriEnds32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → val x = (1 / 2) → f x = zero32) ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = ninf32) ∧
  (∀ x : Binary32, Fin32 x → val x = 1 → f x = inf32) ∧
  (∀ x : Binary32, Fin32 x → val x < 0 ∨ 1 < val x → ExecFloat.Binary.isNaN (f x) = true) ∧
  ExecFloat.Binary.isNaN (f inf32) = true ∧ ExecFloat.Binary.isNaN (f ninf32) = true ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary32 ulp of `Φ⁻¹ x` for `0 < x < 1`, and the ends. -/
def NdtriSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → 0 < val x → val x < 1 →
    Fin32 (f x) ∧ |val (f x) - ndtri (val x)| ≤ 2 ^ p * ulp (ndtri (val x))) ∧
  NdtriEnds32 f

/-- Correct rounding: `RN(Φ⁻¹ x)` for `0 < x < 1`, and the ends. -/
def NdtriSpec32CR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → 0 < val x → val x < 1 →
    Fin32 (f x) ∧ val (f x) = Formats.BinaryInterchange.Model.roundAt fmt (ndtri (val x))) ∧
  NdtriEnds32 f

/-- A binary32 MathriIR function together with its `NdtriSpec32`. -/
structure CertifiedNdtrif where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : NdtriSpec32 fn.run p

/-- A binary32 MathriIR function together with its `NdtriSpec32CR`. -/
structure CertifiedNdtrifCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : NdtriSpec32CR fn.run

/-- The interval version: on the domain a strict enclosure of the result (`Mathri.F32.EnclX`: the
ends differ only when it is no binary32, so that they are its directed roundings); both ends as
`NdtriEnds32` says elsewhere, and at a zero of the function. -/
def NdtriSpec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → 0 < val x → val x < 1 → EnclX (f x).1 (f x).2 (ndtri (val x))) ∧
  NdtriEnds32 (fun x => (f x).1) ∧ NdtriEnds32 (fun x => (f x).2)

/-- A binary32 MathriIR interval function together with its `NdtriSpec32In`. -/
structure CertifiedNdtrifIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : NdtriSpec32In fn.run

/-! ## binary64 -/

/-- `ndtri` at `(1 / 2)`, at the poles `±0` and `1`, off the domain, at `±∞` and NaN. -/
def NdtriEnds64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.val x = (1 / 2) → f x = ExecFloat.Binary.ofNatBits 0) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = ExecFloat.Binary.ofNatBits 0xfff0000000000000) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 1 → f x = ExecFloat.Binary.ofNatBits 0x7ff0000000000000) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x < 0 ∨ 1 < F64.val x →
    ExecFloat.Binary.isNaN (f x) = true) ∧
  ExecFloat.Binary.isNaN (f (ExecFloat.Binary.ofNatBits 0x7ff0000000000000)) = true ∧
  ExecFloat.Binary.isNaN (f (ExecFloat.Binary.ofNatBits 0xfff0000000000000)) = true ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary64 ulp of `Φ⁻¹ x` for `0 < x < 1`, and the ends. -/
def NdtriSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → 0 < F64.val x → F64.val x < 1 →
    F64.Fin64 (f x) ∧ |F64.val (f x) - ndtri (F64.val x)| ≤ 2 ^ p * F64.ulp (ndtri (F64.val x))) ∧
  NdtriEnds64 f

/-- Correct rounding: `RN(Φ⁻¹ x)` for `0 < x < 1`, and the ends. -/
def NdtriSpec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → 0 < F64.val x → F64.val x < 1 →
    F64.Fin64 (f x) ∧
      F64.val (f x) = Formats.BinaryInterchange.Model.roundAt F64.fmt (ndtri (F64.val x))) ∧
  NdtriEnds64 f

/-- A binary64 MathriIR function together with its `NdtriSpec64`. -/
structure CertifiedNdtri where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : NdtriSpec64 fn.run p

end Mathri.Special.Ndtri
