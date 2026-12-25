/-
The promises of `erfinv`, the inverse of the error function `erf x = 2/√π ∫₀ˣ e^(-t²) dt`
(`FloatLib.Numerics.erfInv`, the inverse function of `FloatLib.Numerics.erf`).

`erf⁻¹` is defined on `(-1, 1)`, odd and increasing, and every binary32 or binary64 in there has a
finite result (below `4` and `6` in magnitude). `±1` give `±∞`, `±0` give `±0`, and `|x| > 1`,
`±∞` and NaN give NaN.
-/
module

public import Mathri.F32.Special
public import Mathri.F32.Directed
public import Mathri.F64.Directed
public import Mathri.IR
public import Mathri.Special.Erfinv.Inv

@[expose] public section

namespace Mathri.Special.Erfinv

open Mathri.F32 FloatLib.Floats FloatLib.Numerics

/-- `erfinvf` at `±0`, at `±1`, beyond, at `±∞` and NaN. -/
def ErfinvEnds32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = x) ∧
  (∀ x : Binary32, Fin32 x → val x = 1 → f x = inf32) ∧
  (∀ x : Binary32, Fin32 x → val x = -1 → f x = ninf32) ∧
  (∀ x : Binary32, Fin32 x → 1 < |val x| → ExecFloat.Binary.isNaN (f x) = true) ∧
  ExecFloat.Binary.isNaN (f inf32) = true ∧ ExecFloat.Binary.isNaN (f ninf32) = true ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary32 ulp of `erf⁻¹ x` for `|x| < 1`, and the ends. -/
def ErfinvSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → |val x| < 1 →
    Fin32 (f x) ∧ |val (f x) - erfInv (val x)| ≤ 2 ^ p * ulp (erfInv (val x))) ∧
  ErfinvEnds32 f

/-- Correct rounding: `RN(erf⁻¹ x)` for `|x| < 1`, and the ends. -/
def ErfinvSpec32CR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → |val x| < 1 →
    Fin32 (f x) ∧ val (f x) = Formats.BinaryInterchange.Model.roundAt fmt (erfInv (val x))) ∧
  ErfinvEnds32 f

/-- A binary32 MathriIR function together with its `ErfinvSpec32`. -/
structure CertifiedErfinvf where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : ErfinvSpec32 fn.run p

/-- A binary32 MathriIR function together with its `ErfinvSpec32CR`. -/
structure CertifiedErfinvfCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : ErfinvSpec32CR fn.run

/-- The interval version: on the domain a strict enclosure of the result (`Mathri.F32.EnclX`: the
ends differ only when it is no binary32, so that they are its directed roundings); both ends as
`ErfinvEnds32` says elsewhere, and at a zero of the function. -/
def ErfinvSpec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → |val x| < 1 → EnclX (f x).1 (f x).2 (erfInv (val x))) ∧
  ErfinvEnds32 (fun x => (f x).1) ∧ ErfinvEnds32 (fun x => (f x).2)

/-- A binary32 MathriIR interval function together with its `ErfinvSpec32In`. -/
structure CertifiedErfinvfIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : ErfinvSpec32In fn.run

/-! ## binary64 -/

/-- `erfinv` at `±0`, at `±1`, beyond, at `±∞` and NaN. -/
def ErfinvEnds64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = x) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 1 → f x = ExecFloat.Binary.ofNatBits 0x7ff0000000000000) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = -1 → f x = ExecFloat.Binary.ofNatBits 0xfff0000000000000) ∧
  (∀ x : Binary64, F64.Fin64 x → 1 < |F64.val x| → ExecFloat.Binary.isNaN (f x) = true) ∧
  ExecFloat.Binary.isNaN (f (ExecFloat.Binary.ofNatBits 0x7ff0000000000000)) = true ∧
  ExecFloat.Binary.isNaN (f (ExecFloat.Binary.ofNatBits 0xfff0000000000000)) = true ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary64 ulp of `erf⁻¹ x` for `|x| < 1`, and the ends. -/
def ErfinvSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → |F64.val x| < 1 →
    F64.Fin64 (f x) ∧ |F64.val (f x) - erfInv (F64.val x)| ≤ 2 ^ p * F64.ulp (erfInv (F64.val x))) ∧
  ErfinvEnds64 f

/-- Correct rounding: `RN(erf⁻¹ x)` for `|x| < 1`, and the ends. -/
def ErfinvSpec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → |F64.val x| < 1 →
    F64.Fin64 (f x) ∧
      F64.val (f x) = Formats.BinaryInterchange.Model.roundAt F64.fmt (erfInv (F64.val x))) ∧
  ErfinvEnds64 f

/-- A binary64 MathriIR function together with its `ErfinvSpec64`. -/
structure CertifiedErfinv where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : ErfinvSpec64 fn.run p

end Mathri.Special.Erfinv
