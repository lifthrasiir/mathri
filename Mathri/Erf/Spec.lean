/-
The promises of `erf` (ISO C99), the error function `erf x = 2/√π ∫₀ˣ e^(-t²) dt`
(`FloatLib.Numerics.erf`).

`erf` is odd, increasing, and lies strictly between `-1` and `1`: every finite input has a finite
result, and the functions return `RN(erf x)` (or a value within the stated ulps of it). NaN gives
NaN, `±∞` give `±1`, and `±0` give `±0`, as in ISO C (Annex F).
-/
module

public import Mathri.F32.Special
public import Mathri.F32.Directed
public import Mathri.F64.Directed
public import Mathri.F64.EFT
public import Mathri.IR
public import FloatLib.Numerics.SpecialFunctions.Erf

@[expose] public section

namespace Mathri.Erf

open Mathri.F32 FloatLib.Floats

/-- `1` in binary32. -/
def one32 : Binary32 := ExecFloat.Binary.ofNatBits 0x3f800000

/-- `-1` in binary32. -/
def mone32 : Binary32 := ExecFloat.Binary.ofNatBits 0xbf800000

/-- On NaN, `±∞` and `±0`: common to every binary32 promise. -/
def ErfEnds32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf32 = one32 ∧ f ninf32 = mone32 ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = x)

/-- Within `2^p` binary32 ulp of `erf x`, and the ends. -/
def ErfSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x →
    Fin32 (f x) ∧ |val (f x) - FloatLib.Numerics.erf (val x)| ≤
      2 ^ p * ulp (FloatLib.Numerics.erf (val x))) ∧
  ErfEnds32 f

/-- Correct rounding: `RN(erf x)`, and the ends. -/
def ErfSpec32CR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x →
    Fin32 (f x) ∧
      val (f x) = Formats.BinaryInterchange.Model.roundAt fmt (FloatLib.Numerics.erf (val x))) ∧
  ErfEnds32 f

/-- Correct rounding in the mode `m`: on every finite nonzero input the rounding of `erf x` in `m`
(`F32.IsRound`), and the ends that do not depend on the mode. -/
def ErfSpec32RM (m : Mode) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → val x ≠ 0 → IsRound m (FloatLib.Numerics.erf (val x)) (f x)) ∧
  ErfEnds32 f

/-- A binary32 MathriIR function together with its `ErfSpec32`. -/
structure CertifiedErff where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : ErfSpec32 fn.run p

/-- A binary32 MathriIR function together with its `ErfSpec32CR`. -/
structure CertifiedErffCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : ErfSpec32CR fn.run

/-- The interval version: on every finite input a strict enclosure of `erf x`
(`Mathri.F32.EnclX`: the ends differ only when `erf x` is no binary32, so that they are its directed
roundings), `[x, x]` at the signed zeros, `[1, 1]` and `[-1, -1]` at `±∞`, NaN for NaN. -/
def ErfSpec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → EnclX (f x).1 (f x).2 (FloatLib.Numerics.erf (val x))) ∧
  f inf32 = (one32, one32) ∧ f ninf32 = (mone32, mone32) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = (x, x))

/-- A binary32 MathriIR interval function together with its `ErfSpec32In`. -/
structure CertifiedErffIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : ErfSpec32In fn.run

/-! ## binary64 -/

/-- `erf` on NaN, `±∞` and `±0`. -/
def ErfEnds64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f (ExecFloat.Binary.ofNatBits 0x7ff0000000000000) = ExecFloat.Binary.ofNatBits 0x3ff0000000000000 ∧
  f (ExecFloat.Binary.ofNatBits 0xfff0000000000000) = ExecFloat.Binary.ofNatBits 0xbff0000000000000 ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = x)

/-- Within `2^p` binary64 ulp of `erf x` on every finite input. -/
def ErfSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x →
    F64.Fin64 (f x) ∧ |F64.val (f x) - FloatLib.Numerics.erf (F64.val x)| ≤
      2 ^ p * F64.ulp (FloatLib.Numerics.erf (F64.val x))) ∧
  ErfEnds64 f

/-- Correct rounding: `RN(erf x)` on every finite input. -/
def ErfSpec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x →
    F64.Fin64 (f x) ∧
      F64.val (f x) = Formats.BinaryInterchange.Model.roundAt F64.fmt (FloatLib.Numerics.erf (F64.val x))) ∧
  ErfEnds64 f

/-- The interval version: on every finite input a strict enclosure of `erf x`
(`Mathri.F64.EnclX`: the ends differ only when `erf x` is no binary64, so that they are its directed
roundings), `[x, x]` at the signed zeros, `[1, 1]` and `[-1, -1]` at `±∞`, NaN for NaN. -/
def ErfSpec64In (f : Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.EnclX (f x).1 (f x).2 (FloatLib.Numerics.erf (F64.val x))) ∧
  f (ExecFloat.Binary.ofNatBits 0x7ff0000000000000) =
    (ExecFloat.Binary.ofNatBits 0x3ff0000000000000, ExecFloat.Binary.ofNatBits 0x3ff0000000000000) ∧
  f (ExecFloat.Binary.ofNatBits 0xfff0000000000000) =
    (ExecFloat.Binary.ofNatBits 0xbff0000000000000, ExecFloat.Binary.ofNatBits 0xbff0000000000000) ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = (x, x))

/-- A binary64 MathriIR interval function together with its `ErfSpec64In`. -/
structure CertifiedErfIn where
  fn : Mathri.IR.Fn1DI
  theorem_ : String
  sound : ErfSpec64In fn.run

/-- A binary64 MathriIR function together with its `ErfSpec64`. -/
structure CertifiedErf where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : ErfSpec64 fn.run p

/-- A binary64 MathriIR function together with its `ErfSpec64CR`, and that no run fails. -/
structure CertifiedErfCR where
  fn : Mathri.IR.Fn1D
  theorem_ : String
  sound : ErfSpec64CR fn.run
  noFail : ∀ x, fn.fails x = false

end Mathri.Erf
