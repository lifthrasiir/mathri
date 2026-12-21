/-
The promises of `erfc` (ISO C99), the complementary error function `erfc x = 1 - erf x`
(`FloatLib.Numerics.erfc`).

`erfc` is decreasing from `2` to `0` and positive: every finite input has a finite result, and the
functions return `RN(erfc x)` (or a value within the stated ulps of it). NaN gives NaN, `+∞` gives
`+0`, `-∞` gives `2`, and `±0` give `1`, as in ISO C (Annex F).
-/
module

public import Mathri.F32.Special
public import Mathri.F32.Directed
public import Mathri.F64.Directed
public import Mathri.IR
public import Mathri.F64.EFT
public import FloatLib.Numerics.SpecialFunctions.Erf

@[expose] public section

namespace Mathri.Erfc

open Mathri.F32 FloatLib.Floats

/-- `1` in binary32. -/
def one32 : Binary32 := ExecFloat.Binary.ofNatBits 0x3f800000

/-- `2` in binary32. -/
def two32 : Binary32 := ExecFloat.Binary.ofNatBits 0x40000000

/-- `+0` in binary32. -/
def pzero32 : Binary32 := ExecFloat.Binary.ofNatBits 0

/-- On NaN, `±∞` and `±0`: common to every binary32 promise. -/
def ErfcEnds32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf32 = pzero32 ∧ f ninf32 = two32 ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = one32)

/-- Within `2^p` binary32 ulp of `erfc x`, and the ends. -/
def ErfcSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x →
    Fin32 (f x) ∧ |val (f x) - FloatLib.Numerics.erfc (val x)| ≤
      2 ^ p * ulp (FloatLib.Numerics.erfc (val x))) ∧
  ErfcEnds32 f

/-- Correct rounding: `RN(erfc x)`, and the ends. -/
def ErfcSpec32CR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x →
    Fin32 (f x) ∧
      val (f x) = Formats.BinaryInterchange.Model.roundAt fmt (FloatLib.Numerics.erfc (val x))) ∧
  ErfcEnds32 f

/-- Correct rounding in the mode `m`: on every finite nonzero input the rounding of `erfc x` in `m`
(`F32.IsRound`), and the ends that do not depend on the mode. -/
def ErfcSpec32RM (m : Mode) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → val x ≠ 0 → IsRound m (FloatLib.Numerics.erfc (val x)) (f x)) ∧
  ErfcEnds32 f

/-- A binary32 MathriIR function together with its `ErfcSpec32`. -/
structure CertifiedErfcf where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : ErfcSpec32 fn.run p

/-- A binary32 MathriIR function together with its `ErfcSpec32CR`. -/
structure CertifiedErfcfCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : ErfcSpec32CR fn.run

/-- The interval version: on every finite input a strict enclosure of `erfc x`
(`Mathri.F32.EnclX`: the ends differ only when `erfc x` is no binary32, so that they are its
directed roundings; `[+0, 2^-149]` where `erfc x < 2^-149`), `[1, 1]` at the signed zeros,
`[+0, +0]` at `+∞`, `[2, 2]` at `-∞`, NaN for NaN. -/
def ErfcSpec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → EnclX (f x).1 (f x).2 (FloatLib.Numerics.erfc (val x))) ∧
  f inf32 = (pzero32, pzero32) ∧ f ninf32 = (two32, two32) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = (one32, one32))

/-- A binary32 MathriIR interval function together with its `ErfcSpec32In`. -/
structure CertifiedErfcfIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : ErfcSpec32In fn.run

/-! ## binary64 -/

/-- `erfc` on NaN, `±∞` and `±0`: NaN, `+0`, `2` and `1`. -/
def ErfcEnds64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f (ExecFloat.Binary.ofNatBits 0x7ff0000000000000) = ExecFloat.Binary.ofNatBits 0 ∧
  f (ExecFloat.Binary.ofNatBits 0xfff0000000000000) = ExecFloat.Binary.ofNatBits 0x4000000000000000 ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = ExecFloat.Binary.ofNatBits 0x3ff0000000000000)

/-- Within `2^p` binary64 ulp of `erfc x` on every finite input. -/
def ErfcSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x →
    F64.Fin64 (f x) ∧ |F64.val (f x) - FloatLib.Numerics.erfc (F64.val x)| ≤
      2 ^ p * F64.ulp (FloatLib.Numerics.erfc (F64.val x))) ∧
  ErfcEnds64 f

/-- Correct rounding: `RN(erfc x)` on every finite input. -/
def ErfcSpec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x →
    F64.Fin64 (f x) ∧
      F64.val (f x) = Formats.BinaryInterchange.Model.roundAt F64.fmt (FloatLib.Numerics.erfc (F64.val x))) ∧
  ErfcEnds64 f

/-- A binary64 MathriIR function together with its `ErfcSpec64`. -/
structure CertifiedErfc where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : ErfcSpec64 fn.run p

/-- A binary64 MathriIR function together with its `ErfcSpec64CR`; no run fails. -/
structure CertifiedErfcCR where
  fn : Mathri.IR.Fn1D
  theorem_ : String
  sound : ErfcSpec64CR fn.run
  noFail : ∀ x, fn.fails x = false

/-- The binary64 interval version: on every finite input a strict enclosure of `erfc x`
(`Mathri.F64.EnclX`: the ends differ only when `erfc x` is no binary64, so that they are its
directed roundings; `[+0, 2^-1074]` where `erfc x < 2^-1074`), `[1, 1]` at the signed zeros,
`[+0, +0]` at `+∞`, `[2, 2]` at `-∞`, NaN for NaN. -/
def ErfcSpec64In (f : Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x →
    F64.EnclX (f x).1 (f x).2 (FloatLib.Numerics.erfc (F64.val x))) ∧
  f (ExecFloat.Binary.ofNatBits 0x7ff0000000000000) =
    (ExecFloat.Binary.ofNatBits 0, ExecFloat.Binary.ofNatBits 0) ∧
  f (ExecFloat.Binary.ofNatBits 0xfff0000000000000) =
    (ExecFloat.Binary.ofNatBits 0x4000000000000000,
      ExecFloat.Binary.ofNatBits 0x4000000000000000) ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 →
    f x = (ExecFloat.Binary.ofNatBits 0x3ff0000000000000,
      ExecFloat.Binary.ofNatBits 0x3ff0000000000000))

/-- A binary64 MathriIR interval function together with its `ErfcSpec64In`. -/
structure CertifiedErfcIn where
  fn : Mathri.IR.Fn1DI
  theorem_ : String
  sound : ErfcSpec64In fn.run

end Mathri.Erfc
