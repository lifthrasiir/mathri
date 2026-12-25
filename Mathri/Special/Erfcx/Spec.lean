/-
The promises of `erfcx`, the scaled complementary error function `e^(x²)·erfc x`
(`FloatLib.Numerics.erfcx`), with `erfc x = 1 - erf x`.

`erfcx` is positive and decreasing. It tends to `0` like `1/(x√π)` at `+∞`, so that no binary32 has
a result below `2^-130`, and grows like `2·e^(x²)` at `-∞`: from `erfcx x ≥ 2^128` (binary32,
`x ≤ -9.3824…`) on, the functions return `+∞` in round-to-nearest. Below that, `RN(erfcx x)` is
finite. NaN gives NaN, `+∞` gives `+0`, `-∞` gives `+∞`, and `±0` give `1`. In binary64 the overflow
is from `erfcx x ≥ 2^1024` (`x ≤ -26.6287…`) on, and a result above `x ≈ 2^1021` is subnormal.
-/
module

public import Mathri.F32.Special
public import Mathri.F32.Directed
public import Mathri.F64.EFT
public import Mathri.F64.Special
public import Mathri.IR
public import FloatLib.Numerics.SpecialFunctions.Erfcx

@[expose] public section

namespace Mathri.Special.Erfcx

open Mathri.F32 FloatLib.Floats FloatLib.Numerics

/-- `1` in binary32. -/
def one32 : Binary32 := ExecFloat.Binary.ofNatBits 0x3f800000

/-- On NaN, `±∞` and `±0`: common to every binary32 promise, in every mode. -/
def ErfcxEnds32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf32 = zero32 ∧ f ninf32 = inf32 ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = one32)

/-- Where the result overflows in round-to-nearest. -/
def ErfcxOver32 (f : Binary32 → Binary32) : Prop :=
  ∀ x : Binary32, Fin32 x → 2 ^ 128 ≤ erfcx (val x) → f x = inf32

/-- Within `2^p` binary32 ulp of `erfcx x` where that is below `2^128`, `+∞` from there on, and the
ends. -/
def ErfcxSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → erfcx (val x) < 2 ^ 128 →
    Fin32 (f x) ∧ |val (f x) - erfcx (val x)| ≤ 2 ^ p * ulp (erfcx (val x))) ∧
  ErfcxOver32 f ∧ ErfcxEnds32 f

/-- Correct rounding: `RN(erfcx x)` where `erfcx x < 2^128`, `+∞` from there on, and the ends. -/
def ErfcxSpec32CR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → erfcx (val x) < 2 ^ 128 →
    Fin32 (f x) ∧ val (f x) = Formats.BinaryInterchange.Model.roundAt fmt (erfcx (val x))) ∧
  ErfcxOver32 f ∧ ErfcxEnds32 f

/-- Correct rounding in the mode `m`: on every finite input the rounding of `erfcx x` in `m`
(`F32.IsRound`, overflow included), and the ends. -/
def ErfcxSpec32RM (m : Mode) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → IsRound m (erfcx (val x)) (f x)) ∧ ErfcxEnds32 f

/-- The interval version: on every finite input a strict enclosure of `erfcx x` (`Mathri.F32.EnclX`:
the ends differ only when `erfcx x` is no binary32, so that they are its directed roundings; the
largest finite value and `+∞` where `erfcx x` is above it), `[1, 1]` at the signed zeros,
`[+0, +0]` at `+∞`, `[+∞, +∞]` at `-∞`, NaN for NaN. -/
def ErfcxSpec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → EnclX (f x).1 (f x).2 (erfcx (val x))) ∧
  f inf32 = (zero32, zero32) ∧ f ninf32 = (inf32, inf32) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = (one32, one32))

/-- A binary32 MathriIR function together with its `ErfcxSpec32`. -/
structure CertifiedErfcxf where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : ErfcxSpec32 fn.run p

/-- A binary32 MathriIR function together with its `ErfcxSpec32CR`. -/
structure CertifiedErfcxfCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : ErfcxSpec32CR fn.run

/-- A binary32 MathriIR interval function together with its `ErfcxSpec32In`. -/
structure CertifiedErfcxfIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : ErfcxSpec32In fn.run

/-! ## binary64 -/

/-- On NaN, `±∞` and `±0`: NaN, `+0`, `+∞` and `1`. -/
def ErfcxEnds64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f F64.inf64 = F64.zero64 ∧ f F64.ninf64 = F64.inf64 ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = ExecFloat.Binary.ofNatBits 0x3ff0000000000000)

/-- Within `2^p` binary64 ulp of `erfcx x` where that is below `2^1024`, `+∞` from there on, and the
ends. -/
def ErfcxSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → erfcx (F64.val x) < 2 ^ 1024 →
    F64.Fin64 (f x) ∧ |F64.val (f x) - erfcx (F64.val x)| ≤ 2 ^ p * F64.ulp (erfcx (F64.val x))) ∧
  (∀ x : Binary64, F64.Fin64 x → 2 ^ 1024 ≤ erfcx (F64.val x) → f x = F64.inf64) ∧
  ErfcxEnds64 f

/-- A binary64 MathriIR function together with its `ErfcxSpec64`. -/
structure CertifiedErfcx where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : ErfcxSpec64 fn.run p

end Mathri.Special.Erfcx
