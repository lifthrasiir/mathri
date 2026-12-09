/-
The promises of `sinh`, `cosh` and `tanh`.

`sinh` and `cosh` leave the finite range: where `|sinh x|` or `cosh x` is at least `2^128` (binary32),
it lies above the largest finite value and half its ulp, and the functions return `±∞` there, as
`RN` does under IEEE 754. Below, they return `RN(F(x))` (or a value within the stated ulps of
`F(x)`); no binary32 `x` has `F(x)` between the overflow threshold `2^128 - 2^103` and `2^128`.
`tanh` is finite everywhere. NaN gives NaN; `±∞` give `±∞` (`sinh`), `+∞` (`cosh`) and `±1`
(`tanh`), the limits; the odd functions return `±0` on `±0`.
-/
import Mathri.Exp2.Spec

namespace Mathri.Sinh

open Mathri.F32 FloatLib.Floats
open Mathri.Exp2 (inf32 ninf32)

/-- `1` in binary32. -/
def one32 : Binary32 := ExecFloat.Binary.ofNatBits 0x3f800000

/-- `-1` in binary32. -/
def none32 : Binary32 := ExecFloat.Binary.ofNatBits 0xbf800000

/-- NaN gives NaN, and `±0` give `±0`. -/
def OddEnds32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = x)

/-- `sinhf` past the overflow threshold, on NaN, `±∞` and `±0`. -/
def SinhEnds32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → 2 ^ 128 ≤ Real.sinh (val x) → f x = inf32) ∧
  (∀ x : Binary32, Fin32 x → Real.sinh (val x) ≤ -2 ^ 128 → f x = ninf32) ∧
  f inf32 = inf32 ∧ f ninf32 = ninf32 ∧ OddEnds32 f

/-- Within `2^p` binary32 ulp of `sinh x` where `|sinh x| < 2^128`. -/
def SinhSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → |Real.sinh (val x)| < 2 ^ 128 →
    Fin32 (f x) ∧ |val (f x) - Real.sinh (val x)| ≤ 2 ^ p * ulp (Real.sinh (val x))) ∧
  SinhEnds32 f

/-- Correct rounding: `RN(sinh x)` where `|sinh x| < 2^128`. -/
def SinhSpec32CR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → |Real.sinh (val x)| < 2 ^ 128 →
    Fin32 (f x) ∧ val (f x) = Formats.BinaryInterchange.Model.roundAt fmt (Real.sinh (val x))) ∧
  SinhEnds32 f

/-- `coshf` past the overflow threshold, on NaN and `±∞`. -/
def CoshEnds32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → 2 ^ 128 ≤ Real.cosh (val x) → f x = inf32) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf32 = inf32 ∧ f ninf32 = inf32

/-- Within `2^p` binary32 ulp of `cosh x` where `cosh x < 2^128`. -/
def CoshSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → Real.cosh (val x) < 2 ^ 128 →
    Fin32 (f x) ∧ |val (f x) - Real.cosh (val x)| ≤ 2 ^ p * ulp (Real.cosh (val x))) ∧
  CoshEnds32 f

/-- Correct rounding: `RN(cosh x)` where `cosh x < 2^128`. -/
def CoshSpec32CR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → Real.cosh (val x) < 2 ^ 128 →
    Fin32 (f x) ∧ val (f x) = Formats.BinaryInterchange.Model.roundAt fmt (Real.cosh (val x))) ∧
  CoshEnds32 f

/-- `tanhf` on NaN, `±∞` and `±0`. -/
def TanhEnds32 (f : Binary32 → Binary32) : Prop :=
  f inf32 = one32 ∧ f ninf32 = none32 ∧ OddEnds32 f

/-- Within `2^p` binary32 ulp of `tanh x` on every finite input. -/
def TanhSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x →
    Fin32 (f x) ∧ |val (f x) - Real.tanh (val x)| ≤ 2 ^ p * ulp (Real.tanh (val x))) ∧
  TanhEnds32 f

/-- Correct rounding: `RN(tanh x)` on every finite input. -/
def TanhSpec32CR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x →
    Fin32 (f x) ∧ val (f x) = Formats.BinaryInterchange.Model.roundAt fmt (Real.tanh (val x))) ∧
  TanhEnds32 f

/-- A binary32 MathriIR function together with its `SinhSpec32`. -/
structure CertifiedSinhf where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : SinhSpec32 fn.run p

structure CertifiedSinhfCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : SinhSpec32CR fn.run

structure CertifiedCoshf where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : CoshSpec32 fn.run p

structure CertifiedCoshfCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : CoshSpec32CR fn.run

structure CertifiedTanhf where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : TanhSpec32 fn.run p

structure CertifiedTanhfCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : TanhSpec32CR fn.run

end Mathri.Sinh
