/-
The promises of `sinh`, `cosh` and `tanh`.

`sinh` and `cosh` leave the finite range: where `|sinh x|` or `cosh x` is at least `2^128` (binary32),
it lies above the largest finite value and half its ulp, and the functions return `±∞` there, as
`RN` does under IEEE 754. Below, they return `RN(F(x))` (or a value within the stated ulps of
`F(x)`); no binary32 `x` has `F(x)` between the overflow threshold `2^128 - 2^103` and `2^128`.
`tanh` is finite everywhere. NaN gives NaN; `±∞` give `±∞` (`sinh`), `+∞` (`cosh`) and `±1`
(`tanh`), the limits; the odd functions return `±0` on `±0`.

The binary64 `sinh`, `cosh` and `tanh` have the same promises, with `2^1024` for `2^128`
(`SinhSpec64`, `CoshSpec64`, `TanhSpec64`).
-/
module

public import Mathri.Exp2.Spec
public import Mathri.F32.Directed

@[expose] public section

namespace Mathri.Sinh

open Mathri.F32 FloatLib.Floats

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

/-- The interval version of `sinhf`: on every finite input a strict enclosure of `sinh x`
(`Mathri.F32.EnclX`; `[largest finite, +∞]` where `sinh x ≥ 2^128`, negated and swapped for the
negative ones), `[x, x]` at the signed zeros and at `±∞`, NaN for NaN. -/
def SinhSpec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → EnclX (f x).1 (f x).2 (Real.sinh (val x))) ∧
  f inf32 = (inf32, inf32) ∧ f ninf32 = (ninf32, ninf32) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = (x, x))

/-- The interval version of `coshf`: on every finite input a strict enclosure of `cosh x`
(`[largest finite, +∞]` where `cosh x ≥ 2^128`), `[+∞, +∞]` at `±∞`, NaN for NaN. -/
def CoshSpec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → EnclX (f x).1 (f x).2 (Real.cosh (val x))) ∧
  f inf32 = (inf32, inf32) ∧ f ninf32 = (inf32, inf32) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true)

/-- The interval version of `tanhf`: on every finite input a strict enclosure of `tanh x`, `[x, x]`
at the signed zeros, `[±1, ±1]` at `±∞`, NaN for NaN. -/
def TanhSpec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → EnclX (f x).1 (f x).2 (Real.tanh (val x))) ∧
  f inf32 = (one32, one32) ∧ f ninf32 = (none32, none32) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = (x, x))

/-- A binary32 MathriIR interval function together with its `SinhSpec32In`. -/
structure CertifiedSinhfIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : SinhSpec32In fn.run

/-- A binary32 MathriIR interval function together with its `CoshSpec32In`. -/
structure CertifiedCoshfIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : CoshSpec32In fn.run

/-- A binary32 MathriIR interval function together with its `TanhSpec32In`. -/
structure CertifiedTanhfIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : TanhSpec32In fn.run

/-! ## binary64 -/

/-- `cosh` past the overflow threshold, on NaN and `±∞` (binary64). -/
def CoshEnds64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → 2 ^ 1024 ≤ Real.cosh (F64.val x) → f x = F64.inf64) ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f F64.inf64 = F64.inf64 ∧ f F64.ninf64 = F64.inf64

/-- Within `2^p` binary64 ulp of `cosh x` where `cosh x < 2^1024`. -/
def CoshSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → Real.cosh (F64.val x) < 2 ^ 1024 →
    F64.Fin64 (f x) ∧
      |F64.val (f x) - Real.cosh (F64.val x)| ≤ 2 ^ p * F64.ulp (Real.cosh (F64.val x))) ∧
  CoshEnds64 f

/-- Correct rounding: `RN(cosh x)` where `cosh x < 2^1024`. -/
def CoshSpec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → Real.cosh (F64.val x) < 2 ^ 1024 →
    F64.Fin64 (f x) ∧
      F64.val (f x) = Formats.BinaryInterchange.Model.roundAt F64.fmt (Real.cosh (F64.val x))) ∧
  CoshEnds64 f

/-- A binary64 MathriIR function together with its `CoshSpec64`. -/
structure CertifiedCosh where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : CoshSpec64 fn.run p

structure CertifiedCoshCR where
  fn : Mathri.IR.Fn1D
  theorem_ : String
  sound : CoshSpec64CR fn.run

/-- `sinh` past the overflow threshold, on NaN, `±∞` and `±0` (binary64). -/
def SinhEnds64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → 2 ^ 1024 ≤ Real.sinh (F64.val x) → f x = F64.inf64) ∧
  (∀ x : Binary64, F64.Fin64 x → Real.sinh (F64.val x) ≤ -2 ^ 1024 → f x = F64.ninf64) ∧
  f F64.inf64 = F64.inf64 ∧ f F64.ninf64 = F64.ninf64 ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = x)

/-- Within `2^p` binary64 ulp of `sinh x` where `|sinh x| < 2^1024`. -/
def SinhSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → |Real.sinh (F64.val x)| < 2 ^ 1024 →
    F64.Fin64 (f x) ∧
      |F64.val (f x) - Real.sinh (F64.val x)| ≤ 2 ^ p * F64.ulp (Real.sinh (F64.val x))) ∧
  SinhEnds64 f

/-- Correct rounding: `RN(sinh x)` where `|sinh x| < 2^1024`. -/
def SinhSpec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → |Real.sinh (F64.val x)| < 2 ^ 1024 →
    F64.Fin64 (f x) ∧
      F64.val (f x) = Formats.BinaryInterchange.Model.roundAt F64.fmt (Real.sinh (F64.val x))) ∧
  SinhEnds64 f

/-- A binary64 MathriIR function together with its `SinhSpec64`. -/
structure CertifiedSinh where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : SinhSpec64 fn.run p

structure CertifiedSinhCR where
  fn : Mathri.IR.Fn1D
  theorem_ : String
  sound : SinhSpec64CR fn.run

/-- `1` in binary64. -/
def one64 : Binary64 := ExecFloat.Binary.ofNatBits 0x3ff0000000000000

/-- `-1` in binary64. -/
def none64 : Binary64 := ExecFloat.Binary.ofNatBits 0xbff0000000000000

/-- `tanh` on NaN, `±∞` and `±0` (binary64). -/
def TanhEnds64 (f : Binary64 → Binary64) : Prop :=
  f F64.inf64 = one64 ∧ f F64.ninf64 = none64 ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = x)

/-- Within `2^p` binary64 ulp of `tanh x` on every finite input. -/
def TanhSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x →
    F64.Fin64 (f x) ∧
      |F64.val (f x) - Real.tanh (F64.val x)| ≤ 2 ^ p * F64.ulp (Real.tanh (F64.val x))) ∧
  TanhEnds64 f

/-- Correct rounding: `RN(tanh x)` on every finite input. -/
def TanhSpec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x →
    F64.Fin64 (f x) ∧
      F64.val (f x) = Formats.BinaryInterchange.Model.roundAt F64.fmt (Real.tanh (F64.val x))) ∧
  TanhEnds64 f

/-- A binary64 MathriIR function together with its `TanhSpec64`. -/
structure CertifiedTanh where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : TanhSpec64 fn.run p

structure CertifiedTanhCR where
  fn : Mathri.IR.Fn1D
  theorem_ : String
  sound : TanhSpec64CR fn.run

end Mathri.Sinh
