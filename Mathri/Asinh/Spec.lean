/-
The promises of `asinh`, `acosh` and `atanh`.

`asinh` is defined everywhere and finite on finite inputs; `±∞` give `±∞`. `acosh` is defined from
`1` up: `+∞` gives `+∞`, and every input below `1`, `-∞` included, gives a NaN. `atanh` is defined
on `(-1, 1)`: `±1` give `±∞`, the poles, and every input outside `[-1, 1]`, `±∞` included, gives a
NaN. NaN gives NaN, and the odd functions (`asinh`, `atanh`) return `±0` on `±0`, as in ISO C.
-/
module

public import Mathri.Sinh.Spec
public import Mathri.F32.Directed

@[expose] public section

namespace Mathri.Asinh

open Mathri.F32 FloatLib.Floats
open Mathri.Sinh (OddEnds32)

/-- `asinhf` on NaN, `±∞` and `±0`. -/
def AsinhEnds32 (f : Binary32 → Binary32) : Prop :=
  f inf32 = inf32 ∧ f ninf32 = ninf32 ∧ OddEnds32 f

/-- Within `2^p` binary32 ulp of `arsinh x` on every finite input. -/
def AsinhSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x →
    Fin32 (f x) ∧ |val (f x) - Real.arsinh (val x)| ≤ 2 ^ p * ulp (Real.arsinh (val x))) ∧
  AsinhEnds32 f

/-- Correct rounding: `RN(arsinh x)` on every finite input. -/
def AsinhSpec32CR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x →
    Fin32 (f x) ∧ val (f x) = Formats.BinaryInterchange.Model.roundAt fmt (Real.arsinh (val x))) ∧
  AsinhEnds32 f

/-- `acoshf` off its domain, on NaN and `+∞`: a NaN on every input that is neither `+∞` nor a
finite one at least `1`. -/
def AcoshEnds32 (f : Binary32 → Binary32) : Prop :=
  f inf32 = inf32 ∧
  ∀ x : Binary32, ¬ (Fin32 x ∧ 1 ≤ val x) → x ≠ inf32 → ExecFloat.Binary.isNaN (f x) = true

/-- Within `2^p` binary32 ulp of `arcosh x` on every finite input of `[1, ∞)`. -/
def AcoshSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → 1 ≤ val x →
    Fin32 (f x) ∧ |val (f x) - Real.arcosh (val x)| ≤ 2 ^ p * ulp (Real.arcosh (val x))) ∧
  AcoshEnds32 f

/-- Correct rounding: `RN(arcosh x)` on every finite input of `[1, ∞)`. -/
def AcoshSpec32CR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → 1 ≤ val x →
    Fin32 (f x) ∧ val (f x) = Formats.BinaryInterchange.Model.roundAt fmt (Real.arcosh (val x))) ∧
  AcoshEnds32 f

/-- `atanhf` at the poles, off its domain, on NaN and `±0`. -/
def AtanhEnds32 (f : Binary32 → Binary32) : Prop :=
  f (ExecFloat.Binary.ofNatBits 0x3f800000) = inf32 ∧
  f (ExecFloat.Binary.ofNatBits 0xbf800000) = ninf32 ∧
  (∀ x : Binary32, ¬ (Fin32 x ∧ |val x| ≤ 1) → ExecFloat.Binary.isNaN (f x) = true) ∧
  OddEnds32 f

/-- Within `2^p` binary32 ulp of `artanh x` on every finite input of `(-1, 1)`. -/
def AtanhSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → |val x| < 1 →
    Fin32 (f x) ∧ |val (f x) - Real.artanh (val x)| ≤ 2 ^ p * ulp (Real.artanh (val x))) ∧
  AtanhEnds32 f

/-- Correct rounding: `RN(artanh x)` on every finite input of `(-1, 1)`. -/
def AtanhSpec32CR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → |val x| < 1 →
    Fin32 (f x) ∧ val (f x) = Formats.BinaryInterchange.Model.roundAt fmt (Real.artanh (val x))) ∧
  AtanhEnds32 f

/-- A binary32 MathriIR function together with its `AsinhSpec32`. -/
structure CertifiedAsinhf where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : AsinhSpec32 fn.run p

structure CertifiedAsinhfCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : AsinhSpec32CR fn.run

structure CertifiedAcoshf where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : AcoshSpec32 fn.run p

structure CertifiedAcoshfCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : AcoshSpec32CR fn.run

structure CertifiedAtanhf where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : AtanhSpec32 fn.run p

structure CertifiedAtanhfCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : AtanhSpec32CR fn.run

/-- The interval version of `asinhf`: on every finite input a strict enclosure of `arsinh x`
(`Mathri.F32.EnclX`), `[x, x]` at the signed zeros and at `±∞`, NaN for NaN. -/
def AsinhSpec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → EnclX (f x).1 (f x).2 (Real.arsinh (val x))) ∧
  f inf32 = (inf32, inf32) ∧ f ninf32 = (ninf32, ninf32) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = (x, x))

/-- The interval version of `acoshf`: on every finite input at least `1` a strict enclosure of
`arcosh x`, `[+∞, +∞]` at `+∞`, NaN elsewhere. -/
def AcoshSpec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → 1 ≤ val x → EnclX (f x).1 (f x).2 (Real.arcosh (val x))) ∧
  f inf32 = (inf32, inf32) ∧
  (∀ x : Binary32, ¬ (Fin32 x ∧ 1 ≤ val x) → x ≠ inf32 →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true)

/-- The interval version of `atanhf`: on every finite input of `(-1, 1)` a strict enclosure of
`artanh x`, `[x, x]` at the signed zeros, `[±∞, ±∞]` at `±1`, NaN outside `[-1, 1]`. -/
def AtanhSpec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → |val x| < 1 → EnclX (f x).1 (f x).2 (Real.artanh (val x))) ∧
  f (ExecFloat.Binary.ofNatBits 0x3f800000) = (inf32, inf32) ∧
  f (ExecFloat.Binary.ofNatBits 0xbf800000) = (ninf32, ninf32) ∧
  (∀ x : Binary32, ¬ (Fin32 x ∧ |val x| ≤ 1) →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = (x, x))

/-- A binary32 MathriIR interval function together with its `AsinhSpec32In`. -/
structure CertifiedAsinhfIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : AsinhSpec32In fn.run

/-- A binary32 MathriIR interval function together with its `AcoshSpec32In`. -/
structure CertifiedAcoshfIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : AcoshSpec32In fn.run

/-- A binary32 MathriIR interval function together with its `AtanhSpec32In`. -/
structure CertifiedAtanhfIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : AtanhSpec32In fn.run

/-! ## binary64 -/

/-- `asinh` on NaN, `±∞` and `±0`. -/
def AsinhEnds64 (f : Binary64 → Binary64) : Prop :=
  f Mathri.F64.inf64 = Mathri.F64.inf64 ∧ f Mathri.F64.ninf64 = Mathri.F64.ninf64 ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = x)

/-- Within `2^p` binary64 ulp of `arsinh x` on every finite input. -/
def AsinhSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x →
    F64.Fin64 (f x) ∧
      |F64.val (f x) - Real.arsinh (F64.val x)| ≤ 2 ^ p * F64.ulp (Real.arsinh (F64.val x))) ∧
  AsinhEnds64 f

/-- Correct rounding: `RN(arsinh x)` on every finite input. -/
def AsinhSpec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x →
    F64.Fin64 (f x) ∧
      F64.val (f x) = Formats.BinaryInterchange.Model.roundAt F64.fmt (Real.arsinh (F64.val x))) ∧
  AsinhEnds64 f

/-- A binary64 MathriIR function together with its `AsinhSpec64`. -/
structure CertifiedAsinh where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : AsinhSpec64 fn.run p

structure CertifiedAsinhCR where
  fn : Mathri.IR.Fn1D
  theorem_ : String
  sound : AsinhSpec64CR fn.run

/-- `acosh` off its domain, on NaN and `+∞`: a NaN on every input that is neither `+∞` nor a
finite one at least `1`. -/
def AcoshEnds64 (f : Binary64 → Binary64) : Prop :=
  f Mathri.F64.inf64 = Mathri.F64.inf64 ∧
  ∀ x : Binary64, ¬ (F64.Fin64 x ∧ 1 ≤ F64.val x) → x ≠ Mathri.F64.inf64 →
    ExecFloat.Binary.isNaN (f x) = true

/-- Within `2^p` binary64 ulp of `arcosh x` on every finite input of `[1, ∞)`. -/
def AcoshSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → 1 ≤ F64.val x →
    F64.Fin64 (f x) ∧
      |F64.val (f x) - Real.arcosh (F64.val x)| ≤ 2 ^ p * F64.ulp (Real.arcosh (F64.val x))) ∧
  AcoshEnds64 f

/-- Correct rounding: `RN(arcosh x)` on every finite input of `[1, ∞)`. -/
def AcoshSpec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → 1 ≤ F64.val x →
    F64.Fin64 (f x) ∧
      F64.val (f x) = Formats.BinaryInterchange.Model.roundAt F64.fmt (Real.arcosh (F64.val x))) ∧
  AcoshEnds64 f

/-- A binary64 MathriIR function together with its `AcoshSpec64`. -/
structure CertifiedAcosh where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : AcoshSpec64 fn.run p

structure CertifiedAcoshCR where
  fn : Mathri.IR.Fn1D
  theorem_ : String
  sound : AcoshSpec64CR fn.run

/-- `atanh` at the poles, off its domain, on NaN and `±0`: `±∞` on `±1`, a NaN on every input
that is not a finite one of `[-1, 1]`. -/
def AtanhEnds64 (f : Binary64 → Binary64) : Prop :=
  f (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) = Mathri.F64.inf64 ∧
  f (ExecFloat.Binary.ofNatBits 0xbff0000000000000) = Mathri.F64.ninf64 ∧
  (∀ x : Binary64, ¬ (F64.Fin64 x ∧ |F64.val x| ≤ 1) → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = x)

/-- Within `2^p` binary64 ulp of `artanh x` on every finite input of `(-1, 1)`. -/
def AtanhSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → |F64.val x| < 1 →
    F64.Fin64 (f x) ∧
      |F64.val (f x) - Real.artanh (F64.val x)| ≤ 2 ^ p * F64.ulp (Real.artanh (F64.val x))) ∧
  AtanhEnds64 f

/-- Correct rounding: `RN(artanh x)` on every finite input of `(-1, 1)`. -/
def AtanhSpec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → |F64.val x| < 1 →
    F64.Fin64 (f x) ∧
      F64.val (f x) = Formats.BinaryInterchange.Model.roundAt F64.fmt (Real.artanh (F64.val x))) ∧
  AtanhEnds64 f

/-- A binary64 MathriIR function together with its `AtanhSpec64`. -/
structure CertifiedAtanh where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : AtanhSpec64 fn.run p

structure CertifiedAtanhCR where
  fn : Mathri.IR.Fn1D
  theorem_ : String
  sound : AtanhSpec64CR fn.run

/-- `artanh` is odd, on all of `ℝ`. -/
theorem artanh_odd (t : ℝ) : Real.artanh (-t) = -Real.artanh t := by
  unfold Real.artanh
  rw [show (1 + -t) / (1 - -t) = ((1 + t) / (1 - t))⁻¹ by rw [inv_div]; ring_nf, Real.sqrt_inv,
    Real.log_inv]

end Mathri.Asinh
