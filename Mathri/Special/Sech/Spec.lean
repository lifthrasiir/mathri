/-
The promises of `sech`, `csch` and `coth`, the reciprocals of `cosh`, `sinh` and `tanh`.

`sech` is finite everywhere: `1` at `±0`, `+0` at `±∞`. `csch` and `coth` have a pole at `0`: `+0`
gives `+∞` and `-0` gives `-∞`. Next to the pole they leave the finite range: where `|f(x)|` is at
least `2^128 - 2^103`, the midpoint of the largest binary32 and `2^128`, from which IEEE 754's
rounding to nearest overflows, they return `±∞` (binary32: exactly for `|x| ≤ 2^-128`). `±∞` give
`±0` (`csch`) and `±1` (`coth`), the limits. NaN gives NaN.

The binary64 functions have the same promises (`SechSpec64`, `CschSpec64`, `CothSpec64`), with the
threshold `2^1024 - 2^970` (`|x| ≤ 2^-1024`).
-/
module

public import Mathri.Sinh.Spec
public import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.Sech

open Mathri.F32 FloatLib.Floats

/-- `sech v = 1/cosh v`. -/
noncomputable def sechR (v : ℝ) : ℝ := (Real.cosh v)⁻¹

/-- `csch v = 1/sinh v`. -/
noncomputable def cschR (v : ℝ) : ℝ := (Real.sinh v)⁻¹

/-- `coth v = 1/tanh v`. -/
noncomputable def cothR (v : ℝ) : ℝ := (Real.tanh v)⁻¹

/-! ## binary32 -/

/-- `-0` in binary32. -/
def nzero32 : Binary32 := ExecFloat.Binary.ofNatBits 0x80000000

/-- `sechf` on `±∞` and NaN. -/
def SechEnds32 (f : Binary32 → Binary32) : Prop :=
  f inf32 = zero32 ∧ f ninf32 = zero32 ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary32 ulp of `sech x` on every finite input. -/
def SechSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x →
    Fin32 (f x) ∧ |val (f x) - sechR (val x)| ≤ 2 ^ p * ulp (sechR (val x))) ∧
  SechEnds32 f

/-- Correct rounding: `RN(sech x)` on every finite input. -/
def SechSpec32CR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x →
    Fin32 (f x) ∧ val (f x) = Formats.BinaryInterchange.Model.roundAt fmt (sechR (val x))) ∧
  SechEnds32 f

/-- An odd function `F` with a pole at `0` and the limits `e`, `e'` at `+∞`, `-∞`: past the overflow
threshold, on `±0`, `±∞` and NaN. -/
def PoleEnds32 (F : ℝ → ℝ) (e e' : Binary32) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → val x ≠ 0 → 2 ^ 128 - 2 ^ 103 ≤ F (val x) → f x = inf32) ∧
  (∀ x : Binary32, Fin32 x → val x ≠ 0 → F (val x) ≤ -(2 ^ 128 - 2 ^ 103) → f x = ninf32) ∧
  f zero32 = inf32 ∧ f nzero32 = ninf32 ∧ f inf32 = e ∧ f ninf32 = e' ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary32 ulp of `F x` on every finite `x ≠ 0` with `|F x|` below the overflow
threshold, and the ends. -/
def PoleSpec32 (F : ℝ → ℝ) (e e' : Binary32) (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → val x ≠ 0 → |F (val x)| < 2 ^ 128 - 2 ^ 103 →
    Fin32 (f x) ∧ |val (f x) - F (val x)| ≤ 2 ^ p * ulp (F (val x))) ∧
  PoleEnds32 F e e' f

/-- Correct rounding: `RN(F x)` on every finite `x ≠ 0` with `|F x|` below the overflow threshold,
and the ends. -/
def PoleSpec32CR (F : ℝ → ℝ) (e e' : Binary32) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → val x ≠ 0 → |F (val x)| < 2 ^ 128 - 2 ^ 103 →
    Fin32 (f x) ∧ val (f x) = Formats.BinaryInterchange.Model.roundAt fmt (F (val x))) ∧
  PoleEnds32 F e e' f

/-- `cschf` within `2^p` ulp; `±∞` give `±0`. -/
abbrev CschSpec32 := PoleSpec32 cschR zero32 nzero32

/-- `cschf` correctly rounded; `±∞` give `±0`. -/
abbrev CschSpec32CR := PoleSpec32CR cschR zero32 nzero32

/-- `cothf` within `2^p` ulp; `±∞` give `±1`. -/
abbrev CothSpec32 := PoleSpec32 cothR Sinh.one32 Sinh.none32

/-- `cothf` correctly rounded; `±∞` give `±1`. -/
abbrev CothSpec32CR := PoleSpec32CR cothR Sinh.one32 Sinh.none32

/-- The interval version of `sechf`: on every finite input a strict enclosure of `sech x`
(`Mathri.F32.EnclX`; `[1, 1]` at `±0`), `[+0, +0]` at `±∞`, NaN for NaN. -/
def SechSpec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → EnclX (f x).1 (f x).2 (sechR (val x))) ∧
  f inf32 = (zero32, zero32) ∧ f ninf32 = (zero32, zero32) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true)

/-- The interval version of an odd function `F` with a pole at `0`: on every finite `x ≠ 0` a strict
enclosure of `F x` (`Mathri.F32.EnclX`; `[largest finite, +∞]` past it, negated and swapped for the
negative ones), `[±∞, ±∞]` at `±0`, `[e, e]` and `[e', e']` at `+∞` and `-∞`, NaN for NaN. -/
def PoleSpec32In (F : ℝ → ℝ) (e e' : Binary32) (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → val x ≠ 0 → EnclX (f x).1 (f x).2 (F (val x))) ∧
  f zero32 = (inf32, inf32) ∧ f nzero32 = (ninf32, ninf32) ∧
  f inf32 = (e, e) ∧ f ninf32 = (e', e') ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true)

/-- The interval version of `cschf`. -/
abbrev CschSpec32In := PoleSpec32In cschR zero32 nzero32

/-- The interval version of `cothf`. -/
abbrev CothSpec32In := PoleSpec32In cothR Sinh.one32 Sinh.none32

/-- A binary32 MathriIR function together with its `SechSpec32CR`. -/
structure CertifiedSechfCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : SechSpec32CR fn.run

/-- A binary32 MathriIR function together with its `CschSpec32CR`. -/
structure CertifiedCschfCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : CschSpec32CR fn.run

/-- A binary32 MathriIR function together with its `CothSpec32CR`. -/
structure CertifiedCothfCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : CothSpec32CR fn.run

/-- A binary32 MathriIR interval function together with its `SechSpec32In`. -/
structure CertifiedSechfIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : SechSpec32In fn.run

/-- A binary32 MathriIR interval function together with its `CschSpec32In`. -/
structure CertifiedCschfIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : CschSpec32In fn.run

/-- A binary32 MathriIR interval function together with its `CothSpec32In`. -/
structure CertifiedCothfIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : CothSpec32In fn.run

/-! ## binary64 -/

/-- `-0` in binary64. -/
def nzero64 : Binary64 := ExecFloat.Binary.ofNatBits 0x8000000000000000

/-- `sech` within `2^p` binary64 ulp of `sech x` on every finite input; `±∞` give `+0`, NaN NaN. -/
def SechSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x →
    F64.Fin64 (f x) ∧ |F64.val (f x) - sechR (F64.val x)| ≤ 2 ^ p * F64.ulp (sechR (F64.val x))) ∧
  f F64.inf64 = F64.d64 0 ∧ f F64.ninf64 = F64.d64 0 ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- An odd function `F` with a pole at `0` and the limits `e`, `e'` at `+∞`, `-∞` (binary64), within
`2^p` ulp of `F x` on every finite `x ≠ 0` with `|F x| < 2^1024 - 2^970`, the overflow threshold of
rounding to nearest; past it and at `±0`, `±∞`. -/
def PoleSpec64 (F : ℝ → ℝ) (e e' : Binary64) (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.val x ≠ 0 → |F (F64.val x)| < 2 ^ 1024 - 2 ^ 970 →
    F64.Fin64 (f x) ∧ |F64.val (f x) - F (F64.val x)| ≤ 2 ^ p * F64.ulp (F (F64.val x))) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x ≠ 0 → 2 ^ 1024 - 2 ^ 970 ≤ F (F64.val x) →
    f x = F64.inf64) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x ≠ 0 → F (F64.val x) ≤ -(2 ^ 1024 - 2 ^ 970) →
    f x = F64.ninf64) ∧
  f (F64.d64 0) = F64.inf64 ∧ f nzero64 = F64.ninf64 ∧ f F64.inf64 = e ∧ f F64.ninf64 = e' ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- `csch` within `2^p` ulp; `±∞` give `±0`. -/
abbrev CschSpec64 := PoleSpec64 cschR (F64.d64 0) nzero64

/-- `coth` within `2^p` ulp; `±∞` give `±1`. -/
abbrev CothSpec64 := PoleSpec64 cothR Sinh.one64 Sinh.none64

/-- A binary64 MathriIR function together with its `SechSpec64`. -/
structure CertifiedSech where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : SechSpec64 fn.run p

/-- A binary64 MathriIR function together with its `CschSpec64`. -/
structure CertifiedCsch where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : CschSpec64 fn.run p

/-- A binary64 MathriIR function together with its `CothSpec64`. -/
structure CertifiedCoth where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : CothSpec64 fn.run p

end Mathri.Special.Sech
