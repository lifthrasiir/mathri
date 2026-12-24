/-
The promises of `lgamma` (ISO C99): `log |Γ(x)|` (`Real.log |Real.Gamma x|`), without the sign of
`Γ(x)` (no `signgam`).

ISO C (Annex F, F.10.5.3) gives `+0` at `1` and `2`, `+∞` at `±0` and at the negative integers
(divide-by-zero, poles), `+∞` at `±∞`, and NaN at NaN. Every other finite input `x` has the rounding
of `log |Γ(x)|` (or a value within the stated ulps of it); from `x = 0x1.895f1cp121` on the value
exceeds the largest finite binary32 (binary64: from about `x = 2^1014`), and the functions give
`+∞` or that value, as the rounding modes of IEEE 754 do. `log |Γ(x)|` is never below `-0.13`, so
it never overflows downward.
-/
module

public import Mathri.Tgamma.Spec
public import Mathri.Pow.Spec
public import Mathri.F32.Directed

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F32 FloatLib.Floats
open Mathri.Tgamma (Reg Ovf nzero32)

/-- `1` and `2` in binary32. -/
def one32 : Binary32 := ExecFloat.Binary.ofNatBits 0x3f800000
def two32 : Binary32 := ExecFloat.Binary.ofNatBits 0x40000000

/-- `log |Γ(x)|`. -/
noncomputable def lgam (x : ℝ) : ℝ := Real.log |Real.Gamma x|

/-- The poles, the zeros `1` and `2`, NaN and `±∞`: common to every binary32 promise. -/
def LgammaEnds32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f zero32 = inf32 ∧ f nzero32 = inf32 ∧ f inf32 = inf32 ∧ f ninf32 = inf32 ∧
  f one32 = zero32 ∧ f two32 = zero32 ∧
  (∀ x : Binary32, Fin32 x → ∀ n : ℕ, 0 < n → val x = -(n : ℝ) → f x = inf32)

/-- Within `2^p` binary32 ulp of `log |Γ(x)|` up to the largest finite binary32, an overflow past
it, and the ends. -/
def LgammaSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → Reg (val x) →
    (|lgam (val x)| ≤ maxR →
      Fin32 (f x) ∧ |val (f x) - lgam (val x)| ≤ 2 ^ p * ulp (lgam (val x))) ∧
    (maxR < |lgam (val x)| → Ovf (lgam (val x)) (f x))) ∧
  LgammaEnds32 f

/-- Correct rounding in the mode `m` on every input without a pole (`F32.IsRound`: the overflow
included), and the ends. -/
def LgammaSpec32RM (m : Mode) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → Reg (val x) → IsRound m (lgam (val x)) (f x)) ∧
  LgammaEnds32 f

/-- Correct rounding: `RN(log |Γ(x)|)`. -/
abbrev LgammaSpec32CR (f : Binary32 → Binary32) : Prop := LgammaSpec32RM .nearest f

/-- A binary32 MathriIR function together with its `LgammaSpec32`. -/
structure CertifiedLgammaf where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : LgammaSpec32 fn.run p

/-- A binary32 MathriIR function together with its `LgammaSpec32CR`. -/
structure CertifiedLgammafCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : LgammaSpec32CR fn.run

/-- The interval version of `lgammaf`: on every finite input without a pole a strict enclosure of
`log |Γ(x)|` (`Mathri.F32.EnclX`; `[max finite, +∞]` from the overflow threshold up, `[+0, +0]` at
`1` and `2`), `[+∞, +∞]` at `±0`, the negative integers and `±∞`, NaN for NaN. -/
def LgammaSpec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → Reg (val x) → EnclX (f x).1 (f x).2 (lgam (val x))) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  f zero32 = (inf32, inf32) ∧ f nzero32 = (inf32, inf32) ∧ f inf32 = (inf32, inf32) ∧
  f ninf32 = (inf32, inf32) ∧
  (∀ x : Binary32, Fin32 x → ∀ n : ℕ, 0 < n → val x = -(n : ℝ) → f x = (inf32, inf32))

/-- A binary32 MathriIR interval function together with its `LgammaSpec32In`. -/
structure CertifiedLgammafIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : LgammaSpec32In fn.run

/-! ## binary64 -/

/-- The poles, the zeros `1` and `2`, NaN and `±∞`: common to every binary64 promise. -/
def LgammaEnds64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f (ExecFloat.Binary.ofNatBits 0) = ExecFloat.Binary.ofNatBits 0x7ff0000000000000 ∧
  f (ExecFloat.Binary.ofNatBits 0x8000000000000000) =
    ExecFloat.Binary.ofNatBits 0x7ff0000000000000 ∧
  f (ExecFloat.Binary.ofNatBits 0x7ff0000000000000) =
    ExecFloat.Binary.ofNatBits 0x7ff0000000000000 ∧
  f (ExecFloat.Binary.ofNatBits 0xfff0000000000000) =
    ExecFloat.Binary.ofNatBits 0x7ff0000000000000 ∧
  f (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) = ExecFloat.Binary.ofNatBits 0 ∧
  f (ExecFloat.Binary.ofNatBits 0x4000000000000000) = ExecFloat.Binary.ofNatBits 0 ∧
  (∀ x : Binary64, F64.Fin64 x → ∀ n : ℕ, 0 < n → F64.val x = -(n : ℝ) →
    f x = ExecFloat.Binary.ofNatBits 0x7ff0000000000000)

/-- Within `2^p` binary64 ulp of `log |Γ(x)|` on every input without a pole, or `+∞` where a value
within `2^p` ulp of it lies beyond the largest finite binary64 (`Mathri.F64.Close64`), and the
ends. -/
def LgammaSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → Reg (F64.val x) → Mathri.F64.Close64 (f x) (lgam (F64.val x)) p) ∧
  LgammaEnds64 f

/-- A binary64 MathriIR function together with its `LgammaSpec64`. -/
structure CertifiedLgamma where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : LgammaSpec64 fn.run p

/-- Correct rounding to nearest (`Mathri.F64.RN64`: `+∞` from the overflow threshold up), and the
ends. -/
def LgammaSpec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → Reg (F64.val x) → Mathri.F64.RN64 (f x) (lgam (F64.val x))) ∧
  LgammaEnds64 f

/-- The interval version, binary64: on every finite input without a pole a strict enclosure of
`log |Γ(x)|` (`Mathri.F64.EnclX`), and the value of `LgammaEnds64` at both ends elsewhere
(`[+∞, +∞]` at the poles and at `±∞`, `[+0, +0]` at `1` and `2`, NaN ends at NaN). -/
def LgammaSpec64In (f : Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → Reg (F64.val x) →
    F64.EnclX (f x).1 (f x).2 (lgam (F64.val x))) ∧
  LgammaEnds64 (fun x => (f x).1) ∧ LgammaEnds64 (fun x => (f x).2)

/-- A binary64 MathriIR function together with its `LgammaSpec64CR`, and that no run fails. -/
structure CertifiedLgammaCR where
  fn : Mathri.IR.Fn1D
  theorem_ : String
  sound : LgammaSpec64CR fn.run
  noFail : ∀ x, fn.fails x = false

/-- A binary64 MathriIR interval function together with its `LgammaSpec64In`. -/
structure CertifiedLgammaIn where
  fn : Mathri.IR.Fn1DI
  theorem_ : String
  sound : LgammaSpec64In fn.run

end Mathri.Lgamma
