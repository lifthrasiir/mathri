/-
The promises of `tgamma` (ISO C99), the gamma function `Γ` (`Real.Gamma`).

`Γ` has poles at `0` and the negative integers. ISO C (Annex F, F.10.5.4) gives `±∞` at `±0`
(divide-by-zero), NaN at the negative integers and at `-∞` (invalid), `+∞` at `+∞`, and NaN at NaN.
Every other finite input `x` has a nonzero `Γ(x)`: the functions return its rounding (or a value
within the stated ulps of it). `Γ` leaves the finite range both near `0` (`|Γ(x)| ≈ 1/|x|`) and from
`x ≈ 35.04` on. Past the largest finite value the functions give `±∞` or `±` that value, as the
rounding modes of IEEE 754 do (`RN` overflows from `2^128 - 2^103` on, half an ulp past it).
-/
module

public import Mathri.F32.Special
public import Mathri.F32.Directed
public import Mathri.IR
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathri.Pow.Spec

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F32 FloatLib.Floats

/-- `-0` in binary32. -/
def nzero32 : Binary32 := ExecFloat.Binary.ofNatBits 0x80000000

/-- The finite inputs where `Γ` has no pole: neither `0` nor a negative integer. -/
def Reg (x : ℝ) : Prop := ∀ n : ℕ, x ≠ -(n : ℝ)

/-- An overflowing result, either way it rounds: `±∞` or `±` the largest finite value, of the sign
of `v`. -/
def Ovf (v : ℝ) (y : Binary32) : Prop :=
  if 0 < v then y = pinf ∨ (Fin32 y ∧ val y = maxR) else y = ninf ∨ (Fin32 y ∧ val y = -maxR)

/-- The poles, NaN and `±∞`: common to every binary32 promise. -/
def TgammaEnds32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f zero32 = inf32 ∧ f nzero32 = ninf32 ∧ f inf32 = inf32 ∧
  ExecFloat.Binary.isNaN (f ninf32) = true ∧
  (∀ x : Binary32, Fin32 x → ∀ n : ℕ, 0 < n → val x = -(n : ℝ) →
      ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary32 ulp of `Γ(x)` up to the largest finite binary32, an overflow past it,
and the ends. -/
def TgammaSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → Reg (val x) →
    (|Real.Gamma (val x)| ≤ maxR →
      Fin32 (f x) ∧ |val (f x) - Real.Gamma (val x)| ≤ 2 ^ p * ulp (Real.Gamma (val x))) ∧
    (maxR < |Real.Gamma (val x)| → Ovf (Real.Gamma (val x)) (f x))) ∧
  TgammaEnds32 f

/-- Correct rounding in the mode `m` on every input without a pole (`F32.IsRound`: the overflow
included), and the ends. -/
def TgammaSpec32RM (m : Mode) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → Reg (val x) → IsRound m (Real.Gamma (val x)) (f x)) ∧
  TgammaEnds32 f

/-- Correct rounding: `RN(Γ(x))`. -/
abbrev TgammaSpec32CR (f : Binary32 → Binary32) : Prop := TgammaSpec32RM .nearest f

/-- A binary32 MathriIR function together with its `TgammaSpec32`. -/
structure CertifiedTgammaf where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : TgammaSpec32 fn.run p

/-- A binary32 MathriIR function together with its `TgammaSpec32CR`. -/
structure CertifiedTgammafCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : TgammaSpec32CR fn.run

/-- The interval version of `tgammaf`: on every finite input without a pole a strict enclosure of
`Γ(x)` (`Mathri.F32.EnclX`: `[Γ(x), Γ(x)]` where `Γ(x)` is a binary32, `[M, +∞]` or `[-∞, -M]`
past the largest finite value `M`), `[±∞, ±∞]` at `±0`, `[+∞, +∞]` at `+∞`, NaN ends at NaN,
at the negative integers and at `-∞`. -/
def TgammaSpec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → Reg (val x) → EnclX (f x).1 (f x).2 (Real.Gamma (val x))) ∧
  f zero32 = (inf32, inf32) ∧ f nzero32 = (ninf32, ninf32) ∧ f inf32 = (inf32, inf32) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  (ExecFloat.Binary.isNaN (f ninf32).1 = true ∧ ExecFloat.Binary.isNaN (f ninf32).2 = true) ∧
  (∀ x : Binary32, Fin32 x → ∀ n : ℕ, 0 < n → val x = -(n : ℝ) →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true)

/-- A binary32 MathriIR interval function together with its `TgammaSpec32In`. -/
structure CertifiedTgammafIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : TgammaSpec32In fn.run

/-! ## binary64 -/

/-- The poles, NaN and `±∞`: common to every binary64 promise. -/
def TgammaEnds64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f (ExecFloat.Binary.ofNatBits 0) = ExecFloat.Binary.ofNatBits 0x7ff0000000000000 ∧
  f (ExecFloat.Binary.ofNatBits 0x8000000000000000) =
    ExecFloat.Binary.ofNatBits 0xfff0000000000000 ∧
  f (ExecFloat.Binary.ofNatBits 0x7ff0000000000000) =
    ExecFloat.Binary.ofNatBits 0x7ff0000000000000 ∧
  ExecFloat.Binary.isNaN (f (ExecFloat.Binary.ofNatBits 0xfff0000000000000)) = true ∧
  (∀ x : Binary64, F64.Fin64 x → ∀ n : ℕ, 0 < n → F64.val x = -(n : ℝ) →
    ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary64 ulp of `Γ(x)` on every input without a pole, or `±∞` where a value within
`2^p` ulp of it lies beyond the largest finite binary64 (`Mathri.F64.Close64`), and the ends. -/
def TgammaSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → Reg (F64.val x) →
      Mathri.F64.Close64 (f x) (Real.Gamma (F64.val x)) p) ∧
  TgammaEnds64 f

/-- Correct rounding to nearest (`Mathri.F64.RN64`: `±∞` from the overflow threshold up), and the
ends. -/
def TgammaSpec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → Reg (F64.val x) → Mathri.F64.RN64 (f x) (Real.Gamma (F64.val x))) ∧
  TgammaEnds64 f

/-- A binary64 MathriIR function together with its `TgammaSpec64`. -/
structure CertifiedTgamma where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : TgammaSpec64 fn.run p

/-- The interval version, binary64: on every finite input without a pole a strict enclosure of
`Γ(x)` (`Mathri.F64.EnclX`), `[±∞, ±∞]` at `±0`, `[+∞, +∞]` at `+∞`, NaN ends at NaN, at the
negative integers and at `-∞`. -/
def TgammaSpec64In (f : Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → Reg (F64.val x) →
    F64.EnclX (f x).1 (f x).2 (Real.Gamma (F64.val x))) ∧
  f (ExecFloat.Binary.ofNatBits 0) =
    (ExecFloat.Binary.ofNatBits 0x7ff0000000000000, ExecFloat.Binary.ofNatBits 0x7ff0000000000000) ∧
  f (ExecFloat.Binary.ofNatBits 0x8000000000000000) =
    (ExecFloat.Binary.ofNatBits 0xfff0000000000000, ExecFloat.Binary.ofNatBits 0xfff0000000000000) ∧
  f (ExecFloat.Binary.ofNatBits 0x7ff0000000000000) =
    (ExecFloat.Binary.ofNatBits 0x7ff0000000000000, ExecFloat.Binary.ofNatBits 0x7ff0000000000000) ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  (ExecFloat.Binary.isNaN (f (ExecFloat.Binary.ofNatBits 0xfff0000000000000)).1 = true ∧
    ExecFloat.Binary.isNaN (f (ExecFloat.Binary.ofNatBits 0xfff0000000000000)).2 = true) ∧
  (∀ x : Binary64, F64.Fin64 x → ∀ n : ℕ, 0 < n → F64.val x = -(n : ℝ) →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true)

/-- A binary64 MathriIR function together with its `TgammaSpec64CR`, and that no run fails. -/
structure CertifiedTgammaCR where
  fn : Mathri.IR.Fn1D
  theorem_ : String
  sound : TgammaSpec64CR fn.run
  noFail : ∀ x, fn.fails x = false

/-- A binary64 MathriIR interval function together with its `TgammaSpec64In`. -/
structure CertifiedTgammaIn where
  fn : Mathri.IR.Fn1DI
  theorem_ : String
  sound : TgammaSpec64In fn.run

end Mathri.Tgamma
