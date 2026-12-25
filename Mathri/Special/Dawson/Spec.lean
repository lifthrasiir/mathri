/-
The promises of `dawson`, Dawson's integral `F(x) = e^(-x²)·∫₀ˣ e^(t²) dt` (`dawsonR`).

`F` is odd, with `F(x) ≈ x` near `0`, a maximum of `0.541…` at `x = 0.924…`, and `F(x) ≈ 1/(2x)` for
large `x`: every finite binary32 has a finite result, at least `2^-130` in magnitude or close to
`x`. NaN gives NaN, `±0` give `±0`, and `±∞` give `±0`.
-/
module

public import Mathri.F32.Special
public import Mathri.F32.Directed
public import Mathri.IR
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

namespace Mathri.Special.Dawson

open Mathri.F32 FloatLib.Floats

/-- Dawson's integral, `e^(-x²)·∫₀ˣ e^(t²) dt`. -/
noncomputable def dawsonR (x : ℝ) : ℝ :=
  Real.exp (-x ^ 2) * ∫ t in (0 : ℝ)..x, Real.exp (t ^ 2)

/-- `-0` in binary32. -/
def nzero32 : Binary32 := ExecFloat.Binary.ofNatBits 0x80000000

/-- On NaN, `±∞` and `±0`: common to every binary32 promise, in every mode. -/
def DawsonEnds32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf32 = zero32 ∧ f ninf32 = nzero32 ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = x)

/-- Within `2^p` binary32 ulp of `F(x)` on every finite input, and the ends. -/
def DawsonSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x →
    Fin32 (f x) ∧ |val (f x) - dawsonR (val x)| ≤ 2 ^ p * ulp (dawsonR (val x))) ∧
  DawsonEnds32 f

/-- Correct rounding: `RN(F(x))` on every finite input, and the ends. -/
def DawsonSpec32CR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x →
    Fin32 (f x) ∧ val (f x) = Formats.BinaryInterchange.Model.roundAt fmt (dawsonR (val x))) ∧
  DawsonEnds32 f

/-- Correct rounding in the mode `m`: on every finite nonzero input the rounding of `F(x)` in `m`
(`F32.IsRound`), and the ends. -/
def DawsonSpec32RM (m : Mode) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → val x ≠ 0 → IsRound m (dawsonR (val x)) (f x)) ∧ DawsonEnds32 f

/-- The interval version: on every finite input a strict enclosure of `F(x)` (`Mathri.F32.EnclX`:
the ends differ only when `F(x)` is no binary32, so that they are its directed roundings), `[x, x]`
at the signed zeros, `[+0, +0]` at `+∞`, `[-0, -0]` at `-∞`, NaN for NaN. -/
def DawsonSpec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → EnclX (f x).1 (f x).2 (dawsonR (val x))) ∧
  f inf32 = (zero32, zero32) ∧ f ninf32 = (nzero32, nzero32) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = (x, x))

/-- A binary32 MathriIR function together with its `DawsonSpec32`. -/
structure CertifiedDawsonf where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : DawsonSpec32 fn.run p

/-- A binary32 MathriIR function together with its `DawsonSpec32CR`. -/
structure CertifiedDawsonfCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : DawsonSpec32CR fn.run

/-- A binary32 MathriIR interval function together with its `DawsonSpec32In`. -/
structure CertifiedDawsonfIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : DawsonSpec32In fn.run

end Mathri.Special.Dawson
