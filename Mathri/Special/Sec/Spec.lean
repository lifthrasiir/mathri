/-
The promises of `sec`, the secant `1 / cos x`.

No binary32 or binary64 is an odd multiple of `π/2`, so `sec x` is a real number at every finite input, and it
stays below `2^61`: it never overflows. `sec(±0) = 1`; NaN and `±∞` give NaN.
-/
module

public import Mathri.F32.Directed
public import Mathri.F64.Directed
public import Mathri.IR
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace Mathri.Special.Sec

open Mathri.F32 FloatLib.Floats

/-- The secant, `1 / cos x`. -/
noncomputable def secR (x : ℝ) : ℝ := 1 / Real.cos x

/-- Within `2^p` binary32 ulp of `sec x` at every finite input, NaN at NaN and `±∞`. -/
def SecSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x →
    Fin32 (f x) ∧ |val (f x) - secR (val x)| ≤ 2 ^ p * ulp (secR (val x))) ∧
  (∀ x : Binary32, ¬ Fin32 x → ExecFloat.Binary.isNaN (f x) = true)

/-- Correct rounding: `RN(sec x)` at every finite input, NaN at NaN and `±∞`. -/
def SecSpec32CR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x →
    Fin32 (f x) ∧ val (f x) = Formats.BinaryInterchange.Model.roundAt fmt (secR (val x))) ∧
  (∀ x : Binary32, ¬ Fin32 x → ExecFloat.Binary.isNaN (f x) = true)

/-- The interval version: at every finite input a strict enclosure of `sec x`
(`Mathri.F32.EnclX`; `[1, 1]` at `±0`), NaN ends at NaN and `±∞`. -/
def SecSpec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → EnclX (f x).1 (f x).2 (secR (val x))) ∧
  (∀ x : Binary32, ¬ Fin32 x →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true)

/-- A binary32 MathriIR function together with its `SecSpec32CR`. -/
structure CertifiedSecfCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : SecSpec32CR fn.run

/-- A binary32 MathriIR interval function together with its `SecSpec32In`. -/
structure CertifiedSecfIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : SecSpec32In fn.run

/-! ## binary64 -/

/-- Within `2^p` binary64 ulp of `sec x` at every finite input, NaN at NaN and `±∞`. -/
def SecSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x →
    F64.Fin64 (f x) ∧ |F64.val (f x) - secR (F64.val x)| ≤ 2 ^ p * F64.ulp (secR (F64.val x))) ∧
  (∀ x : Binary64, ¬ F64.Fin64 x → ExecFloat.Binary.isNaN (f x) = true)

/-- A binary64 MathriIR function together with its `SecSpec64`. -/
structure CertifiedSec where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : SecSpec64 fn.run p

end Mathri.Special.Sec
