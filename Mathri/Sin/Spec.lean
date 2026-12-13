/-
What a `sin` implementation promises: within `2^p` units in the last place of the true value.
-/
module

import Mathri.F32.Ops
public import Mathri.F32.Directed
public import Mathri.F64.Directed
public import Mathri.F64.EFT
public import Mathri.IR

@[expose] public section

namespace Mathri.Sin

open Mathri.F32 FloatLib.Floats

/-- `f` is finite and within `2^p` ulp of `sin` on every finite input with `|x| ≤ M`. -/
def SinSpec (f : Binary32 → Binary32) (M : ℝ) (p : ℤ) : Prop :=
  ∀ x : Binary32, Fin32 x → |val x| ≤ M →
    Fin32 (f x) ∧ |val (f x) - Real.sin (val x)| ≤ 2 ^ p * ulp (Real.sin (val x))

/-- A relative error of `2^(p-24)` is within `2^p` ulp. -/
theorem sinSpec_of_rel {f : Binary32 → Binary32} {M : ℝ} {p : ℤ}
    (h : ∀ x : Binary32, Fin32 x → |val x| ≤ M →
      Fin32 (f x) ∧ |val (f x) - Real.sin (val x)| ≤ 2 ^ (p - 24) * |Real.sin (val x)|) :
    SinSpec f M p := by
  intro x hx hM
  obtain ⟨h1, h2⟩ := h x hx hM
  refine ⟨h1, h2.trans ?_⟩
  rw [show (2 : ℝ) ^ (p - 24) = 2 ^ p * 2 ^ (-24 : ℤ) by
    rw [← zpow_add₀ two_ne_zero]; ring_nf, mul_assoc]
  exact mul_le_mul_of_nonneg_left (ulp_ge _) (by positivity)

/-- A MathriIR function together with its `SinSpec`: the only thing the C printer accepts. -/
structure CertifiedSin where
  fn : Mathri.IR.Fn1
  /-- The domain bound `M`. -/
  M : ℚ
  /-- The accuracy: within `2^p` ulp. -/
  p : ℤ
  /-- The name of the Lean theorem, for the header of the C file. -/
  theorem_ : String
  sound : SinSpec fn.run M p

/-- The `Full` domain: within `2^p` ulp on every finite input, NaN on NaN and infinities, and
signed zeros returned as they are. -/
def SinSpecFull (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x →
    Fin32 (f x) ∧ |val (f x) - Real.sin (val x)| ≤ 2 ^ p * ulp (Real.sin (val x))) ∧
  (∀ x : Binary32, ¬ Fin32 x → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = x)

/-- A MathriIR function together with its `SinSpecFull`. -/
structure CertifiedSinFull where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : SinSpecFull fn.run p

/-- Correct rounding (`p = -1`): every finite input gives `RN(sin x)`, NaN and infinities give a NaN,
and signed zeros are returned as they are. -/
def SinSpecCR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x →
    Fin32 (f x) ∧ val (f x) = Formats.BinaryInterchange.Model.roundAt fmt (Real.sin (val x))) ∧
  (∀ x : Binary32, ¬ Fin32 x → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = x)

/-- A MathriIR function together with its `SinSpecCR`. -/
structure CertifiedSinCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : SinSpecCR fn.run

/-- The interval version: on every finite input a strict enclosure of `sin x` (`Mathri.F32.EnclX`:
the ends differ only when `sin x` is no binary32, so that they are its directed roundings), NaN for
NaN and the infinities, and `[x, x]` at the signed zeros. -/
def SinSpec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → EnclX (f x).1 (f x).2 (Real.sin (val x))) ∧
  (∀ x : Binary32, ¬ Fin32 x →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = (x, x))

/-- A binary32 MathriIR interval function together with its `SinSpec32In`. -/
structure CertifiedSinfIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : SinSpec32In fn.run

/-! ## binary64 -/

/-- The binary64 `Full` promise: within `2^p` binary64 ulp of `sin` on every finite input, NaN on
NaN and infinities, and signed zeros returned as they are. -/
def SinSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x →
    F64.Fin64 (f x) ∧
      |F64.val (f x) - Real.sin (F64.val x)| ≤ 2 ^ p * F64.ulp (Real.sin (F64.val x))) ∧
  (∀ x : Binary64, ¬ F64.Fin64 x → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = x)

/-- Correct rounding in binary64: every finite input gives `RN(sin x)`, NaN and infinities give a
NaN, and signed zeros are returned as they are. -/
def SinSpec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x →
    F64.Fin64 (f x) ∧ F64.val (f x) = Formats.BinaryInterchange.Model.roundAt F64.fmt (Real.sin (F64.val x))) ∧
  (∀ x : Binary64, ¬ F64.Fin64 x → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = x)

/-- A binary64 MathriIR function together with its `SinSpec64CR`. -/
structure CertifiedSin64CR where
  fn : Mathri.IR.Fn1D
  theorem_ : String
  sound : SinSpec64CR fn.run

/-- The binary64 interval version: on every finite input a strict enclosure of `sin x`
(`Mathri.F64.EnclX`: the ends differ only when `sin x` is no binary64, so that they are its directed
roundings), NaN for NaN and the infinities, and `[x, x]` at the signed zeros. -/
def SinSpec64In (f : Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.EnclX (f x).1 (f x).2 (Real.sin (F64.val x))) ∧
  (∀ x : Binary64, ¬ F64.Fin64 x →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = (x, x))

/-- A binary64 MathriIR interval function together with its `SinSpec64In`. -/
structure CertifiedSin64In where
  fn : Mathri.IR.Fn1DI
  theorem_ : String
  sound : SinSpec64In fn.run

/-- A binary64 MathriIR function together with its `SinSpec64`. -/
structure CertifiedSin64 where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : SinSpec64 fn.run p

end Mathri.Sin
