/-
What a `cos` implementation promises: within `2^p` units in the last place of the true value, as
`Mathri.Sin.Spec` for `sin`. `cos` is even and `cos 0 = 1`, so there is no clause on signed zeros:
the error bound covers them.
-/
module

public import Mathri.Sin.Spec
public import Mathri.F64.Directed

@[expose] public section

namespace Mathri.Cos

open FloatLib.Floats

/-- `f` is finite and within `2^p` ulp of `cos` on every finite binary32 input with `|x| ≤ M`. -/
def CosSpec (f : Binary32 → Binary32) (M : ℝ) (p : ℤ) : Prop :=
  ∀ x : Binary32, F32.Fin32 x → |F32.val x| ≤ M →
    F32.Fin32 (f x) ∧
      |F32.val (f x) - Real.cos (F32.val x)| ≤ 2 ^ p * F32.ulp (Real.cos (F32.val x))

/-- A relative error of `2^(p-24)` is within `2^p` ulp. -/
theorem cosSpec_of_rel {f : Binary32 → Binary32} {M : ℝ} {p : ℤ}
    (h : ∀ x : Binary32, F32.Fin32 x → |F32.val x| ≤ M →
      F32.Fin32 (f x) ∧
        |F32.val (f x) - Real.cos (F32.val x)| ≤ 2 ^ (p - 24) * |Real.cos (F32.val x)|) :
    CosSpec f M p := by
  intro x hx hM
  obtain ⟨h1, h2⟩ := h x hx hM
  refine ⟨h1, h2.trans ?_⟩
  rw [show (2 : ℝ) ^ (p - 24) = 2 ^ p * 2 ^ (-24 : ℤ) by
    rw [← zpow_add₀ two_ne_zero]; ring_nf, mul_assoc]
  exact mul_le_mul_of_nonneg_left (F32.ulp_ge _) (by positivity)

/-- A binary32 MathriIR function together with its `CosSpec`. -/
structure CertifiedCos where
  fn : Mathri.IR.Fn1
  /-- The domain bound `M`. -/
  M : ℚ
  p : ℤ
  theorem_ : String
  sound : CosSpec fn.run M p

/-- The binary32 `Full` promise: within `2^p` ulp of `cos` on every finite input, NaN on NaN and
infinities. -/
def CosSpecFull (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, F32.Fin32 x →
    F32.Fin32 (f x) ∧
      |F32.val (f x) - Real.cos (F32.val x)| ≤ 2 ^ p * F32.ulp (Real.cos (F32.val x))) ∧
  (∀ x : Binary32, ¬ F32.Fin32 x → ExecFloat.Binary.isNaN (f x) = true)

/-- A binary32 MathriIR function together with its `CosSpecFull`. -/
structure CertifiedCosFull where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : CosSpecFull fn.run p

/-- The binary32 correctly rounded promise: `RN(cos x)` on every finite input, NaN on NaN and
infinities. -/
def CosSpecCR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x →
    F32.Fin32 (f x) ∧ F32.val (f x) = Formats.BinaryInterchange.Model.roundAt F32.fmt (Real.cos (F32.val x))) ∧
  (∀ x : Binary32, ¬ F32.Fin32 x → ExecFloat.Binary.isNaN (f x) = true)

/-- A binary32 MathriIR function together with its `CosSpecCR`. -/
structure CertifiedCosCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : CosSpecCR fn.run

/-- The interval version: on every finite input a strict enclosure of `cos x` (`Mathri.F32.EnclX`:
the ends differ only when `cos x` is no binary32, so that they are its directed roundings), NaN for
NaN and the infinities. -/
def CosSpec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → F32.EnclX (f x).1 (f x).2 (Real.cos (F32.val x))) ∧
  (∀ x : Binary32, ¬ F32.Fin32 x →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true)

/-- A binary32 MathriIR interval function together with its `CosSpec32In`. -/
structure CertifiedCosfIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : CosSpec32In fn.run

/-- The binary64 `Full` promise: within `2^p` binary64 ulp of `cos` on every finite input, NaN on
NaN and infinities. -/
def CosSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x →
    F64.Fin64 (f x) ∧
      |F64.val (f x) - Real.cos (F64.val x)| ≤ 2 ^ p * F64.ulp (Real.cos (F64.val x))) ∧
  (∀ x : Binary64, ¬ F64.Fin64 x → ExecFloat.Binary.isNaN (f x) = true)

/-- A binary64 MathriIR function together with its `CosSpec64`. -/
structure CertifiedCos64 where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : CosSpec64 fn.run p

/-- The binary64 correctly rounded promise: `RN(cos x)` on every finite input, NaN on NaN and
infinities. -/
def CosSpec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x →
    F64.Fin64 (f x) ∧
      F64.val (f x) = Formats.BinaryInterchange.Model.roundAt F64.fmt (Real.cos (F64.val x))) ∧
  (∀ x : Binary64, ¬ F64.Fin64 x → ExecFloat.Binary.isNaN (f x) = true)

/-- The binary64 interval version: on every finite input a strict enclosure of `cos x`
(`Mathri.F64.EnclX`: the ends differ only when `cos x` is no binary64, so that they are its directed
roundings), NaN for NaN and the infinities. -/
def CosSpec64In (f : Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.EnclX (f x).1 (f x).2 (Real.cos (F64.val x))) ∧
  (∀ x : Binary64, ¬ F64.Fin64 x →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true)

/-- A binary64 MathriIR interval function together with its `CosSpec64In`. -/
structure CertifiedCos64In where
  fn : Mathri.IR.Fn1DI
  theorem_ : String
  sound : CosSpec64In fn.run

/-- A binary64 MathriIR function together with its `CosSpec64CR`. -/
structure CertifiedCos64CR where
  fn : Mathri.IR.Fn1D
  theorem_ : String
  sound : CosSpec64CR fn.run

end Mathri.Cos
