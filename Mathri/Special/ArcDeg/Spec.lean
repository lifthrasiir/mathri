/-
What the binary32 `asind`, `acosd` and `atand` promise: `arcsin x`, `arccos x` and `arctan x` in
degrees, `180/π` times the radians, within `2^p` ulp. `atand(±∞) = ±90`, exactly; `atand(±0)` and
`asind(±0)` are `±0`; `asind` and `acosd` outside `[-1, 1]`, and every function on a NaN, give a NaN.
-/
module

public import Mathri.F32.Ops
public import Mathri.IR

@[expose] public section

namespace Mathri.Special.ArcDeg

open FloatLib.Floats

/-- Which of the three functions. -/
inductive ArcFn where
  | sin
  | cos
  | tan
  deriving DecidableEq, Repr

/-- The inverse function, in radians. -/
noncomputable def arcR : ArcFn → ℝ → ℝ
  | .sin => Real.arcsin
  | .cos => Real.arccos
  | .tan => Real.arctan

/-- A binary32 result within `2^p` ulp of `v`. -/
def Close32 (p : ℤ) (y : Binary32) (v : ℝ) : Prop :=
  F32.Fin32 y ∧ |F32.val y - v| ≤ 2 ^ p * F32.ulp v

/-- The promise of a binary32 `atand`. -/
def AtanDSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → Close32 p (f x) (Real.arctan (F32.val x) * (180 / Real.pi))) ∧
  (∀ x : Binary32, F32.Fin32 x → F32.val x = 0 → f x = x) ∧
  f (ExecFloat.Binary.ofNatBits 0x7f800000) = ExecFloat.Binary.ofNatBits 0x42b40000 ∧
  f (ExecFloat.Binary.ofNatBits 0xff800000) = ExecFloat.Binary.ofNatBits 0xc2b40000 ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- The promise of a binary32 `asind`. -/
def AsinDSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → |F32.val x| ≤ 1 →
    Close32 p (f x) (Real.arcsin (F32.val x) * (180 / Real.pi))) ∧
  (∀ x : Binary32, F32.Fin32 x → F32.val x = 0 → f x = x) ∧
  (∀ x : Binary32, ¬ (F32.Fin32 x ∧ |F32.val x| ≤ 1) → ExecFloat.Binary.isNaN (f x) = true)

/-- The promise of a binary32 `acosd`. -/
def AcosDSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → |F32.val x| ≤ 1 →
    Close32 p (f x) (Real.arccos (F32.val x) * (180 / Real.pi))) ∧
  (∀ x : Binary32, ¬ (F32.Fin32 x ∧ |F32.val x| ≤ 1) → ExecFloat.Binary.isNaN (f x) = true)

/-- The promise of `fn` in degrees in binary32. -/
def ArcDegSpec32 : ArcFn → (Binary32 → Binary32) → ℤ → Prop
  | .sin => AsinDSpec32
  | .cos => AcosDSpec32
  | .tan => AtanDSpec32

/-- A binary32 MathriIR function together with its promise. -/
structure CertifiedArcDeg32 where
  which : ArcFn
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : ArcDegSpec32 which fn.run p

end Mathri.Special.ArcDeg
