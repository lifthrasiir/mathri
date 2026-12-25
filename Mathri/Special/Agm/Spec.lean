/-
The promises of `agmf` and `agm`, the arithmetic-geometric mean of `x, y ≥ 0`
(`Mathri.Real.agmR`, Mathlib's `NNReal.agm`): the common limit of `a, b ← (a + b)/2, √(ab)`. It lies
between `x` and `y`, so it never leaves the finite range. The special inputs: a zero (of either sign)
with any finite `x ≥ 0` gives `+0`; `+∞` with a positive number or `+∞` gives `+∞`, and with a zero
NaN (the limit depends on the path); a negative number, `-∞` or a NaN gives NaN.
-/
module

public import Mathri.Special.Real.Agm
public import Mathri.F32.Special
public import Mathri.F64.Special
public import Mathri.F64.EFT
public import Mathri.IR

@[expose] public section

namespace Mathri.Special.Agm

open Mathri.F32 FloatLib.Floats Mathri.Real
open Mathri.F64 (inf64 ninf64 zero64)

/-- An input outside the domain: negative, `-∞` or NaN. -/
def Bad32 (x : Binary32) : Prop :=
  (Fin32 x ∧ val x < 0) ∨ x = ninf32 ∨ ExecFloat.Binary.isNaN x = true

/-- Within `2^p` binary32 ulp of the mean of every two positive finite inputs; and the special
inputs. -/
def AgmSpec32 (f : Binary32 → Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x y : Binary32, Fin32 x → Fin32 y → 0 < val x → 0 < val y →
    Fin32 (f x y) ∧ |val (f x y) - agmR (val x) (val y)| ≤ 2 ^ p * ulp (agmR (val x) (val y))) ∧
  (∀ x y : Binary32, Fin32 x → Fin32 y → 0 ≤ val x → 0 ≤ val y → val x = 0 ∨ val y = 0 →
    f x y = zero32) ∧
  (∀ x y : Binary32, (x = inf32 ∧ (y = inf32 ∨ (Fin32 y ∧ 0 < val y))) ∨
    (y = inf32 ∧ Fin32 x ∧ 0 < val x) → f x y = inf32) ∧
  (∀ x y : Binary32, (x = inf32 ∧ Fin32 y ∧ val y = 0) ∨ (y = inf32 ∧ Fin32 x ∧ val x = 0) →
    ExecFloat.Binary.isNaN (f x y) = true) ∧
  (∀ x y : Binary32, Bad32 x ∨ Bad32 y → ExecFloat.Binary.isNaN (f x y) = true)

/-- A binary32 MathriIR function together with its `AgmSpec32`. -/
structure CertifiedAgmf where
  fn : Mathri.IR.Fn2
  p : ℤ
  theorem_ : String
  sound : AgmSpec32 fn.run p

/-- An input outside the domain: negative, `-∞` or NaN. -/
def Bad64 (x : Binary64) : Prop :=
  (F64.Fin64 x ∧ F64.val x < 0) ∨ x = ninf64 ∨ ExecFloat.Binary.isNaN x = true

/-- The special inputs of the binary64 promise. -/
def AgmEnds64 (f : Binary64 → Binary64 → Binary64) : Prop :=
  (∀ x y : Binary64, F64.Fin64 x → F64.Fin64 y → 0 ≤ F64.val x → 0 ≤ F64.val y →
    F64.val x = 0 ∨ F64.val y = 0 → f x y = zero64) ∧
  (∀ x y : Binary64, (x = inf64 ∧ (y = inf64 ∨ (F64.Fin64 y ∧ 0 < F64.val y))) ∨
    (y = inf64 ∧ F64.Fin64 x ∧ 0 < F64.val x) → f x y = inf64) ∧
  (∀ x y : Binary64, (x = inf64 ∧ F64.Fin64 y ∧ F64.val y = 0) ∨
    (y = inf64 ∧ F64.Fin64 x ∧ F64.val x = 0) → ExecFloat.Binary.isNaN (f x y) = true) ∧
  (∀ x y : Binary64, Bad64 x ∨ Bad64 y → ExecFloat.Binary.isNaN (f x y) = true)

/-- Within `2^p` binary64 ulp of the mean of every two positive finite inputs; and the special
inputs. -/
def AgmSpec64 (f : Binary64 → Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x y : Binary64, F64.Fin64 x → F64.Fin64 y → 0 < F64.val x → 0 < F64.val y →
    F64.Fin64 (f x y) ∧ |F64.val (f x y) - agmR (F64.val x) (F64.val y)| ≤
      2 ^ p * F64.ulp (agmR (F64.val x) (F64.val y))) ∧
  AgmEnds64 f

/-- A binary64 MathriIR function together with its `AgmSpec64`. -/
structure CertifiedAgm where
  fn : Mathri.IR.Fn2D
  p : ℤ
  theorem_ : String
  sound : AgmSpec64 fn.run p

end Mathri.Special.Agm
