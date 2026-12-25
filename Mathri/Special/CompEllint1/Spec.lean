/-
The promises of `comp_ellint_1f` and `comp_ellint_1`, the complete elliptic integral of the first
kind of the modulus `k` (`Mathri.Real.ellK`): `K(k) = ∫₀^{π/2} dθ/√(1 - k² sin²θ)` for `|k| < 1`, from
`π/2` at `0` up to a logarithmic pole at `±1`. The special inputs: `±1` give `+∞`, `|k| > 1`, `±∞` and
NaN give NaN.
-/
module

public import Mathri.Special.Real.AgmIntegral
public import Mathri.F32.Special
public import Mathri.F64.Special
public import Mathri.F64.EFT
public import Mathri.IR

@[expose] public section

namespace Mathri.Special.CompEllint1

open Mathri.F32 FloatLib.Floats Mathri.Real
open Mathri.F64 (inf64)

/-- Within `2^p` binary32 ulp of `K(x)` on every binary32 `|x| < 1`; and the special inputs. -/
def KSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → |val x| < 1 →
    Fin32 (f x) ∧ |val (f x) - ellK (val x)| ≤ 2 ^ p * ulp (ellK (val x))) ∧
  (∀ x : Binary32, Fin32 x → |val x| = 1 → f x = inf32) ∧
  (∀ x : Binary32, Fin32 x → 1 < |val x| → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary32, ¬ Fin32 x → ExecFloat.Binary.isNaN (f x) = true)

/-- A binary32 MathriIR function together with its `KSpec32`. -/
structure CertifiedKf where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : KSpec32 fn.run p

/-- Within `2^p` binary64 ulp of `K(x)` on every binary64 `|x| < 1`; and the special inputs. -/
def KSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → |F64.val x| < 1 →
    F64.Fin64 (f x) ∧ |F64.val (f x) - ellK (F64.val x)| ≤ 2 ^ p * F64.ulp (ellK (F64.val x))) ∧
  (∀ x : Binary64, F64.Fin64 x → |F64.val x| = 1 → f x = inf64) ∧
  (∀ x : Binary64, F64.Fin64 x → 1 < |F64.val x| → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary64, ¬ F64.Fin64 x → ExecFloat.Binary.isNaN (f x) = true)

/-- A binary64 MathriIR function together with its `KSpec64`. -/
structure CertifiedK where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : KSpec64 fn.run p

end Mathri.Special.CompEllint1
