/-
The promises of `comp_ellint_2f` and `comp_ellint_2`, the complete elliptic integral of the second
kind of the modulus `k` (`Mathri.Real.ellE`): `E(k) = ∫₀^{π/2} √(1 - k² sin²θ) dθ` for `|k| < 1`, from
`π/2` at `0` down to `1` at `±1`, where the result is exact. `|k| > 1`, `±∞` and NaN give NaN.
-/
module

public import Mathri.Special.Real.AgmIntegralE
public import Mathri.F32.Special
public import Mathri.F64.Special
public import Mathri.F64.EFT
public import Mathri.IR

@[expose] public section

namespace Mathri.Special.CompEllint2

open Mathri.F32 FloatLib.Floats Mathri.Real

/-- Within `2^p` binary32 ulp of `E(x)` on every binary32 `|x| < 1`; and the special inputs. -/
def ESpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → |val x| < 1 →
    Fin32 (f x) ∧ |val (f x) - ellE (val x)| ≤ 2 ^ p * ulp (ellE (val x))) ∧
  (∀ x : Binary32, Fin32 x → |val x| = 1 → f x = ExecFloat.Binary.ofNatBits 0x3f800000) ∧
  (∀ x : Binary32, Fin32 x → 1 < |val x| → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary32, ¬ Fin32 x → ExecFloat.Binary.isNaN (f x) = true)

/-- A binary32 MathriIR function together with its `ESpec32`. -/
structure CertifiedEf where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : ESpec32 fn.run p

/-- Within `2^p` binary64 ulp of `E(x)` on every binary64 `|x| < 1`; and the special inputs. -/
def ESpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → |F64.val x| < 1 →
    F64.Fin64 (f x) ∧ |F64.val (f x) - ellE (F64.val x)| ≤ 2 ^ p * F64.ulp (ellE (F64.val x))) ∧
  (∀ x : Binary64, F64.Fin64 x → |F64.val x| = 1 → f x = ExecFloat.Binary.ofNatBits 0x3ff0000000000000) ∧
  (∀ x : Binary64, F64.Fin64 x → 1 < |F64.val x| → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary64, ¬ F64.Fin64 x → ExecFloat.Binary.isNaN (f x) = true)

/-- A binary64 MathriIR function together with its `ESpec64`. -/
structure CertifiedE where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : ESpec64 fn.run p

end Mathri.Special.CompEllint2
