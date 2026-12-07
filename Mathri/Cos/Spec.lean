/-
What a `cos` implementation promises: within `2^p` units in the last place of the true value, as
`Mathri.Sin.Spec` for `sin`. `cos` is even and `cos 0 = 1`, so there is no clause on signed zeros:
the error bound covers them.
-/
import Mathri.Sin.Spec

namespace Mathri.Cos

open FloatLib.Floats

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

/-- A binary64 MathriIR function together with its `CosSpec64CR`. -/
structure CertifiedCos64CR where
  fn : Mathri.IR.Fn1D
  theorem_ : String
  sound : CosSpec64CR fn.run

end Mathri.Cos
