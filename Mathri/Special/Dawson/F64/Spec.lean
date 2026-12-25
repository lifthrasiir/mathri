/-
The promise of the binary64 `dawson`, apart from `Mathri.Special.Dawson.Spec`, which the certificates of
`dawsonf` import.
-/
module

public import Mathri.Special.Dawson.Spec
public import Mathri.F64.EFT
public import Mathri.F64.Special

@[expose] public section

namespace Mathri.Special.Dawson

open FloatLib.Floats

/-- Within `2^p` binary64 ulp of `F(x)` on every finite input; NaN for NaN, `±0` at `±∞` and `x` at
`±0`. -/
def DawsonSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x →
    F64.Fin64 (f x) ∧ |F64.val (f x) - dawsonR (F64.val x)| ≤ 2 ^ p * F64.ulp (dawsonR (F64.val x))) ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f F64.inf64 = F64.zero64 ∧ f F64.ninf64 = ExecFloat.Binary.ofNatBits 0x8000000000000000 ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = x)

/-- A binary64 MathriIR function together with its `DawsonSpec64`. -/
structure CertifiedDawson where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : DawsonSpec64 fn.run p

end Mathri.Special.Dawson
