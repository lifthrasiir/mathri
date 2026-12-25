/-
What the binary32 `dilog` promises: the real dilogarithm `Re Li₂(x) = -∫₀ˣ log|1-t|/t dt`
(`Mathri.Special.Dilog.dilog`), which is `Σ xᵏ/k²` on `[-1, 1]`, within `2^p` ulp for every finite `x`.
`±0` give `±0`, both infinities give `-∞` (the limits), and NaN gives NaN.
-/
module

public import Mathri.F32.Ops
public import Mathri.IR
public import Mathri.Special.Dilog.Real

@[expose] public section

namespace Mathri.Special.Dilog

open FloatLib.Floats

/-- The promise of a binary32 `dilog`. -/
def DilogSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → F32.Fin32 (f x) ∧
    |F32.val (f x) - dilog (F32.val x)| ≤ 2 ^ p * F32.ulp (dilog (F32.val x))) ∧
  (∀ x : Binary32, F32.Fin32 x → F32.val x = 0 → f x = x) ∧
  f (ExecFloat.Binary.ofNatBits 0x7f800000) = ExecFloat.Binary.ofNatBits 0xff800000 ∧
  f (ExecFloat.Binary.ofNatBits 0xff800000) = ExecFloat.Binary.ofNatBits 0xff800000 ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- A binary32 MathriIR function together with its promise. -/
structure CertifiedDilogf where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : DilogSpec32 fn.run p

end Mathri.Special.Dilog
