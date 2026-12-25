/-
The promise of `trigamma`, `ψ₁(x) = ∑ 1/(x + n)²` over `n ≥ 0` (DLMF 5.15.1), for `x > 0`.

`ψ₁` is positive and decreasing on `x > 0`, with a double pole at `0`: `±0` give `+∞`, and
`ψ₁(x) > 1/x²` leaves the finite range for `0 < x ≤ 2^-64`. `+∞` gives `+0`. Negative arguments are
outside what the functions compute: every `x < 0` (`-∞` included) gives NaN, as NaN does.
-/
module

public import Mathri.Tgamma.Spec
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace Mathri.Special.Trigamma

open Mathri.F32 FloatLib.Floats
open Mathri.Tgamma (Ovf nzero32)

/-- The trigamma function on `x > 0`. -/
noncomputable def psi1 (x : ℝ) : ℝ := ∑' n : ℕ, 1 / (x + n) ^ 2

/-- Within `2^p` binary32 ulp of `ψ₁(x)` at every finite `x > 0` up to the largest finite binary32, an
overflow past it; `+∞` at `±0`, `+0` at `+∞`, NaN at every `x < 0`, `-∞` and NaN. -/
def TrigammaSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → 0 < val x →
    (|psi1 (val x)| ≤ maxR →
      Fin32 (f x) ∧ |val (f x) - psi1 (val x)| ≤ 2 ^ p * ulp (psi1 (val x))) ∧
    (maxR < |psi1 (val x)| → Ovf (psi1 (val x)) (f x))) ∧
  f zero32 = inf32 ∧ f nzero32 = inf32 ∧ f inf32 = zero32 ∧
  (∀ x : Binary32, Fin32 x → val x < 0 → ExecFloat.Binary.isNaN (f x) = true) ∧
  ExecFloat.Binary.isNaN (f ninf32) = true ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- A binary32 MathriIR function together with its `TrigammaSpec32`. -/
structure CertifiedTrigammaf where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : TrigammaSpec32 fn.run p

end Mathri.Special.Trigamma
