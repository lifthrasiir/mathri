/-
The promises of `expint`, the exponential integral `Ei(x)`, the principal value of
`∫_(-∞)^x e^t/t dt` (`expintR`).

`Ei(x) = -E₁(-x)` is negative and decreasing for `x < 0`. For `x > 0` it increases from `-∞`, vanishes at
`x = 0.37250741…` (which is no binary32), and is about `e^x/x` for large `x`: from `Ei(x) ≥ 2^128`
(binary32, `x ≥ 93.2471…`) on, the functions return `+∞`. `±0` give `-∞`, `-∞` gives `-0`, `+∞` gives `+∞`,
and NaN gives NaN.
-/
module

public import Mathri.F32.Special
public import Mathri.F32.Directed
public import Mathri.IR
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

namespace Mathri.Special.Expint

open Mathri.F32 FloatLib.Floats

/-- The exponential integral: the principal value of `∫_(-∞)^x e^t/t dt`, the limit as `ε → 0⁺` of the
integral without `(-ε, ε)`. -/
noncomputable def expintR (x : ℝ) : ℝ :=
  Filter.limUnder (nhdsWithin 0 (Set.Ioi 0)) fun ε : ℝ =>
    ∫ t in Set.Iic x \ Set.Ioo (-ε) ε, Real.exp t / t

/-- `-0` in binary32. -/
def nzero32 : Binary32 := ExecFloat.Binary.ofNatBits 0x80000000

/-- On NaN, `±∞` and `±0`: common to every binary32 promise. -/
def ExpintEnds32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf32 = inf32 ∧ f ninf32 = nzero32 ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = ninf32)

/-- Where the result overflows in round-to-nearest. -/
def ExpintOver32 (f : Binary32 → Binary32) : Prop :=
  ∀ x : Binary32, Fin32 x → val x ≠ 0 → 2 ^ 128 ≤ expintR (val x) → f x = inf32

/-- Within `2^p` binary32 ulp of `Ei(x)` on every finite `x ≠ 0` where that is below `2^128`, `+∞` from
there on, and the ends. -/
def ExpintSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → val x ≠ 0 → expintR (val x) < 2 ^ 128 →
    Fin32 (f x) ∧ |val (f x) - expintR (val x)| ≤ 2 ^ p * ulp (expintR (val x))) ∧
  ExpintOver32 f ∧ ExpintEnds32 f

/-- A binary32 MathriIR function together with its `ExpintSpec32`. -/
structure CertifiedExpintf where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : ExpintSpec32 fn.run p

end Mathri.Special.Expint
