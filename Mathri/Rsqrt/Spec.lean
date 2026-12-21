/-
The promises of `rsqrt`, the reciprocal square root `1/√x` (C23 7.12.7.9, F.10.4.9).

`rsqrt x` is defined for `x > 0`, and every finite positive input has a finite, normal result
(binary32: between `2^-64` and `2^75`). `+0` gives `+∞`, `-0` gives `-∞`, `+∞` gives `+0`, every
`x < 0` (`-∞` included) and NaN give NaN. `rsqrt x` is exact only at the even powers of two.
-/
module

public import Mathri.Log2.Spec
public import Mathri.F32.Directed

@[expose] public section

namespace Mathri.Rsqrt

open Mathri.F32 FloatLib.Floats

/-- `1/√v`. -/
noncomputable def rsqrtR (v : ℝ) : ℝ := (Real.sqrt v)⁻¹

/-- `-0` in binary32. -/
def nzero32 : Binary32 := ExecFloat.Binary.ofNatBits 0x80000000

/-- `rsqrtf` on `±0`, the negative inputs, `+∞` and NaN. -/
def RsqrtEnds32 (f : Binary32 → Binary32) : Prop :=
  f zero32 = inf32 ∧ f nzero32 = ninf32 ∧ f inf32 = zero32 ∧
  (∀ x : Binary32, Fin32 x → val x < 0 → ExecFloat.Binary.isNaN (f x) = true) ∧
  ExecFloat.Binary.isNaN (f ninf32) = true ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary32 ulp of `1/√x` on every finite positive input, and the ends. -/
def RsqrtSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → 0 < val x →
    Fin32 (f x) ∧ |val (f x) - rsqrtR (val x)| ≤ 2 ^ p * ulp (rsqrtR (val x))) ∧
  RsqrtEnds32 f

/-- Correct rounding: `RN(1/√x)` on every finite positive input, and the ends. -/
def RsqrtSpec32CR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → 0 < val x →
    Fin32 (f x) ∧ val (f x) = Formats.BinaryInterchange.Model.roundAt fmt (rsqrtR (val x))) ∧
  RsqrtEnds32 f

/-- What a correctly rounded `rsqrtf` promises in the mode `m`: the rounding of `1/√x` in `m` on
every finite positive input, and the ends. -/
def RsqrtSpec32RM (m : Mode) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → 0 < val x → IsRound m (rsqrtR (val x)) (f x)) ∧ RsqrtEnds32 f

/-- The interval version of `rsqrtf`: on every finite positive input a strict enclosure of
`1/√x` (`Mathri.F32.EnclX`: `[v, v]` where `1/√x = v` is a binary32), `[+∞, +∞]` at `+0`,
`[-∞, -∞]` at `-0`, `[+0, +0]` at `+∞`, and `[NaN, NaN]` at every `x < 0` (`-∞` included) and
at NaN. -/
def RsqrtSpec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → 0 < val x → EnclX (f x).1 (f x).2 (rsqrtR (val x))) ∧
  f zero32 = (inf32, inf32) ∧ f nzero32 = (ninf32, ninf32) ∧ f inf32 = (zero32, zero32) ∧
  (∀ x : Binary32, Fin32 x → val x < 0 →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  (ExecFloat.Binary.isNaN (f ninf32).1 = true ∧ ExecFloat.Binary.isNaN (f ninf32).2 = true) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true)

/-- A binary32 MathriIR function together with its `RsqrtSpec32`. -/
structure CertifiedRsqrtf where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : RsqrtSpec32 fn.run p

/-- A binary32 MathriIR function together with its `RsqrtSpec32CR`. -/
structure CertifiedRsqrtfCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : RsqrtSpec32CR fn.run

/-- A binary32 MathriIR interval function together with its `RsqrtSpec32In`. -/
structure CertifiedRsqrtfIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : RsqrtSpec32In fn.run

end Mathri.Rsqrt
