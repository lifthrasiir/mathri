/-
What a binary32 `erfi` promises, as statements over the reals: `erfi x = 2/√π·∫₀ˣ e^(t²) dt`, the
imaginary error function, `-i·erf(ix)`. It overflows from `|x| ≈ 9.568` on, where the functions give
`±∞` or the largest finite value, as the rounding modes of IEEE 754 do (`Mathri.F32.IsRound`). `±0`
give `±0`, `±∞` give `±∞` and NaN gives NaN.
-/
module

public import Mathri.F32.Directed
public import Mathri.F32.Special
public import Mathri.F32.EFT
public import Mathri.IR.Mode
public import Mathri.Tgamma.Spec
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace Mathri.Erfi

open Mathri.F32 FloatLib.Floats
open Mathri.Tgamma (Ovf)

/-- `erfi x = 2/√π·∫₀ˣ e^(t²) dt`. -/
noncomputable def erfi (x : ℝ) : ℝ := 2 / √Real.pi * ∫ t in (0 : ℝ)..x, Real.exp (t ^ 2)

/-- The special inputs. -/
def ErfiEnds32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf32 = inf32 ∧ f ninf32 = ninf32 ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = x)

/-- Within `2^p` binary32 ulp of `erfi x` up to the largest finite binary32, an overflow past it
(`Mathri.Tgamma.Ovf`: `±∞` or the largest finite value, of the sign of `x`), and the ends. -/
def ErfiSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → val x ≠ 0 →
    (|erfi (val x)| ≤ maxR → Fin32 (f x) ∧ |val (f x) - erfi (val x)| ≤ 2 ^ p * ulp (erfi (val x))) ∧
    (maxR < |erfi (val x)| → Ovf (erfi (val x)) (f x))) ∧ ErfiEnds32 f

/-- Correct rounding in the mode `m` on every finite nonzero input (`Mathri.F32.IsRound`: the
overflow included), and the ends. -/
def ErfiSpec32RM (m : Mathri.IR.Mode) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → val x ≠ 0 → IsRound m (erfi (val x)) (f x)) ∧ ErfiEnds32 f

/-- Correct rounding to nearest-even. -/
abbrev ErfiSpec32CR (f : Binary32 → Binary32) : Prop := ErfiSpec32RM .nearest f

/-- The interval version: on every finite nonzero input a strict enclosure of `erfi x`
(`Mathri.F32.EnclX`; `[M, +∞]` or `[-∞, -M]` past the largest finite value `M`), `[x, x]` at the
signed zeros and at `±∞`, NaN for NaN. -/
def ErfiSpec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → val x ≠ 0 → EnclX (f x).1 (f x).2 (erfi (val x))) ∧
  f inf32 = (inf32, inf32) ∧ f ninf32 = (ninf32, ninf32) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = (x, x))

/-- A binary32 MathriIR function together with its `ErfiSpec32CR`. -/
structure CertifiedErfifCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : ErfiSpec32CR fn.run

/-- A binary32 MathriIR interval function together with its `ErfiSpec32In`. -/
structure CertifiedErfifIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : ErfiSpec32In fn.run

end Mathri.Erfi
