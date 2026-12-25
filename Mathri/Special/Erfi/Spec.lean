/-
What `erfi` promises, as statements over the reals: `erfi x = 2/√π·∫₀ˣ e^(t²) dt`, the imaginary
error function, `-i·erf(ix)`. In binary32 it overflows from `|x| ≈ 9.568` on, where the functions give
`±∞` or the largest finite value, as the rounding modes of IEEE 754 do (`Mathri.F32.IsRound`); in
binary64 from `|x| ≈ 26.71` on (`Mathri.F64.Close64`). `±0` give `±0`, `±∞` give `±∞` and NaN gives
NaN.
-/
module

public import Mathri.F32.Directed
public import Mathri.F32.Special
public import Mathri.F32.EFT
public import Mathri.IR.Mode
public import Mathri.Tgamma.Spec
public import Mathri.F64.Result
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace Mathri.Special.Erfi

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

/-! ## binary64 -/

/-- The special inputs. -/
def ErfiEnds64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f (ExecFloat.Binary.ofNatBits 0x7ff0000000000000) =
    ExecFloat.Binary.ofNatBits 0x7ff0000000000000 ∧
  f (ExecFloat.Binary.ofNatBits 0xfff0000000000000) =
    ExecFloat.Binary.ofNatBits 0xfff0000000000000 ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = x)

/-- Within `2^p` binary64 ulp of `erfi x`, or `±∞` where a value within `2^p` ulp of it lies beyond
the largest finite value (`Mathri.F64.Close64`), and the ends. -/
def ErfiSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.val x ≠ 0 → F64.Close64 (f x) (erfi (F64.val x)) p) ∧
  ErfiEnds64 f

/-- Correct rounding to nearest-even (`Mathri.F64.RN64`: the overflow included), and the ends. -/
def ErfiSpec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.val x ≠ 0 → F64.RN64 (f x) (erfi (F64.val x))) ∧ ErfiEnds64 f

/-- A binary64 MathriIR function together with its `ErfiSpec64`. -/
structure CertifiedErfi where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : ErfiSpec64 fn.run p

end Mathri.Special.Erfi
