/-
The promises of `cbrt`, the real cube root (`Mathri.Real.cbrt`).

`cbrt` is defined and finite everywhere: no binary32 or binary64 input overflows or underflows.
`±∞` give `±∞`, `±0` give `±0`, NaN gives NaN, as in ISO C (C23 F.10.4.1). `cbrt x` is exact where
`x` is the cube of a value of the format.
-/
module

public import Mathri.Sinh.Spec
public import Mathri.Real.Cbrt

@[expose] public section

namespace Mathri.Cbrt

open Mathri.F32 FloatLib.Floats
open Mathri.Sinh (OddEnds32)
open Mathri.Real (cbrt)

/-- `cbrtf` on NaN, `±∞` and `±0`. -/
def CbrtEnds32 (f : Binary32 → Binary32) : Prop :=
  f inf32 = inf32 ∧ f ninf32 = ninf32 ∧ OddEnds32 f

/-- Within `2^p` binary32 ulp of `cbrt x` on every finite input. -/
def CbrtSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x →
    Fin32 (f x) ∧ |val (f x) - cbrt (val x)| ≤ 2 ^ p * ulp (cbrt (val x))) ∧
  CbrtEnds32 f

/-- Correct rounding: `RN(cbrt x)` on every finite input. -/
def CbrtSpec32CR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x →
    Fin32 (f x) ∧ val (f x) = Formats.BinaryInterchange.Model.roundAt fmt (cbrt (val x))) ∧
  CbrtEnds32 f

/-- What a correctly rounded `cbrtf` promises in the mode `m`: the rounding of `cbrt x` in `m` on
every finite nonzero input, and the ends. -/
def CbrtSpec32RM (m : Mode) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → val x ≠ 0 → IsRound m (cbrt (val x)) (f x)) ∧ CbrtEnds32 f

/-- A binary32 MathriIR function together with its `CbrtSpec32`. -/
structure CertifiedCbrtf where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : CbrtSpec32 fn.run p

/-- A binary32 MathriIR function together with its `CbrtSpec32CR`. -/
structure CertifiedCbrtfCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : CbrtSpec32CR fn.run

end Mathri.Cbrt
