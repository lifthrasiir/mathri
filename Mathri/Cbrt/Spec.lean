/-
The promises of `cbrt`, the real cube root (`Mathri.Real.cbrt`).

`cbrt` is defined and finite everywhere: no binary32 or binary64 input overflows or underflows.
`±∞` give `±∞`, `±0` give `±0`, NaN gives NaN, as in ISO C (C23 F.10.4.1). `cbrt x` is exact where
`x` is the cube of a value of the format.
-/
module

public import Mathri.Sinh.Spec
public import Mathri.Real.Cbrt
public import Mathri.F32.Directed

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

/-- The interval version of `cbrtf`: on every finite nonzero input a strict enclosure of `cbrt x`
(`Mathri.F32.EnclX`: `[v, v]` where `cbrt x = v` is a binary32), `[x, x]` at `±0` and at `±∞`,
NaN for NaN. -/
def CbrtSpec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → val x ≠ 0 → EnclX (f x).1 (f x).2 (cbrt (val x))) ∧
  f inf32 = (inf32, inf32) ∧ f ninf32 = (ninf32, ninf32) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = (x, x))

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

/-- A binary32 MathriIR interval function together with its `CbrtSpec32In`. -/
structure CertifiedCbrtfIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : CbrtSpec32In fn.run

end Mathri.Cbrt
