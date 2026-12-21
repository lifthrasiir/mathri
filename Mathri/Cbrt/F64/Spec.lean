/-
The promises of the binary64 `cbrt` (`Mathri.Cbrt.Spec` has the binary32 ones): every finite input
has a finite result, `±0` and `±∞` come back, NaN gives NaN (C23 F.10.4.1).
-/
module

public import Mathri.Real.Cbrt
public import Mathri.F64.Mode
public import Mathri.F64.Special
public import Mathri.F64.Directed
public import Mathri.F64.Word
public import Mathri.IR

@[expose] public section

namespace Mathri.Cbrt

open Mathri.F64 FloatLib.Floats
open Mathri.Real (cbrt)

/-- `cbrt` on NaN, `±∞` and `±0`. -/
def CbrtEnds64 (f : Binary64 → Binary64) : Prop :=
  f inf64 = inf64 ∧ f ninf64 = ninf64 ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary64, Fin64 x → val x = 0 → f x = x)

/-- Within `2^p` binary64 ulp of `cbrt x` on every finite input, and the ends. -/
def CbrtSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, Fin64 x →
    Fin64 (f x) ∧ |val (f x) - cbrt (val x)| ≤ 2 ^ p * ulp (cbrt (val x))) ∧
  CbrtEnds64 f

/-- Correct rounding: `RN(cbrt x)` on every finite input, and the ends. -/
def CbrtSpec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, Fin64 x →
    Fin64 (f x) ∧ val (f x) = Formats.BinaryInterchange.Model.roundAt fmt (cbrt (val x))) ∧
  CbrtEnds64 f

/-- What a correctly rounded `cbrt` promises in the mode `m`: the rounding of `cbrt x` in `m` on
every finite nonzero input, and the ends. -/
def CbrtSpec64RM (m : Formats.BinaryInterchange.Model.IEEERoundingMode) (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, Fin64 x → val x ≠ 0 → IsRound m (cbrt (val x)) (f x)) ∧ CbrtEnds64 f

/-- A binary64 MathriIR function together with its `CbrtSpec64`. -/
structure CertifiedCbrt where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : CbrtSpec64 fn.run p

/-- A binary64 MathriIR function together with its `CbrtSpec64CR`. -/
structure CertifiedCbrtCR where
  fn : Mathri.IR.Fn1D
  theorem_ : String
  sound : CbrtSpec64CR fn.run

/-- The binary64 interval version of `cbrt`: on every finite input a strict enclosure of `∛x`
(`Mathri.F64.EnclX`; `[x, x]` at `±0`, where `∛x = x`), `[±∞, ±∞]` at `±∞`, `[NaN, NaN]` on NaN. -/
def CbrtSpec64In (f : Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x : Binary64, Fin64 x → EnclX (f x).1 (f x).2 (cbrt (val x))) ∧
  f inf64 = (inf64, inf64) ∧ f ninf64 = (ninf64, ninf64) ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  (∀ x : Binary64, Fin64 x → val x = 0 → f x = (x, x))

/-- A binary64 MathriIR interval function together with its `CbrtSpec64In`. -/
structure CertifiedCbrtIn where
  fn : Mathri.IR.Fn1DI
  theorem_ : String
  sound : CbrtSpec64In fn.run

end Mathri.Cbrt
