/-
The promises of the natural logarithms.

`log x` is defined for `x > 0`, and every finite positive input has a finite result (its magnitude
is below `104` for binary32 and `745` for binary64). The functions return it within the stated ulps,
or correctly rounded. The other inputs are those of `log2` (`Mathri.Log2.Log2SpecEnds32`,
`Log2SpecEnds64`): `±0` give `-∞`, negative inputs (`-∞` included) give NaN, `+∞` gives `+∞`, and
NaN gives NaN.
-/
module

public import Mathri.Log2.Spec
public import Mathri.F64.Directed

@[expose] public section

namespace Mathri.Log

open Mathri.F32 Mathri.Log2 FloatLib.Floats

/-- Within `2^p` binary32 ulp of `log x` on every finite positive input, and the special inputs. -/
def LogSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → 0 < val x →
    Fin32 (f x) ∧ |val (f x) - Real.log (val x)| ≤ 2 ^ p * ulp (Real.log (val x))) ∧
  Log2SpecEnds32 f

/-- A binary32 MathriIR function together with its `LogSpec32`. -/
structure CertifiedLogf where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : LogSpec32 fn.run p

/-- Correct rounding: `RN(log x)` on every finite positive input, and the special inputs. -/
def LogSpec32CR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → 0 < val x →
    Fin32 (f x) ∧ val (f x) = Formats.BinaryInterchange.Model.roundAt fmt (Real.log (val x))) ∧
  Log2SpecEnds32 f

/-- A binary32 MathriIR function together with its `LogSpec32CR`. -/
structure CertifiedLogfCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : LogSpec32CR fn.run

/-- The interval version: on every finite positive input an enclosure of `log x`
(`Mathri.F32.Encl`), and the special inputs as `log2f_in`'s. -/
def LogSpec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → 0 < val x → EnclX (f x).1 (f x).2 (Real.log (val x))) ∧
  Log2SpecEnds32In f

/-- A binary32 MathriIR interval function together with its `LogSpec32In`. -/
structure CertifiedLogfIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : LogSpec32In fn.run

/-! ## binary64 -/

/-- Within `2^p` binary64 ulp of `log x` on every finite positive input, and the special inputs. -/
def LogSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → 0 < F64.val x →
    F64.Fin64 (f x) ∧
      |F64.val (f x) - Real.log (F64.val x)| ≤ 2 ^ p * F64.ulp (Real.log (F64.val x))) ∧
  Log2SpecEnds64 f

/-- A binary64 MathriIR function together with its `LogSpec64`. -/
structure CertifiedLog where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : LogSpec64 fn.run p

/-- Correct rounding: `RN(log x)` on every finite positive input, and the special inputs. -/
def LogSpec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → 0 < F64.val x →
    F64.Fin64 (f x) ∧
      F64.val (f x) = Formats.BinaryInterchange.Model.roundAt F64.fmt (Real.log (F64.val x))) ∧
  Log2SpecEnds64 f

/-- A binary64 MathriIR function together with its `LogSpec64CR`. -/
structure CertifiedLogCR where
  fn : Mathri.IR.Fn1D
  theorem_ : String
  sound : LogSpec64CR fn.run

/-- The binary64 interval version: on every finite positive input a strict enclosure of `log x`
(`Mathri.F64.EnclX`: `[+0, +0]` at `x = 1`, the only exact value), and the special inputs of
`log2`'s. -/
def LogSpec64In (f : Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → 0 < F64.val x → F64.EnclX (f x).1 (f x).2 (Real.log (F64.val x))) ∧
  Log2SpecEnds64In f

/-- A binary64 MathriIR interval function together with its `LogSpec64In`. -/
structure CertifiedLogIn where
  fn : Mathri.IR.Fn1DI
  theorem_ : String
  sound : LogSpec64In fn.run

end Mathri.Log
