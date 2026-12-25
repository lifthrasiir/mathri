/-
The promises of `logaddexpf`: `log(e^x + e^y)` (`value`), defined for every pair of reals. It is
never 0 at two binary32 inputs, but can come very near.

The infinite inputs follow the definition with `e^(+∞) = ∞`, `e^(-∞) = 0`, `log 0 = -∞`: an input
`+∞` gives `+∞`, and an input `-∞` gives the other input as it is. A NaN gives NaN, against an
infinity too.
-/
module

public import Mathri.F32.Special
public import Mathri.F32.Directed
public import Mathri.IR

@[expose] public section

namespace Mathri.Special.Logaddexp

open FloatLib.Floats

/-- `log(e^x + e^y)`. -/
noncomputable def value (x y : ℝ) : ℝ := Real.log (Real.exp x + Real.exp y)

open Mathri.F32

/-- The special inputs of `logaddexpf`: a NaN gives NaN; otherwise `+∞` gives `+∞`, and `-∞` gives the
other input. -/
def LogaddexpEnds32 (f : Binary32 → Binary32 → Binary32) : Prop :=
  (∀ x y : Binary32, ExecFloat.Binary.isNaN x = true ∨ ExecFloat.Binary.isNaN y = true →
    ExecFloat.Binary.isNaN (f x y) = true) ∧
  (∀ y : Binary32, ExecFloat.Binary.isNaN y = false → f inf32 y = inf32 ∧ f y inf32 = inf32) ∧
  (∀ y : Binary32, ExecFloat.Binary.isNaN y = false → f ninf32 y = y ∧ f y ninf32 = y)

/-- Within `2^p` binary32 ulp of `log(e^x + e^y)` on every pair of finite inputs; and the special
inputs. -/
def LogaddexpSpec32 (f : Binary32 → Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x y : Binary32, Fin32 x → Fin32 y →
    Fin32 (f x y) ∧
      |val (f x y) - value (val x) (val y)| ≤ 2 ^ p * ulp (value (val x) (val y))) ∧
  LogaddexpEnds32 f

/-- Correct rounding on every pair of finite inputs; and the special inputs. -/
def LogaddexpSpec32CR (f : Binary32 → Binary32 → Binary32) : Prop :=
  (∀ x y : Binary32, Fin32 x → Fin32 y →
    Fin32 (f x y) ∧
      val (f x y) = Formats.BinaryInterchange.Model.roundAt fmt (value (val x) (val y))) ∧
  LogaddexpEnds32 f

/-- A binary32 MathriIR function together with its `LogaddexpSpec32`. -/
structure CertifiedLogaddexpf where
  fn : Mathri.IR.Fn2
  p : ℤ
  theorem_ : String
  sound : LogaddexpSpec32 fn.run p

end Mathri.Special.Logaddexp
