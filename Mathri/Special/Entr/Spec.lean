/-
The promises of `entrf` and `entr`: `entr x = -x·log x` for `x > 0`, and `+0` at `±0`, its limit there. It is
`-∞` below 0, as a concave function is off its domain, `-∞` included, and `-∞` at `+∞`; a NaN gives
NaN.
-/
module

public import Mathri.Special.F32.XLog
public import Mathri.Special.F64.XLog

@[expose] public section

namespace Mathri.Special.Entr

open FloatLib.Floats

/-- `-x·log x`. -/
noncomputable def value (x : ℝ) : ℝ := -(x * Real.log x)

/-! ## binary32 -/

section
open Mathri.F32

/-- The special inputs of `entrf`. -/
def EntrEnds32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = zero32) ∧
  (∀ x : Binary32, Fin32 x → val x < 0 → f x = ninf32) ∧ f inf32 = ninf32 ∧ f ninf32 = ninf32

/-- Within `2^p` binary32 ulp of `-x·log x` on every finite `x > 0`, or `-∞` where that leaves the finite
range (`Mathri.F32.XLog.Close`); and the special inputs. -/
def EntrSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → 0 < val x → XLog.Close (f x) (value (val x)) p) ∧ EntrEnds32 f

/-- Correct rounding on every finite `x > 0`; and the special inputs. -/
def EntrSpec32CR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → 0 < val x → XLog.Round (f x) (value (val x))) ∧ EntrEnds32 f

/-- A binary32 MathriIR function together with its `EntrSpec32`. -/
structure CertifiedEntrf where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : EntrSpec32 fn.run p

end

/-! ## binary64 -/

section
open Mathri.F64

/-- The special inputs of `entr`, as `EntrEnds32`. -/
def EntrEnds64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary64, Fin64 x → val x = 0 → f x = zero64) ∧
  (∀ x : Binary64, Fin64 x → val x < 0 → f x = ninf64) ∧ f inf64 = ninf64 ∧ f ninf64 = ninf64

/-- Within `2^p` binary64 ulp of `-x·log x` on every finite `x > 0`, or `-∞` where that leaves the finite
range (`Mathri.F64.Close64`); and the special inputs. -/
def EntrSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, Fin64 x → 0 < val x → Close64 (f x) (value (val x)) p) ∧ EntrEnds64 f

/-- Correct rounding on every finite `x > 0`; and the special inputs. -/
def EntrSpec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, Fin64 x → 0 < val x → RN64 (f x) (value (val x))) ∧ EntrEnds64 f

/-- A binary64 MathriIR function together with its `EntrSpec64`. -/
structure CertifiedEntr where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : EntrSpec64 fn.run p

end

end Mathri.Special.Entr
