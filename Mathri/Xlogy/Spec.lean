/-
The promises of `xlogyf`: `x·log(y)`, by the shared promise of these products (`Mathri.F32.XLog`):
`x = ±0` gives `+0` whatever `y` is, but for a NaN.
-/
module

public import Mathri.F32.XLog

@[expose] public section

namespace Mathri.Xlogy

open FloatLib.Floats

/-- `log(y)`. -/
noncomputable def lg (y : ℝ) : ℝ := Real.log y

/-- Within `2^p` binary32 ulp of `x·log(y)` for finite `x` and finite `y > 0`, or an infinity where
that leaves the finite range; and the special inputs. -/
def XlogySpec32 (f : Binary32 → Binary32 → Binary32) (p : ℤ) : Prop := F32.XLog.Spec32 lg (0) 1 f p

/-- Correct rounding, and the special inputs. -/
def XlogySpec32CR (f : Binary32 → Binary32 → Binary32) : Prop := F32.XLog.Spec32CR lg (0) 1 f

/-- A binary32 MathriIR function together with its `XlogySpec32`. -/
structure CertifiedXlogyf where
  fn : Mathri.IR.Fn2
  p : ℤ
  theorem_ : String
  sound : XlogySpec32 fn.run p

end Mathri.Xlogy
