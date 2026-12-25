/-
The promises of `xlog1pyf` and `xlog1py`: `x·log(1 + y)`, by the shared promise of these products
(`Mathri.Special.F32.XLog`, `Mathri.Special.F64.XLog`):
`x = ±0` gives `+0` whatever `y` is, but for a NaN.
-/
module

public import Mathri.Special.F32.XLog
public import Mathri.Special.F64.XLog

@[expose] public section

namespace Mathri.Special.Xlog1py

open FloatLib.Floats

/-- `log(1 + y)`. -/
noncomputable def lg (y : ℝ) : ℝ := Real.log (1 + y)

/-- Within `2^p` binary32 ulp of `x·log(1 + y)` for finite `x` and finite `y > -1`, or an infinity where
that leaves the finite range; and the special inputs. -/
def Xlog1pySpec32 (f : Binary32 → Binary32 → Binary32) (p : ℤ) : Prop := F32.XLog.Spec32 lg (-1) 0 f p

/-- Correct rounding, and the special inputs. -/
def Xlog1pySpec32CR (f : Binary32 → Binary32 → Binary32) : Prop := F32.XLog.Spec32CR lg (-1) 0 f

/-- A binary32 MathriIR function together with its `Xlog1pySpec32`. -/
structure CertifiedXlog1pyf where
  fn : Mathri.IR.Fn2
  p : ℤ
  theorem_ : String
  sound : Xlog1pySpec32 fn.run p

/-- Within `2^p` binary64 ulp of `x·log(1 + y)` for finite `x` and finite `y > -1`, or an infinity where
that leaves the finite range; and the special inputs. -/
def Xlog1pySpec64 (f : Binary64 → Binary64 → Binary64) (p : ℤ) : Prop := F64.XLog.Spec64 lg (-1) 0 f p

/-- Correct rounding, and the special inputs. -/
def Xlog1pySpec64CR (f : Binary64 → Binary64 → Binary64) : Prop := F64.XLog.Spec64CR lg (-1) 0 f

/-- A binary64 MathriIR function together with its `Xlog1pySpec64`. -/
structure CertifiedXlog1py where
  fn : Mathri.IR.Fn2D
  p : ℤ
  theorem_ : String
  sound : Xlog1pySpec64 fn.run p

end Mathri.Special.Xlog1py
