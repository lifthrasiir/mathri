/-
The binary64 `asinh` (`Mathri.Asinh.F64.Fn`): `mathri_asinh_p0`, faithful with no axiom
(`Mathri.Asinh.asinh64F_faithful`), on the kernel data of the binary64 `log2`
(`Mathri.Log2.F64.Inst`, `Mathri.Log2.F64.Data`). The program needs FMA.
-/
import Mathri.Asinh.F64.Spec
import Mathri.Log2.F64.Inst

namespace Mathri.Asinh.F64.Inst

open Mathri.Asinh Mathri.Log2.F64.Data

/-- The faithful function. -/
def asinh_p0 : CertifiedAsinh where
  fn := asinh64Fn W "mathri_asinh_p0"
  p := 0
  theorem_ := "Mathri.Asinh.F64.Inst.asinh_p0"
  sound := by
    rw [show (asinh64Fn W "mathri_asinh_p0").run = asinh64F W from funext (asinh64Fn_run W _)]
    exact asinh64F_faithful Mathri.Log2.F64.Inst.inst

end Mathri.Asinh.F64.Inst
