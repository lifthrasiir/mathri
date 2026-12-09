/-
The binary64 `cosh` (`Mathri.Sinh.F64.Fn`) on the binary64 `exp`'s kernel
(`Mathri.Exp.F64.Inst.E`): `mathri_cosh_p0`, faithful with no axiom. The program needs FMA.
-/
import Mathri.Sinh.F64.Spec
import Mathri.Exp.F64.Inst

namespace Mathri.Sinh.F64.Inst

open Mathri.Sinh

/-- The faithful function. -/
def cosh_p0 : CertifiedCosh where
  fn := coshFn64 Mathri.Exp.F64.Inst.E "mathri_cosh_p0"
  p := 0
  theorem_ := "Mathri.Sinh.F64.Inst.cosh_p0"
  sound := coshFn64_spec Mathri.Exp.F64.Inst.inst _

end Mathri.Sinh.F64.Inst
