/-
`mathri_tan_p0`: the faithful binary64 `tan` (within one ulp), on every input, with no axiom: the kernel of the
first stage of `mathri_tan_cr` without its rounding test (`Mathri.Tan.tqP0Fn`), and
`Mathri.Tan.F64.P0.XInst.certified` as the slow path.
-/
module

public import Mathri.Tan.F64.P0.XInst
public import Mathri.Tan.F64.CR.QuickUse
import Mathri.Sin.F64.CR.FastTable

@[expose] public section

namespace Mathri.Tan.F64.P0.Gen

open Mathri.Sin Mathri.Tan Mathri.Sin.F64.TableData

/-- The certified function. -/
def certified : CertifiedTan64 where
  fn := tqP0Fn "mathri_tan_p0" T.ws "tan_p0_full" XInst.certified.fn
  p := 0
  theorem_ := "Mathri.Tan.F64.P0.Gen.certified"
  sound := tqP0Fn_spec T_ok d1TabCR_ok T_rot XInst.certified.sound _ _

end Mathri.Tan.F64.P0.Gen
