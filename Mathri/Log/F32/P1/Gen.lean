/-
`mathri_logf_p1`, the binary32 `log` within 2 ulp with no axiom (`Mathri.Log.lq32Fn_log`): the fast
path of `Mathri.Log2.F32.P1.Fn` in base `e` on positive normal inputs, with the data `PE` checked in
`Mathri.Log2.F32.P1.Data`, and `mathri_logf_p0` elsewhere.
-/
import Mathri.Log.F32.P1.Spec
import Mathri.Log2.F32.P1.Data
import Mathri.Log.F32.Inst

namespace Mathri.Log.F32.P1.Gen

open Mathri.Log Mathri.Log2

/-- Within 2 ulp. -/
def p1 : CertifiedLogf where
  fn := lq32Fn Log2.F32.P1.Data.PE Log.F32.Inst.p0.fn.body "mathri_logf_p1"
  p := 1
  theorem_ := "Mathri.Log.F32.P1.Gen.p1"
  sound := lq32Fn_log Log2.F32.P1.Data.instE Log.F32.Inst.p0.sound _

end Mathri.Log.F32.P1.Gen
