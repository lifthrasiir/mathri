/-
`mathri_logf_p16`, the binary32 `log` within 2^16 ulp with no axiom (`Mathri.Log.lp32Fn_log`): the
fast path of `Mathri.Log2.F32.PnFn` in base `e` on positive normal inputs, with the data `PE`
checked in `Mathri.Log2.F32.P16.Data`, and `mathri_logf_p0` elsewhere.
-/
module

public import Mathri.Log.F32.PnSpec
public import Mathri.Log2.F32.P16.Data
public import Mathri.Log.F32.Inst

@[expose] public section

namespace Mathri.Log.F32.P16.Gen

open Mathri.Log Mathri.Log2

/-- Within `2^16` ulp. -/
def p16 : CertifiedLogf where
  fn := lp32Fn Log2.F32.P16.Data.PE Log.F32.Inst.p0.fn.body "mathri_logf_p16"
  p := 16
  theorem_ := "Mathri.Log.F32.P16.Gen.p16"
  sound := lp32Fn_log Log2.F32.P16.Data.instE Log.F32.Inst.p0.sound _

end Mathri.Log.F32.P16.Gen
