/-
`mathri_log_p26`, the binary64 `log` within 2^26 ulp with no axiom (`Mathri.Log.lr64Fn_log`): the
fast path of `Mathri.Log2.F64.PnFn` in base `e` on positive normal inputs, with the data `PE`
checked in `Mathri.Log2.F64.P26.Data`, and `mathri_log_p0` elsewhere. It needs FMA.
-/
module

public import Mathri.Log.F64.PnSpec
public import Mathri.Log2.F64.P26.Data
public import Mathri.Log.F64.Inst

@[expose] public section

namespace Mathri.Log.F64.P26.Gen

open Mathri.Log Mathri.Log2

/-- Within 2^26 ulp. -/
def p26 : CertifiedLog where
  fn := lr64Fn Log2.F64.P26.Data.PE Log2.F64.P26.Data.QE (lnpFn Log2.F64.Data.W "mathri_log_p0").body
    "mathri_log_p26"
  p := 26
  theorem_ := "Mathri.Log.F64.P26.Gen.p26"
  sound := lr64Fn_log Log2.F64.P26.Data.instE
    (lnpFn_faithful Log2.F64.Inst.inst Log2.F64.Inst.pinst _) _

end Mathri.Log.F64.P26.Gen
