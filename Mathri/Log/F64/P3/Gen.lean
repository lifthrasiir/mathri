/-
`mathri_log_p3`, the binary64 `log` within 2^3 ulp with no axiom (`Mathri.Log.lr64Fn_log`): the
fast path of `Mathri.Log2.F64.PnFn` in base `e` on positive normal inputs, with the data `PE`
checked in `Mathri.Log2.F64.P3.Data`, and `mathri_log_p0` elsewhere. It needs FMA. Without FMA, `p3NoFma`
(`Mathri.Log.lr3nFn_log`): the same data, `z·R` and `k·C` split into exact products, and the
FMA-free `p0` elsewhere.
-/
module

public import Mathri.Log.F64.PnSpec
public import Mathri.Log2.F64.P3.Data
public import Mathri.Log.F64.Inst
public import Mathri.Log.F64.P3.NoFma
public import Mathri.Log2.F64.P3.NoFma.Kernel

@[expose] public section

namespace Mathri.Log.F64.P3.Gen

open Mathri.Log Mathri.Log2

/-- Within 2^3 ulp. -/
def p3 : CertifiedLog where
  fn := lr64Fn Log2.F64.P3.Data.PE Log2.F64.P3.Data.QE (lnpFn Log2.F64.Data.W "mathri_log_p0").body
    "mathri_log_p3"
  p := 3
  theorem_ := "Mathri.Log.F64.P3.Gen.p3"
  sound := lr64Fn_log Log2.F64.P3.Data.instE
    (lnpFn_faithful Log2.F64.Inst.inst Log2.F64.Inst.pinst _) _

/-- Within 2^3 ulp, without FMA. -/
def p3NoFma : CertifiedLog where
  fn := lr3nFn Log2.F64.P3.Data.PE (lrq5n _ _ _ _ _ _ _ _ _ _ Log2.F64.P3.Data.okE)
    Log.F64.Inst.p0NoFma.fn.body "mathri_log_p3"
  p := 3
  theorem_ := "Mathri.Log.F64.P3.Gen.p3NoFma"
  sound := lr3nFn_log (f0 := Log.F64.Inst.p0NoFma.fn)
    (Log2.F64.P3.Data.instE.ofQc (lrq5n _ _ _ _ _ _ _ _ _ _ Log2.F64.P3.Data.okE) rfl) rfl
    (by norm_num) (by norm_num [baseLUp]) Log.F64.Inst.p0NoFma.sound _

end Mathri.Log.F64.P3.Gen
