/-
`mathri_log_p1`, the binary64 `log` within 2 ulp with no axiom (`Mathri.Log.lq64Fn_log`): the fast
path of `Mathri.Log2.F64.P1.Fn` in base `e` on positive normal inputs, with the data `PE` checked in
`Mathri.Log2.F64.P1.Data`, and `mathri_log_p0` elsewhere. Without FMA, `p1NoFma`
(`Mathri.Log.lq64nFn_log`): the same data, the products split, and the shell of `cr` on the other
inputs.
-/
module

public import Mathri.Log.F64.P1.Spec
public import Mathri.Log.F64.P1.NoFma
public import Mathri.Log2.F64.P1.Data
public import Mathri.Log.F64.Inst

@[expose] public section

namespace Mathri.Log.F64.P1.Gen

open Mathri.Log Mathri.Log2

/-- Within 2 ulp. -/
def p1 : CertifiedLog where
  fn := lq64Fn Log2.F64.P1.Data.PE (lnpFn Log2.F64.Data.W "mathri_log_p0").body "mathri_log_p1"
  p := 1
  theorem_ := "Mathri.Log.F64.P1.Gen.p1"
  sound := lq64Fn_log Log2.F64.P1.Data.instE
    (lnpFn_faithful Log2.F64.Inst.inst Log2.F64.Inst.pinst _) _

/-- Within 2 ulp, without FMA. -/
def p1NoFma : CertifiedLog where
  fn := lq64nFn Log2.F64.P1.Data.PE "mathri_log_p1"
  p := 1
  theorem_ := "Mathri.Log.F64.P1.Gen.p1NoFma"
  sound := lq64nFn_log Log2.F64.P1.Data.instE _

end Mathri.Log.F64.P1.Gen
