/-
`mathri_exp2f_p20`: within 2^20 ulp with no axiom, by Schraudolph's trick (`Mathri.Exp2.F32.P20.Fn`)
with an FMA below `125` in magnitude, `mathri_exp2f_p0` elsewhere.
-/
module

public import Mathri.Exp2.F32.Inst
public import Mathri.Exp2.F32.P20.Fn

@[expose] public section

namespace Mathri.Exp2.F32.P20.Gen

open Mathri.Exp2

/-- Within 2^20 ulp, below `125` in magnitude by Schraudolph's trick. -/
def p20 : CertifiedExp2f where
  fn := e2gLFn Mathri.Exp2.F32.Inst.W (e2sFastIR false 0x43800000) "mathri_exp2f_p20"
  p := 20
  theorem_ := "Mathri.Exp2.F32.P20.Gen.p20"
  sound := e2sFn_spec Mathri.Exp2.F32.Inst.inst false _

/-- Within 2^20 ulp without FMA (a product and a sum). -/
def p20NoFma : CertifiedExp2f where
  fn := e2gLFn Mathri.Exp2.F32.Inst.W (e2sFastIR true 0x43800000) "mathri_exp2f_p20"
  p := 20
  theorem_ := "Mathri.Exp2.F32.P20.Gen.p20NoFma"
  sound := e2sFn_spec Mathri.Exp2.F32.Inst.inst true _

end Mathri.Exp2.F32.P20.Gen
