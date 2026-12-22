/-
`mathri_expf_p20`: within 2^20 ulp with no axiom, by Schraudolph's trick (`Mathri.Exp.F32.P20.Fn`)
below `87` in magnitude, `mathri_expf_p0` elsewhere; with an FMA, or a product and a sum.
-/
module

public import Mathri.Exp.F32.Inst
public import Mathri.Exp.F32.P20.Fn

@[expose] public section

namespace Mathri.Exp.F32.P20.Gen

open Mathri.Exp Mathri.Exp2

/-- Within 2^20 ulp, below `87` in magnitude by Schraudolph's trick. -/
def p20 : CertifiedExpf where
  fn := epgLFn Mathri.Exp.F32.Inst.E (e2sFastIR false 0x43b8aa3b) "mathri_expf_p20"
  p := 20
  theorem_ := "Mathri.Exp.F32.P20.Gen.p20"
  sound := e2sFn_spec Mathri.Exp.F32.Inst.inst false _

/-- Within 2^20 ulp without FMA (a product and a sum). -/
def p20NoFma : CertifiedExpf where
  fn := epgLFn Mathri.Exp.F32.Inst.E (e2sFastIR true 0x43b8aa3b) "mathri_expf_p20"
  p := 20
  theorem_ := "Mathri.Exp.F32.P20.Gen.p20NoFma"
  sound := e2sFn_spec Mathri.Exp.F32.Inst.inst true _

end Mathri.Exp.F32.P20.Gen
