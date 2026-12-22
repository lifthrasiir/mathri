/-
`mathri_exp10f_p20`: within 2^20 ulp with no axiom, by Schraudolph's trick
(`Mathri.Exp10.F32.P20.Fn`) below `37.5` in magnitude, `mathri_exp10f_p0` elsewhere; with an FMA,
or a product and a sum.
-/
module

public import Mathri.Exp10.F32.Inst
public import Mathri.Exp10.F32.PnFn
public import Mathri.Exp10.F32.P20.Fn

@[expose] public section

namespace Mathri.Exp10.F32.P20.Gen

open Mathri.Exp10 Mathri.Exp2 Mathri.Exp10.F32.Inst

/-- Within 2^20 ulp, below `37.5` in magnitude by Schraudolph's trick. -/
def p20 : CertifiedExp10f where
  fn := e10pLFn (e2sFastIR false 0x44549a78) (e10FnFma E "mathri_exp10f_p0").body
    "mathri_exp10f_p20"
  p := 20
  theorem_ := "Mathri.Exp10.F32.P20.Gen.p20"
  sound := e10pLFn_spec (by norm_num) (e2sFast_exp10_ulp false _)
    (exp10Spec32_rn (e10FnFma_faithful inst poly63 "mathri_exp10f_p0" .nearest))

/-- Within 2^20 ulp without FMA (a product and a sum). -/
def p20NoFma : CertifiedExp10f where
  fn := e10pLFn (e2sFastIR true 0x44549a78) (e10FnB E "mathri_exp10f_p0").body
    "mathri_exp10f_p20"
  p := 20
  theorem_ := "Mathri.Exp10.F32.P20.Gen.p20NoFma"
  sound := e10pLFn_spec (by norm_num) (e2sFast_exp10_ulp true _)
    (exp10Spec32_rn (e10FnB_faithful inst poly63 "mathri_exp10f_p0" .nearest))

end Mathri.Exp10.F32.P20.Gen
