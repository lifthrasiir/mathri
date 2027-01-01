/-
`mathri_powm1_p0` (docs/powm1.md): `x^y - 1` in binary64 within one ulp, with no axiom: `p0` with FMA and
`p0NoFma` without.
-/
module

public import Mathri.Special.Powm1.F64.Spec
public import Mathri.Special.Powm1.F64.EndsSpec
public import Mathri.Log2.F64.Inst
public import Mathri.Exp2.F64.Inst

@[expose] public section

namespace Mathri.Special.Powm1.F64.P0.Gen

/-- With FMA: tiny and huge exponents on one path. -/
def p0 : CertifiedPowm1 where
  fn := powm1EFn Mathri.Log2.F64.Data.W Mathri.Exp2.F64.Data.W "mathri_powm1_p0"
  p := 0
  theorem_ := "Mathri.Special.Powm1.F64.P0.Gen.p0"
  sound := powm1EFn_spec Mathri.Log2.F64.Inst.inst Mathri.Exp2.F64.Inst.inst _

/-- Without FMA. -/
def p0NoFma : CertifiedPowm1 where
  fn := powm1Fn true Mathri.Log2.F64.Data.W Mathri.Exp2.F64.Data.W "mathri_powm1_p0"
  p := 0
  theorem_ := "Mathri.Special.Powm1.F64.P0.Gen.p0NoFma"
  sound := powm1Fn_spec true Mathri.Log2.F64.Inst.inst Mathri.Exp2.F64.Inst.inst _

end Mathri.Special.Powm1.F64.P0.Gen
