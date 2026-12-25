/-
`mathri_cbrtf_p2` (docs/cbrtf.md): the binary32 `cbrt` within `2^2` ulp in every rounding mode with no
axiom (`any`): the table reduction of `mathri_cbrtf_cr` and a polynomial of degree 2 in binary64
(`Mathri.Cbrt.F32.q2Fn_specM`); `p2NoFma`, the same without FMA.
-/
module

public import Mathri.Cbrt.F32.P2.Fn
public import Mathri.Cbrt.Promise

@[expose] public section

namespace Mathri.Cbrt.F32.P2.Gen

/-- Within `2^2` ulp in every mode. -/
def p2 : CertifiedCbrtf where
  fn := q2Fn true "cbrtf_p2_slow" "mathri_cbrtf_p2"
  p := 2
  theorem_ := "Mathri.Cbrt.F32.P2.Gen.p2"
  sound := q2Fn_spec true _ _

/-- Within `2^2` ulp in every mode, without FMA. -/
def p2NoFma : CertifiedCbrtf where
  fn := q2Fn false "cbrtf_p2_slow" "mathri_cbrtf_p2"
  p := 2
  theorem_ := "Mathri.Cbrt.F32.P2.Gen.p2NoFma"
  sound := q2Fn_spec false _ _

/-- `mathri_cbrtf_p2` in every rounding mode. -/
theorem any (m : IR.Mode) : CbrtSpec32 (p2.fn.runM m) 2 := q2Fn_specM m true _ _

/-- The FMA-free `mathri_cbrtf_p2` in every rounding mode. -/
theorem noFma_any (m : IR.Mode) : CbrtSpec32 (p2NoFma.fn.runM m) 2 := q2Fn_specM m false _ _

end Mathri.Cbrt.F32.P2.Gen
