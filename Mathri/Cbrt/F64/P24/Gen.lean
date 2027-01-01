/-
`mathri_cbrt_p24` (docs/cbrt.md): the binary64 `cbrt` within `2^24` ulp with no axiom: the table reduction
of `mathri_cbrt_cr` and a polynomial of degree 2 (`Mathri.Cbrt.F64.tabFn_spec`);
`p24NoFma`, the same without FMA. The integer program of `mathri_cbrt_cr` serves the inputs that are
not normal. `Mathri/Cbrt/F64/AnyMode/Fn.lean` has the program of the other rounding modes.
-/
module

public import Mathri.Cbrt.F64.Tab
public import Mathri.Cbrt.F64.CR.Any
public import Mathri.Cbrt.Promise

@[expose] public section

namespace Mathri.Cbrt.F64.P24.Gen

/-- Within `2^24` ulp. -/
def p24 : CertifiedCbrt where
  fn := tabFn true .d2 fn "cbrt_p24_slow" "mathri_cbrt_p24"
  p := 24
  theorem_ := "Mathri.Cbrt.F64.P24.Gen.p24"
  sound := tabFn_spec true .d2 (CR.Any.near (by decide)) _ _

/-- Within `2^24` ulp, without FMA. -/
def p24NoFma : CertifiedCbrt where
  fn := tabFn false .d2 fn "cbrt_p24_slow" "mathri_cbrt_p24"
  p := 24
  theorem_ := "Mathri.Cbrt.F64.P24.Gen.p24NoFma"
  sound := tabFn_spec false .d2 (CR.Any.near (by decide)) _ _

end Mathri.Cbrt.F64.P24.Gen
