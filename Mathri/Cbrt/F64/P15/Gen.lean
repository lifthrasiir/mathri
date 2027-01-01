/-
`mathri_cbrt_p15` (docs/cbrt.md): the binary64 `cbrt` within `2^15` ulp with no axiom: the table reduction
of `mathri_cbrt_cr` and a polynomial of degree 3 (`Mathri.Cbrt.F64.tabFn_spec`);
`p15NoFma`, the same without FMA. The integer program of `mathri_cbrt_cr` serves the inputs that are
not normal. `Mathri/Cbrt/F64/AnyMode/Fn.lean` has the program of the other rounding modes.
-/
module

public import Mathri.Cbrt.F64.Tab
public import Mathri.Cbrt.F64.CR.Any
public import Mathri.Cbrt.Promise

@[expose] public section

namespace Mathri.Cbrt.F64.P15.Gen

/-- Within `2^15` ulp. -/
def p15 : CertifiedCbrt where
  fn := tabFn true .d3 fn "cbrt_p15_slow" "mathri_cbrt_p15"
  p := 15
  theorem_ := "Mathri.Cbrt.F64.P15.Gen.p15"
  sound := tabFn_spec true .d3 (CR.Any.near (by decide)) _ _

/-- Within `2^15` ulp, without FMA. -/
def p15NoFma : CertifiedCbrt where
  fn := tabFn false .d3 fn "cbrt_p15_slow" "mathri_cbrt_p15"
  p := 15
  theorem_ := "Mathri.Cbrt.F64.P15.Gen.p15NoFma"
  sound := tabFn_spec false .d3 (CR.Any.near (by decide)) _ _

end Mathri.Cbrt.F64.P15.Gen
