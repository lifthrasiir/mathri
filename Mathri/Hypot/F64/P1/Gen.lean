/-
`mathri_hypot_p1` (docs/hypot.md): the binary64 `hypot` within 2 ulp, `√(x·x + y·y)`, with no axiom and no
FMA (`Mathri.Hypot.F64.p1Fn_spec`).
-/
module

public import Mathri.Hypot.F64.P1.Fn

@[expose] public section

namespace Mathri.Hypot.F64.P1.Gen

/-- Within 2 ulp. -/
def certified : CertifiedHypot where
  fn := p1Fn "mathri_hypot_p1"
  p := 1
  theorem_ := "Mathri.Hypot.F64.p1Fn_spec"
  sound := p1Fn_spec _

end Mathri.Hypot.F64.P1.Gen
