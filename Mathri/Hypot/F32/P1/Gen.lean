/-
`mathri_hypotf_p1` (docs/hypotf.md): the binary32 `hypot` within 2 ulp, `√(x·x + y·y)` in binary32, with no
axiom and no FMA (`Mathri.Hypot.F32.p1Fn_spec`).
-/
module

public import Mathri.Hypot.F32.P1.Fn

@[expose] public section

namespace Mathri.Hypot.F32.P1.Gen

/-- Within 2 ulp. -/
def certified : CertifiedHypotf where
  fn := p1Fn "mathri_hypotf_p1"
  p := 1
  theorem_ := "Mathri.Hypot.F32.p1Fn_spec"
  sound := p1Fn_spec _

end Mathri.Hypot.F32.P1.Gen
