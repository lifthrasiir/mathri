/-
`mathri_cosm1_p0`: the binary64 `cos(x) - 1` within an ulp on every input, with no axiom. It has no FMA, so
that it serves both kinds of targets.
-/
module

public import Mathri.Cosm1.F64.Fn

@[expose] public section

namespace Mathri.Cosm1.F64.P0.Gen

/-- The certified function. -/
def certified : CertifiedCosm164 where
  fn := cdFn "mathri_cosm1_p0"
  p := 0
  theorem_ := "Mathri.Cosm1.F64.P0.Gen.certified"
  sound := cdFn_spec _

end Mathri.Cosm1.F64.P0.Gen
