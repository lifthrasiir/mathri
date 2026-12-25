/-
`mathri_sincpi_p0`: the binary64 `sin(πx)/(πx)` within an ulp on every input, with no axiom. It has no FMA, so
that it serves both kinds of targets.
-/
module

public import Mathri.Special.Sincpi.F64.Fn

@[expose] public section

namespace Mathri.Special.Sincpi.F64.P0.Gen

/-- The certified function. -/
def certified : CertifiedSincpi64 where
  fn := pdFn "mathri_sincpi_p0"
  p := 0
  theorem_ := "Mathri.Special.Sincpi.F64.P0.Gen.certified"
  sound := pdFn_spec _

end Mathri.Special.Sincpi.F64.P0.Gen
