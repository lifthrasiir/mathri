/-
`mathri_sinc_p0`: the binary64 `sin(x)/x` within an ulp on every input, with no axiom. It has no FMA, so
that it serves both kinds of targets.
-/
module

public import Mathri.Special.Sinc.F64.Fn

@[expose] public section

namespace Mathri.Special.Sinc.F64.P0.Gen

/-- The certified function. -/
def certified : CertifiedSinc64 where
  fn := sdFn "mathri_sinc_p0"
  p := 0
  theorem_ := "Mathri.Special.Sinc.F64.P0.Gen.certified"
  sound := sdFn_spec _

end Mathri.Special.Sinc.F64.P0.Gen
