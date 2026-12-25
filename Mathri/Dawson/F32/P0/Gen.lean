/-
`mathri_dawsonf_p0` (docs/dawsonf.md): Dawson's integral within an ulp in round-to-nearest, with no
axiom. The program has no FMA: it serves both ladders.
-/
module

public import Mathri.Dawson.F32.P0.Spec
public import Mathri.Dawson.Promise

@[expose] public section

namespace Mathri.Dawson.F32.P0.Gen

open Mathri.Dawson Mathri.Dawson.F32.Data

/-- `mathri_dawsonf_p0`. -/
def p0 : CertifiedDawsonf where
  fn := shellFn (valIR Q words) "mathri_dawsonf_p0"
  p := 0
  theorem_ := "Mathri.Dawson.F32.P0.Gen.p0"
  sound := p0Fn_spec _

end Mathri.Dawson.F32.P0.Gen
