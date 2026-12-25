/-
`mathri_dawsonf_p0` (docs/dawsonf.md): Dawson's integral within an ulp in round-to-nearest, with no
axiom. The program has no FMA: it serves both ladders.
-/
module

public import Mathri.Special.Dawson.F32.P0.Spec
public import Mathri.Special.Dawson.Promise

@[expose] public section

namespace Mathri.Special.Dawson.F32.P0.Gen

open Mathri.Special.Dawson Mathri.Special.Dawson.F32.Data

/-- `mathri_dawsonf_p0`. -/
def p0 : CertifiedDawsonf where
  fn := shellFn (valIR Q words) "mathri_dawsonf_p0"
  p := 0
  theorem_ := "Mathri.Special.Dawson.F32.P0.Gen.p0"
  sound := p0Fn_spec _

end Mathri.Special.Dawson.F32.P0.Gen
