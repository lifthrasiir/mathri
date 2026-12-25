/-
`mathri_dawson_p4` (docs/dawson.md): the binary64 `dawson` within 16 ulp in round-to-nearest, with no
axiom, on the tables of `dawsonf`. The program has no FMA: it serves both ladders.
-/
module

public import Mathri.Dawson.F64.P4.Spec
public import Mathri.Dawson.Promise

@[expose] public section

namespace Mathri.Dawson.F64.P4.Gen

/-- `mathri_dawson_p4`. -/
def p4 : CertifiedDawson where
  fn := daFn F32.Data.Q F32.Data.words "mathri_dawson_p4"
  p := 4
  theorem_ := "Mathri.Dawson.F64.P4.Gen.p4"
  sound := daFn_spec _

end Mathri.Dawson.F64.P4.Gen
