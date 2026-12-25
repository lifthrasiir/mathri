/-
`mathri_shif_p0` (docs/shif.md): the hyperbolic sine integral within an ulp in round-to-nearest, with no
axiom. The program has no FMA: it serves both ladders.
-/
module

public import Mathri.Special.Shi.F32.P0.Spec
public import Mathri.Special.Shi.Promise

@[expose] public section

namespace Mathri.Special.Shi.F32.P0.Gen

/-- `mathri_shif_p0`. -/
def p0 : CertifiedShif where
  fn := shellFn valIR "mathri_shif_p0"
  p := 0
  theorem_ := "Mathri.Special.Shi.F32.P0.Gen.p0"
  sound := p0Fn_spec _

end Mathri.Special.Shi.F32.P0.Gen
