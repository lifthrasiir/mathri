/-
`mathri_cotpif_p0` (docs/cotpi.md) without FMA: `cot(πx)` in binary32 within one ulp, with no axiom. The program
with FMA is `Mathri.Special.Cotpi.F32.P0.Row`.
-/
module

public import Mathri.Special.Cotpi.F32.Fn

@[expose] public section

namespace Mathri.Special.Cotpi.F32.P0.Gen

/-- Within one ulp, without FMA. -/
def p0NoFma : Certified32 where
  fn := cFn false "mathri_cotpif_p0"
  p := 0
  theorem_ := "Mathri.Special.Cotpi.F32.P0.Gen.p0NoFma"
  sound := cFn_spec false _

end Mathri.Special.Cotpi.F32.P0.Gen
