/-
`mathri_ndtr_p5` (`Mathri.Special.Ndtr.p5_spec`): within `2^5` ulp, with no axiom and no FMA (the same program
in both ladders).
-/
module

public import Mathri.Special.Ndtr.F64.P5.Spec

@[expose] public section

namespace Mathri.Special.Ndtr.F64.P5.Gen

open Mathri.Special.Ndtr

/-- `mathri_ndtr_p5`. -/
def p5 : Certified64 where
  fn := ⟨"mathri_ndtr_p5", ndtr64IR⟩
  p := 5
  theorem_ := "Mathri.Special.Ndtr.F64.P5.Gen.p5"
  sound := p5_spec _

end Mathri.Special.Ndtr.F64.P5.Gen
