/-
`mathri_invgdf_p0`: faithful, with no axiom and no FMA (the same program in both ladders).
-/
module

public import Mathri.Invgd.F32.P0.Spec

@[expose] public section

namespace Mathri.Invgd.F32.P0.Gen

/-- `mathri_invgdf_p0`. -/
def certified : Certified32 where
  fn := ⟨"mathri_invgdf_p0", ir⟩
  p := 0
  theorem_ := "Mathri.Invgd.F32.P0.Gen.certified"
  sound := p0_spec _

end Mathri.Invgd.F32.P0.Gen
