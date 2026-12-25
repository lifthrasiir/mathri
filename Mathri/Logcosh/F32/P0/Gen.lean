/-
`mathri_logcoshf_p0`: faithful, with no axiom and no FMA (the same program in both ladders).
-/
module

public import Mathri.Logcosh.F32.P0.Spec

@[expose] public section

namespace Mathri.Logcosh.F32.P0.Gen

/-- `mathri_logcoshf_p0`. -/
def certified : Certified32 where
  fn := ⟨"mathri_logcoshf_p0", ir⟩
  p := 0
  theorem_ := "Mathri.Logcosh.F32.P0.Gen.certified"
  sound := p0_spec _

end Mathri.Logcosh.F32.P0.Gen
