/-
`mathri_gdf_p0`: faithful, with no axiom and no FMA (the same program in both ladders).
-/
module

public import Mathri.Gd.F32.P0.Spec

@[expose] public section

namespace Mathri.Gd.F32.P0.Gen

/-- `mathri_gdf_p0`. -/
def certified : Certified32 where
  fn := ⟨"mathri_gdf_p0", ir⟩
  p := 0
  theorem_ := "Mathri.Gd.F32.P0.Gen.certified"
  sound := p0_spec _

end Mathri.Gd.F32.P0.Gen
