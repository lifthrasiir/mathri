/-
`mathri_npdf_p0` (`Mathri.Special.Npdf.p0_spec`): faithful, with no axiom and no FMA (the same program in both
ladders).
-/
module

public import Mathri.Special.Npdf.F64.P0.Spec

@[expose] public section

namespace Mathri.Special.Npdf.F64.P0.Gen

open Mathri.Special.Npdf Mathri.Special.Ndtr

/-- `mathri_npdf_p0`. -/
def p0 : Certified64 where
  fn := ⟨"mathri_npdf_p0", shellIR wTinySq wHi64 wSub wC64 0#64 expDDIR⟩
  p := 0
  theorem_ := "Mathri.Special.Npdf.F64.P0.Gen.p0"
  sound := p0_spec _

end Mathri.Special.Npdf.F64.P0.Gen
