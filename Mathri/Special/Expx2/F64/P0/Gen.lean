/-
`mathri_expx2_p0` (`Mathri.Special.Expx2.p0_spec`): faithful, with no axiom and no FMA (the same program in both
ladders).
-/
module

public import Mathri.Special.Expx2.F64.P0.Spec

@[expose] public section

namespace Mathri.Special.Expx2.F64.P0.Gen

open Mathri.Special.Expx2 Mathri.Special.Ndtr

/-- `mathri_expx2_p0`. -/
def p0 : Certified64 where
  fn := ⟨"mathri_expx2_p0", shellIR wTinySq wHi64 wHi64 0x3ff0000000000000 0x7ff0000000000000#64 sqDDIR⟩
  p := 0
  theorem_ := "Mathri.Special.Expx2.F64.P0.Gen.p0"
  sound := p0_spec _

end Mathri.Special.Expx2.F64.P0.Gen
