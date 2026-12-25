/-
`mathri_expmx2_p0` (`Mathri.Special.Expmx2.p0_spec`): faithful, with no axiom and no FMA (the same program in both
ladders).
-/
module

public import Mathri.Special.Expmx2.F64.P0.Spec

@[expose] public section

namespace Mathri.Special.Expmx2.F64.P0.Gen

open Mathri.Special.Expmx2 Mathri.Special.Ndtr

/-- `mathri_expmx2_p0`. -/
def p0 : Certified64 where
  fn := ⟨"mathri_expmx2_p0", shellIR wTinySq wHi64 wSub 0x3ff0000000000000 0#64 nsqDDIR⟩
  p := 0
  theorem_ := "Mathri.Special.Expmx2.F64.P0.Gen.p0"
  sound := p0_spec _

end Mathri.Special.Expmx2.F64.P0.Gen
