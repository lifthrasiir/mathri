/-
The binary64 `atan2` p0 (`Mathri.Atan2.atan2Fn` with the tiny branch `a2DivIR` and the tail
`a2TailP0IR`) on the core of the binary64 `atan` p0 (`Mathri.Atan.F64.P0.Data`):
`mathri_atan2_p0`, faithful with no axiom, with FMA and without (`…NoFma`).
-/
module

public import Mathri.Atan2.F64.P0.Spec
public import Mathri.Atan2.Promise
public import Mathri.Atan.F64.P0.Inst

@[expose] public section

namespace Mathri.Atan2.F64.P0.Inst

open Mathri.Atan2 Mathri.Atan.F64.P0.Data

/-- `mathri_atan2_p0` with FMA. -/
def atan2_p0 : CertifiedAtan2 where
  fn := atan2Fn a2DivIR (a2TailP0IR true W) "mathri_atan2_p0"
  p := 0
  theorem_ := "Mathri.Atan2.F64.P0.Inst.atan2_p0"
  sound := by
    rw [funext₂ (atan2Fn_run (a2DivIR_ok _) (a2TailP0_ok _ true W) _)]
    exact atan2G_p0 Mathri.Atan.F64.P0.Inst.ker

/-- `mathri_atan2_p0` without FMA. -/
def atan2_p0NoFma : CertifiedAtan2 where
  fn := atan2Fn a2DivIR (a2TailP0IR false W) "mathri_atan2_p0"
  p := 0
  theorem_ := "Mathri.Atan2.F64.P0.Inst.atan2_p0NoFma"
  sound := by
    rw [funext₂ (atan2Fn_run (a2DivIR_ok _) (a2TailP0_ok _ false W) _)]
    exact atan2G_p0 Mathri.Atan.F64.P0.Inst.ker

end Mathri.Atan2.F64.P0.Inst
