/-
The binary64 `atan2_p0` with FMA on the extended `atan` table (`Mathri.Atan2.a2TailXIR`, one
division `(A - B·t)/(A·t + B)` and selects in the tail): `mathri_atan2_p0`, faithful with no axiom.
The FMA-free program stays `Mathri.Atan2.F64.P0.Inst.atan2_p0NoFma`.
-/
module

public import Mathri.Atan2.F64.P0.XSpec
import Mathri.Atan2.Promise
public import Mathri.Atan.F64.P0.Inst

@[expose] public section

namespace Mathri.Atan2.F64.P0.XInst

open Mathri.Atan2 Mathri.Atan.F64.P0.Data

/-- `mathri_atan2_p0` with FMA. -/
def atan2_p0 : CertifiedAtan2 where
  fn := atan2Fn a2DivIR (a2TailXIR W) "mathri_atan2_p0"
  p := 0
  theorem_ := "Mathri.Atan2.F64.P0.XInst.atan2_p0"
  sound := by
    rw [funext₂ (atan2Fn_run (a2DivIR_ok _) (a2TailX_ok _ W) _)]
    exact atan2G_p0X inst

end Mathri.Atan2.F64.P0.XInst
