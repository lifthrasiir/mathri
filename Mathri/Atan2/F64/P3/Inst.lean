/-
The binary64 `atan2` p3: `mathri_atan2_p3` with FMA, within `2^3` ulp with no axiom, the tail
`Mathri.Atan2.a2TailPnIR` on the polynomial of the binary64 `atan` p3
(`Mathri.Atan.F64.P3.AtanPoly`); without FMA (`…NoFma`), the faithful FMA-free p0
(`Mathri.Atan2.F64.P0.Inst`) under the pN name.
-/
module

public import Mathri.Atan2.F64.PnSpec
public import Mathri.Atan.F64.P3.AtanPoly
public import Mathri.Atan2.F64.P0.Inst
public import Mathri.Atan2.Promise

@[expose] public section

namespace Mathri.Atan2.F64.P3.Inst

open Mathri.Atan2 Mathri.Atan Mathri.Atan.F64.P0.Data

theorem spec : Atan2Spec64 (atan2G (a2Gen (fun a b => a / b)
    (a2TailPn Mathri.Atan.F64.P3.AtanPoly.pe))) 3 :=
  atan2G_pn Mathri.Atan.F64.P3.AtanPoly.ok (by norm_num) (by norm_num [pnAtanD, pnK])
    (by norm_num [pnAtanD, pnK]) (by norm_num [pnAtanD, pnK])

/-- `mathri_atan2_p3` with FMA. -/
def atan2_p3 : CertifiedAtan2 where
  fn := atan2Fn a2DivIR
    (a2TailPnIR "atan2_p3_tail" "atan2_p3_poly" Mathri.Atan.F64.P3.AtanPoly.peB)
    "mathri_atan2_p3"
  p := 3
  theorem_ := "Mathri.Atan2.F64.P3.Inst.atan2_p3"
  sound := by
    rw [funext₂ (atan2Fn_run (a2DivIR_ok _)
      (a2TailPn_ok Mathri.Atan.F64.P3.AtanPoly.peB_eval _) _)]
    exact spec

/-- `mathri_atan2_p3` without FMA: the faithful `mathri_atan2_p0`. -/
def atan2_p3NoFma : CertifiedAtan2 where
  fn := atan2Fn a2DivIR (a2TailP0IR false W) "mathri_atan2_p3"
  p := 3
  theorem_ := "Mathri.Atan2.F64.P3.Inst.atan2_p3NoFma"
  sound := atan2Promise_weaken (f := atan2Fn a2DivIR (a2TailP0IR false W) "mathri_atan2_p3")
    (a := .p 0) (b := .p 3) Mathri.Atan2.F64.P0.Inst.atan2_p0NoFma.sound (by decide)

end Mathri.Atan2.F64.P3.Inst
