/-
The binary64 `atan2` p12: `mathri_atan2_p12` with FMA, within `2^12` ulp with no axiom, the tail
`Mathri.Atan2.a2TailPnIR` on the polynomial of the binary64 `atan` p12
(`Mathri.Atan.F64.P12.AtanPoly`); without FMA (`…NoFma`), the faithful FMA-free p0
(`Mathri.Atan2.F64.P0.Inst`) under the pN name.
-/
module

public import Mathri.Atan2.F64.PnSpec
public import Mathri.Atan.F64.P12.AtanPoly
public import Mathri.Atan2.F64.P0.Inst
public import Mathri.Atan2.Promise

@[expose] public section

namespace Mathri.Atan2.F64.P12.Inst

open Mathri.Atan2 Mathri.Atan Mathri.Atan.F64.P0.Data

theorem spec : Atan2Spec64 (atan2G (a2Gen (fun a b => a / b)
    (a2TailPn Mathri.Atan.F64.P12.AtanPoly.pe))) 12 :=
  atan2G_pn Mathri.Atan.F64.P12.AtanPoly.ok (by norm_num) (by norm_num [pnAtanD, pnK])
    (by norm_num [pnAtanD, pnK]) (by norm_num [pnAtanD, pnK])

/-- `mathri_atan2_p12` with FMA. -/
def atan2_p12 : CertifiedAtan2 where
  fn := atan2Fn a2DivIR
    (a2TailPnIR "atan2_p12_tail" "atan2_p12_poly" Mathri.Atan.F64.P12.AtanPoly.peB)
    "mathri_atan2_p12"
  p := 12
  theorem_ := "Mathri.Atan2.F64.P12.Inst.atan2_p12"
  sound := by
    rw [funext₂ (atan2Fn_run (a2DivIR_ok _)
      (a2TailPn_ok Mathri.Atan.F64.P12.AtanPoly.peB_eval _) _)]
    exact spec

/-- `mathri_atan2_p12` without FMA: the faithful `mathri_atan2_p0`. -/
def atan2_p12NoFma : CertifiedAtan2 where
  fn := atan2Fn a2DivIR (a2TailP0IR false W) "mathri_atan2_p12"
  p := 12
  theorem_ := "Mathri.Atan2.F64.P12.Inst.atan2_p12NoFma"
  sound := atan2Promise_weaken (f := atan2Fn a2DivIR (a2TailP0IR false W) "mathri_atan2_p12")
    (a := .p 0) (b := .p 12) Mathri.Atan2.F64.P0.Inst.atan2_p0NoFma.sound (by decide)

end Mathri.Atan2.F64.P12.Inst
