/-
The FMA-free binary32 `atan2f_p13` of round-to-nearest, within `2^13` ulp there with no axiom
(the bound proved is `2^11.66`): `Mathri.Atan2.atan2fFnN` around the polynomial of degree 4 of
`atanf`'s `Mathri.Atan.F32.P13.NoFma.AtPoly`, in binary64 without FMA. In the other modes it
runs `mathri_atan2f_p0_any` (`Mathri.Atan2.F32.P0.Gen.noFma`, faithful in every mode)
instead (`atan2f_p13_any`).
-/
module

public import Mathri.Atan2.F32.NoFma.Fn
public import Mathri.Atan2.F32.Pn.Alt
public import Mathri.Atan2.F32.P0.Gen
public import Mathri.Atan.F32.P13.NoFma.AtPoly
import Mathri.Atan2.F32.NoFma.Spec

@[expose] public section

namespace Mathri.Atan2.F32.P13.NoFma

open Mathri.Atan2

def atan2f_p13 : CertifiedAtan2f where
  fn := atan2fFnN Atan.F32.P13.NoFma.AtPoly.atPolyIR "mathri_atan2f_p13"
  p := 13
  theorem_ := "Mathri.Atan2.F32.P13.NoFma.atan2f_p13"
  sound := by
    rw [atan2fFnN_run (fun pool _ s ρ => Atan.F32.P13.NoFma.AtPoly.atPolyIR_eval pool s ρ)]
    exact NoFma.atan2fN_spec Atan.F32.P13.NoFma.AtPoly.ok (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (C := 4923897 / 2 ^ 73) (c := 26991656266 / 2 ^ 48)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `atan2f_p13`, with `mathri_atan2f_p0_any` outside round-to-nearest, keeps its promise
in every mode. -/
theorem atan2f_p13_any (m : Mathri.IR.Mode) :
    Atan2Spec32 (atan2f_p13.fn.runAlt P0.Gen.noFma.fn m) 13 :=
  atan2f_alt atan2f_p13 P0.Gen.noFma P0.Gen.noFma_any (by decide) m

end Mathri.Atan2.F32.P13.NoFma
