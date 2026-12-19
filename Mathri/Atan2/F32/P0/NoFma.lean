/-
`mathri_atan2f_p0` of round-to-nearest, faithful there with no axiom, on every target:
`Mathri.Atan2.atan2fFnN` around the polynomial of degree 9 of `atanf`'s
`Mathri.Atan.F32.P0.NoFma.AtPoly`, in binary64 without FMA (one division, no table). In the
other modes it runs `mathri_atan2f_p0_any` instead, faithful in every mode (`atan2f_p0_any`):
`Mathri.Atan2.F32.P0.Gen.certified` with FMA, and without it the FMA-free program of that name
(`Mathri.Atan2.F32.P0.Gen.noFma`, `noFma_any`).
-/
module

public import Mathri.Atan2.F32.NoFma.Fn
public import Mathri.Atan2.F32.Pn.Alt
public import Mathri.Atan2.F32.P0.Gen
public import Mathri.Atan.F32.P0.NoFma.AtPoly
import Mathri.Atan2.F32.NoFma.Spec

@[expose] public section

namespace Mathri.Atan2.F32.P0.NoFma

open Mathri.Atan2

def atan2f_p0 : CertifiedAtan2f where
  fn := atan2fFnN Atan.F32.P0.NoFma.AtPoly.atPolyIR "mathri_atan2f_p0"
  p := 0
  theorem_ := "Mathri.Atan2.F32.P0.NoFma.atan2f_p0"
  sound := by
    rw [atan2fFnN_run (fun pool _ s ρ => Atan.F32.P0.NoFma.AtPoly.atPolyIR_eval pool s ρ)]
    exact NoFma.atan2fN_spec Atan.F32.P0.NoFma.AtPoly.ok (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (C := 16620863 / 2 ^ 74) (c := 3778600 / 2 ^ 48)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `atan2f_p0`, with `mathri_atan2f_p0_any` outside round-to-nearest, keeps its promise
in every mode. -/
theorem atan2f_p0_any (m : Mathri.IR.Mode) :
    Atan2Spec32 (atan2f_p0.fn.runAlt P0.Gen.certified.fn m) 0 :=
  atan2f_alt atan2f_p0 P0.Gen.certified P0.Gen.any (by decide) m

end Mathri.Atan2.F32.P0.NoFma
