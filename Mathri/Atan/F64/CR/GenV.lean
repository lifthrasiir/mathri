/-
`mathri_acos_cr_v`: the scalar program of `mathri_acos_cr` (`Mathri.Atan.F64.CR.GeoGen`) under a name of its own,
for the SPMD versions on the Apple M4 (`Mathri.Registry.Fam.ladderM4`), where reading a row of the table for each
lane costs less than the square root and the division of the program the other processors run.
-/
module

public import Mathri.Atan.F64.CR.GeoGen

@[expose] public section

namespace Mathri.Atan.F64.CR.GenV

open Mathri.Atan Mathri.Atan.Geo

/-- `mathri_acos_cr_v`. -/
def acos_cr : CertifiedAcosCR where
  fn := tinyFirst wLoC acosTinyRN
    (crFn true wLoC wHiS GeoAsinData.T GeoAsinData.U Inst.acos_cr.fn "acos_rest" "mathri_acos_cr_v")
  theorem_ := "Mathri.Atan.F64.CR.GenV.acos_cr"
  sound := acosTiny_spec (crAcos_spec (A := Asin4.A) ⟨rfl, rfl⟩ rfl Asin4.ok GeoAsinData.okc Inst.acos_cr.sound _ _)

end Mathri.Atan.F64.CR.GenV
