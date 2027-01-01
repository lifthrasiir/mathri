/-
The programs of the SPMD versions of `mathri_asin_cr` and `mathri_acos_cr` with FMA:

* `mathri_asin_cr`, `mathri_acos_cr`: those of `Mathri.Atan.F64.CR.Inst` on a square root, with the arm for small
  arguments first, `|x| < 2^-26` for `asin` and `|x| < 2^-27` for `acos` (`Mathri.Atan.Geo.nearFirst`);
* `mathri_asin_cr_v`, `mathri_acos_cr_v`: on cells of `x²`, as the scalar programs (`Mathri.Atan.F64.CR.GeoGen`). The Apple
  M4 runs these (`Mathri.Registry.Fam.ladderM4`): there reading a row of the table for each lane costs less than the
  square root and the division.
-/
module

public import Mathri.Atan.F64.CR.GeoGen
public import Mathri.Atan.F64.CR.NearPi2

@[expose] public section

namespace Mathri.Atan.F64.CR.GenV

open Mathri.Atan Mathri.Atan.Geo

/-- `mathri_asin_cr` for the SPMD versions. -/
def asin_cr_spmd : CertifiedAsinCR where
  fn := tinyFirst 0x3e50000000000000#64 asinTinyRN
    ⟨"mathri_asin_cr", asinFarIR true (Inst.accCall "asin_accurate" Inst.asinBody)⟩
  theorem_ := "Mathri.Atan.F64.CR.GenV.asin_cr_spmd"
  sound := asinFar_spec (c := Inst.asin_cr_spmd.fn) rfl Inst.asin_cr_spmd.sound

/-- `mathri_acos_cr` for the SPMD versions. -/
def acos_cr_spmd : CertifiedAcosCR where
  fn := nearFirst Inst.acos_cr.fn "acos_rest"
    ⟨"mathri_acos_cr", acosFarIR true (Inst.accCall "acos_accurate" Inst.acosBody)⟩
  theorem_ := "Mathri.Atan.F64.CR.GenV.acos_cr_spmd"
  sound := acosFar_spec (c := Inst.acos_cr_spmd.fn) _ rfl Inst.acos_cr.sound Inst.acos_cr_spmd.sound

/-- `mathri_asin_cr_v`. -/
def asin_cr : CertifiedAsinCR where
  fn := tinyFirst wLoS asinTinyRN
    (crFn false wLoS wHiS GeoAsinData.T GeoAsinData.U Inst.asin_cr.fn "asin_rest" "mathri_asin_cr_v")
  theorem_ := "Mathri.Atan.F64.CR.GenV.asin_cr"
  sound := asinTiny_spec (crAsin_spec (A := Asin4.A) ⟨rfl, rfl⟩ rfl Asin4.ok GeoAsinData.ok Inst.asin_cr.sound _ _)

/-- `mathri_acos_cr_v`. -/
def acos_cr : CertifiedAcosCR where
  fn := tinyFirst wLoC acosTinyRN
    (crFn true wLoC wHiS GeoAsinData.T GeoAsinData.U Inst.acos_cr.fn "acos_rest" "mathri_acos_cr_v")
  theorem_ := "Mathri.Atan.F64.CR.GenV.acos_cr"
  sound := acosTiny_spec (crAcos_spec (A := Asin4.A) ⟨rfl, rfl⟩ rfl Asin4.ok GeoAsinData.okc Inst.acos_cr.sound _ _)

end Mathri.Atan.F64.CR.GenV
