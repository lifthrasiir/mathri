/-
`mathri_asin_cr`, `mathri_acos_cr` and `mathri_atan_cr` in scalar code without FMA (docs/atan.md, "Cells of x²"):
the programs of `Mathri.Atan.F64.CR.GeoGen` on the halves of `x` (`Mathri.Atan.Geo.crFnN`), on the same tables.
The FMA-free programs of `Mathri.Atan.F64.CR.Inst` are the slow path, and they alone need the axioms
`Mathri.TMD.asin_tmd`, `acos_tmd` and `atan_tmd`. `asin` and `acos` test for the arguments below the table first.
-/
module

public import Mathri.Atan.F64.CR.NoFma.GeoAsinCert
public import Mathri.Atan.F64.CR.NoFma.GeoAtanCert
public import Mathri.Atan.F64.CR.Inst
public import Mathri.Atan.F64.CR.TinyFirst
public import Mathri.Atan.Geo.Atan4Fine

@[expose] public section

namespace Mathri.Atan.F64.CR.NoFma.GeoGen

open Mathri.Atan Mathri.Atan.Geo Mathri.Atan.F64.CR.GeoAsinData

/-- `mathri_asin_cr`. -/
def asin_cr : CertifiedAsinCR where
  fn := tinyFirst wLoS asinTinyRN (crFnN false wLoS wHiS T U Inst.asin_crNoFma.fn "asin_rest_nf" "mathri_asin_cr")
  theorem_ := "Mathri.Atan.F64.CR.NoFma.GeoGen.asin_cr"
  sound := asinTiny_spec
    (crAsinN_spec (A := Asin4.A) ⟨rfl, rfl⟩ rfl Asin4.ok GeoAsinCert.ok Inst.asin_crNoFma.sound _ _)

/-- `mathri_acos_cr`. -/
def acos_cr : CertifiedAcosCR where
  fn := tinyFirst wLoC acosTinyRN (crFnN true wLoC wHiS T U Inst.acos_crNoFma.fn "acos_rest_nf" "mathri_acos_cr")
  theorem_ := "Mathri.Atan.F64.CR.NoFma.GeoGen.acos_cr"
  sound := acosTiny_spec
    (crAcosN_spec (A := Asin4.A) ⟨rfl, rfl⟩ rfl Asin4.ok GeoAsinCert.okc Inst.acos_crNoFma.sound _ _)

/-- `mathri_atan_cr`, on the table of the program with FMA. -/
def atan_cr : CertifiedAtanCR where
  fn := crFnN false wLoT wHiT GeoAtanData.T GeoAtanData.U Inst.atan_crNoFma.fn "atan_rest_nf" "mathri_atan_cr" false
  theorem_ := "Mathri.Atan.F64.CR.NoFma.GeoGen.atan_cr"
  sound := crAtanN_spec (A := Atan4.A) ⟨rfl, rfl⟩ rfl Atan4Fine.ok GeoAtanCert.ok Inst.atan_crNoFma.sound _ _

end Mathri.Atan.F64.CR.NoFma.GeoGen
