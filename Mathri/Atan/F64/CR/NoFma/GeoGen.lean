/-
`mathri_asin_cr` and `mathri_acos_cr` in scalar code without FMA (docs/atan.md, "Cells of x²"): the programs of
`Mathri.Atan.F64.CR.GeoGen` on the halves of `x` (`Mathri.Atan.Geo.crFnN`), on the same table. The FMA-free
programs of `Mathri.Atan.F64.CR.Inst` are the slow path, and they alone need the axioms `Mathri.TMD.asin_tmd`
and `acos_tmd`.
-/
module

public import Mathri.Atan.F64.CR.NoFma.GeoAsinCert
public import Mathri.Atan.F64.CR.Inst

@[expose] public section

namespace Mathri.Atan.F64.CR.NoFma.GeoGen

open Mathri.Atan Mathri.Atan.Geo Mathri.Atan.F64.CR.GeoAsinData

/-- `mathri_asin_cr`. -/
def asin_cr : CertifiedAsinCR where
  fn := crFnN false wLoS wHiS T U Inst.asin_crNoFma.fn "asin_rest" "mathri_asin_cr"
  theorem_ := "Mathri.Atan.F64.CR.NoFma.GeoGen.asin_cr"
  sound := crAsinN_spec (A := Asin4.A) ⟨rfl, rfl⟩ rfl Asin4.ok GeoAsinCert.ok Inst.asin_crNoFma.sound _ _

/-- `mathri_acos_cr`. -/
def acos_cr : CertifiedAcosCR where
  fn := crFnN true wLoC wHiS T U Inst.acos_crNoFma.fn "acos_rest" "mathri_acos_cr"
  theorem_ := "Mathri.Atan.F64.CR.NoFma.GeoGen.acos_cr"
  sound := crAcosN_spec (A := Asin4.A) ⟨rfl, rfl⟩ rfl Asin4.ok GeoAsinCert.okc Inst.acos_crNoFma.sound _ _

end Mathri.Atan.F64.CR.NoFma.GeoGen
