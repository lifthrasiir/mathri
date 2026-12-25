/-
`mathri_asin_cr` and `mathri_acos_cr` in scalar code with FMA (docs/atan.md, "Cells of x²"): one polynomial
for each cell of `x²` and a rounding test (`Mathri.Atan.Geo.crFn`) where `2^-26 ≤ |x| < 0.998` (`asin`) and
`2^-55 ≤ |x| < 0.998` (`acos`). The programs of `Mathri.Atan.F64.CR.Inst` are the slow path, and they alone
need the axioms `Mathri.TMD.asin_tmd` and `acos_tmd`.
-/
module

public import Mathri.Atan.F64.CR.GeoAsinData
public import Mathri.Atan.F64.CR.Inst

@[expose] public section

namespace Mathri.Atan.F64.CR.GeoGen

open Mathri.Atan Mathri.Atan.Geo

/-- `mathri_asin_cr`. -/
def asin_cr : CertifiedAsinCR where
  fn := crFn false wLoS wHiS GeoAsinData.T GeoAsinData.U Inst.asin_cr.fn "asin_rest" "mathri_asin_cr"
  theorem_ := "Mathri.Atan.F64.CR.GeoGen.asin_cr"
  sound := crAsin_spec (A := Asin4.A) ⟨rfl, rfl⟩ rfl Asin4.ok GeoAsinData.ok Inst.asin_cr.sound _ _

/-- `mathri_acos_cr`. -/
def acos_cr : CertifiedAcosCR where
  fn := crFn true wLoC wHiS GeoAsinData.T GeoAsinData.U Inst.acos_cr.fn "acos_rest" "mathri_acos_cr"
  theorem_ := "Mathri.Atan.F64.CR.GeoGen.acos_cr"
  sound := crAcos_spec (A := Asin4.A) ⟨rfl, rfl⟩ rfl Asin4.ok GeoAsinData.okc Inst.acos_cr.sound _ _

end Mathri.Atan.F64.CR.GeoGen
