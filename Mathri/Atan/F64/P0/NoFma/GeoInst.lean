/-
`mathri_asin_p0` and `mathri_acos_p0` in scalar code without FMA (docs/atan.md, "Cells of x²"): the programs of
`Mathri.Atan.F64.P0.GeoInst` on the halves of `x` (`Mathri.Atan.Geo.fnN`), on the same table; those of
`Mathri.Atan.F64.P0.Inst` are the slow path. No axiom.
-/
module

public import Mathri.Atan.F64.P0.NoFma.GeoAsinCert
public import Mathri.Atan.F64.P0.Inst

@[expose] public section

namespace Mathri.Atan.F64.P0.NoFma.GeoInst

open Mathri.Atan Mathri.Atan.Geo Mathri.Atan.F64.P0.GeoAsinData

/-- `mathri_asin_p0`. -/
def asin_p0 : CertifiedAsin where
  fn := fnN wLoS wHiS true (cols8 T U) ops8n (.var .zero) P0.Inst.asin_p0NoFma.fn "asin_p0_full_nf" "mathri_asin_p0"
  p := 0
  theorem_ := "Mathri.Atan.F64.P0.NoFma.GeoInst.asin_p0"
  sound := asin_spec8n (A := Asin4.A) ⟨rfl, rfl⟩ rfl Asin4.ok le_rfl rfl GeoAsinCert.ok
    P0.Inst.asin_p0NoFma.sound _ _

/-- `mathri_acos_p0`. -/
def acos_p0 : CertifiedAcos where
  fn := fnN wLoC wHiS true (cols8 T U) ops8nc (.f64 0x3ff921fb54442d18) P0.Inst.acos_p0NoFma.fn "acos_p0_full_nf"
    "mathri_acos_p0"
  p := 0
  theorem_ := "Mathri.Atan.F64.P0.NoFma.GeoInst.acos_p0"
  sound := acos_spec8n (A := Asin4.A) ⟨rfl, rfl⟩ rfl Asin4.ok le_rfl rfl GeoAsinCert.okc
    P0.Inst.acos_p0NoFma.sound _ _

end Mathri.Atan.F64.P0.NoFma.GeoInst
