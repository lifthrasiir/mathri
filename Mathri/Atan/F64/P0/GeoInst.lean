/-
`mathri_atan_p0`, `mathri_asin_p0` and `mathri_acos_p0` in scalar code with FMA (docs/atan.md, "Cells of x²"): faithful,
one polynomial for each cell of `x²`, with no division and no square root (`Mathri.Atan.Geo.fn`) where
`2^-27 ≤ |x| < 15.875` (`atan`), `2^-26 ≤ |x| < 0.998` (`asin`) and `2^-55 ≤ |x| < 0.998` (`acos`, on
the table of `asin`); the programs of
`Mathri.Atan.F64.P0.XInst` and `SqInst` are the slow path. No axiom.
-/
module

public import Mathri.Atan.F64.Geo.EndsFn
public import Mathri.Atan.F64.P0.GeoAtanData
public import Mathri.Atan.F64.P0.GeoAsinData
public import Mathri.Atan.F64.P0.XInst
public import Mathri.Atan.F64.P0.SqInst

@[expose] public section

namespace Mathri.Atan.F64.P0.GeoInst

open Mathri.Atan Mathri.Atan.Geo

/-- `mathri_atan_p0`. -/
def atan_p0 : CertifiedAtan where
  fn := fnE (cols8 GeoAtanData.T GeoAtanData.U) ops8 XInst.atan_p0.fn "atan_p0_full"
    "mathri_atan_p0"
  p := 0
  theorem_ := "Mathri.Atan.F64.P0.GeoInst.atan_p0"
  sound := atanE_spec (A := Atan4.A) ⟨rfl, rfl⟩ rfl Atan4.ok le_rfl (end_p0 (by norm_num)) (by norm_num) (ops8_ok _ _) (by decide)
    GeoAtanData.ok XInst.atan_p0.sound endsF_xp0 _ _

/-- `mathri_asin_p0`. -/
def asin_p0 : CertifiedAsin where
  fn := fn wLoS wHiS true (cols8 GeoAsinData.T GeoAsinData.U) ops8 (.var .zero) SqInst.asin_p0.fn "asin_p0_full"
    "mathri_asin_p0"
  p := 0
  theorem_ := "Mathri.Atan.F64.P0.GeoInst.asin_p0"
  sound := asin_spec (A := Asin4.A) ⟨rfl, rfl⟩ rfl Asin4.ok le_rfl (end_p0 (by norm_num)) (by norm_num) (ops8_ok _ _) (by decide)
    GeoAsinData.ok SqInst.asin_p0.sound _ _

/-- `mathri_acos_p0`. -/
def acos_p0 : CertifiedAcos where
  fn := fn wLoC wHiS true (cols8 GeoAsinData.T GeoAsinData.U) ops8c (.f64 0x3ff921fb54442d18) SqInst.acos_p0.fn "acos_p0_full"
    "mathri_acos_p0"
  p := 0
  theorem_ := "Mathri.Atan.F64.P0.GeoInst.acos_p0"
  sound := acos_spec8 (A := Asin4.A) ⟨rfl, rfl⟩ rfl Asin4.ok le_rfl rfl GeoAsinData.okc SqInst.acos_p0.sound _ _

end Mathri.Atan.F64.P0.GeoInst
