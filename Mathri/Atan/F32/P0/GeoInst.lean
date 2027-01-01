/-
`mathri_atanf_p0_cells`, `mathri_asinf_p0_cells` and `mathri_acosf_p0_cells`, faithful, for scalar code
with FMA (`mathri_atanf_p0`, … are other programs, for SPMD code and the other rounding modes): one
polynomial in `x² - w` for each of 128 or 256 cells of `x²` (`Mathri.Atan.Geo32.fn`), in binary32
arithmetic, with no division, no square root and no choice on `x` but the range test. The
slow paths are `Mathri.Atan.Geo32.bigFn` and the programs of `Mathri.Atan.F32.Inst`. No axiom.
-/
module

public import Mathri.Atan.F32.P0.GeoAtanData
public import Mathri.Atan.F32.P0.GeoAsinData
public import Mathri.Atan.F32.Geo.Big
public import Mathri.Atan.F32.Geo.Tail
public import Mathri.Atan.F32.Inst

@[expose] public section

namespace Mathri.Atan.F32.P0.GeoInst

open Mathri.Atan Mathri.Atan.Geo Mathri.Atan.Geo32

def atanf_p0 : CertifiedAtanf where
  fn := fnTail GeoAtanData.T (.c4 GeoAtanData.U) bigFn "atanf_big"
    "mathri_atanf_p0_cells"
  p := 0
  theorem_ := "Mathri.Atan.F32.P0.GeoInst.atanf_p0"
  sound := tail_spec (c := "") (n := "") (by norm_num) (atan_spec (A := Atan4.A) ⟨rfl, rfl⟩ rfl Atan4.ok le_rfl end_p0 (by norm_num)
    GeoAtanData.ok big_ok _ _)

def asinf_p0 : CertifiedAsinf where
  fn := fn wLo wHiS true GeoAsinData.T (.c3 GeoAsinData.U) .odd (.var .zero) F32.Inst.asinf_p0.fn "asinf_p0_full"
    "mathri_asinf_p0_cells"
  p := 0
  theorem_ := "Mathri.Atan.F32.P0.GeoInst.asinf_p0"
  sound := asin_spec (A := Asin4.A) ⟨rfl, rfl⟩ rfl Asin4.ok le_rfl end_p0 (by norm_num)
    GeoAsinData.ok F32.Inst.asinf_p0.sound _ _

def acosf_p0 : CertifiedAcosf where
  fn := fn wLoC wHiS true GeoAsinData.T (.c3 GeoAsinData.U) .acos (.f32 0x3fc90fdb) F32.Inst.acosf_p0.fn
    "acosf_p0_full" "mathri_acosf_p0_cells"
  p := 0
  theorem_ := "Mathri.Atan.F32.P0.GeoInst.acosf_p0"
  sound := acos_spec (A := Asin4.A) ⟨rfl, rfl⟩ rfl Asin4.ok le_rfl
    GeoAsinData.okc F32.Inst.acosf_p0.sound _ _

end Mathri.Atan.F32.P0.GeoInst
