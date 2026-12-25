/-
`mathri_atanf_p0_cells`, `mathri_asinf_p0_cells` and `mathri_acosf_p0_cells`, faithful, for scalar code
with FMA (`mathri_atanf_p0`, … are other programs, for SPMD code and the other rounding modes): one cubic in `x² - w` for each of 128 cells of `x²` (`Mathri.Atan.Geo32.fn`), in binary32 arithmetic, with
no division, no square root and no choice on `x` but the range test. The programs of
`Mathri.Atan.F32.P0.Inst` and `Mathri.Atan.F32.Inst` are the slow paths. No axiom.
-/
module

public import Mathri.Atan.F32.P0.GeoAtanData
public import Mathri.Atan.F32.P0.GeoAsinData
public import Mathri.Atan.F32.P0.Inst
public import Mathri.Atan.F32.Inst

@[expose] public section

namespace Mathri.Atan.F32.P0.GeoInst

open Mathri.Atan Mathri.Atan.Geo Mathri.Atan.Geo32

def atanf_p0 : CertifiedAtanf where
  fn := fn wLo wHiT false 5 GeoAtanData.T (some GeoAtanData.U) .odd P0.Inst.atanf_p0.fn "atanf_p0_full"
    "mathri_atanf_p0_cells"
  p := 0
  theorem_ := "Mathri.Atan.F32.P0.GeoInst.atanf_p0"
  sound := atan_spec (A := Atan5.A) ⟨rfl, rfl, rfl⟩ rfl Atan5.ok le_rfl end_p0 (by norm_num)
    GeoAtanData.ok P0.Inst.atanf_p0.sound _ _

def asinf_p0 : CertifiedAsinf where
  fn := fn wLo wHiS true 4 GeoAsinData.T (some GeoAsinData.U) .odd F32.Inst.asinf_p0.fn "asinf_p0_full"
    "mathri_asinf_p0_cells"
  p := 0
  theorem_ := "Mathri.Atan.F32.P0.GeoInst.asinf_p0"
  sound := asin_spec (A := Asin4.A) ⟨rfl, rfl, rfl⟩ rfl Asin4.ok le_rfl end_p0 (by norm_num)
    GeoAsinData.ok F32.Inst.asinf_p0.sound _ _

def acosf_p0 : CertifiedAcosf where
  fn := fn 0#32 wHiS true 4 GeoAsinData.T (some GeoAsinData.U) .acos F32.Inst.acosf_p0.fn
    "acosf_p0_full" "mathri_acosf_p0_cells"
  p := 0
  theorem_ := "Mathri.Atan.F32.P0.GeoInst.acosf_p0"
  sound := acos_spec (A := Asin4.A) ⟨rfl, rfl, rfl⟩ rfl Asin4.ok le_rfl
    GeoAsinData.okc F32.Inst.acosf_p0.sound _ _

end Mathri.Atan.F32.P0.GeoInst
