/-
`mathri_atanf_p3` and `mathri_asinf_p3`, within 8 ulp, in scalar code with FMA: the programs of
`Mathri.Atan.F32.P0.GeoInst` with a square for the cubic. No axiom.
-/
module

public import Mathri.Atan.F32.P3.GeoAtanData
public import Mathri.Atan.F32.P3.GeoAsinData
public import Mathri.Atan.F32.P0.Inst
public import Mathri.Atan.F32.Inst

@[expose] public section

namespace Mathri.Atan.F32.P3.Inst

open Mathri.Atan Mathri.Atan.Geo Mathri.Atan.Geo32

def atanf_p3 : CertifiedAtanf where
  fn := fn wLo wHiT false 5 GeoAtanData.T none .odd P0.Inst.atanf_p0.fn "atanf_p0_full" "mathri_atanf_p3"
  p := 3
  theorem_ := "Mathri.Atan.F32.P3.Inst.atanf_p3"
  sound := atan_spec (A := Atan5.A) ⟨rfl, rfl, rfl⟩ rfl Atan5.ok (by norm_num)
    (end_pn (D := 7 * 2 ^ 19) (p := 3) (by norm_num) (by norm_num)) (by norm_num)
    GeoAtanData.ok P0.Inst.atanf_p0.sound _ _

def asinf_p3 : CertifiedAsinf where
  fn := fn wLo wHiS true 4 GeoAsinData.T none .odd F32.Inst.asinf_p0.fn "asinf_p0_full" "mathri_asinf_p3"
  p := 3
  theorem_ := "Mathri.Atan.F32.P3.Inst.asinf_p3"
  sound := asin_spec (A := Asin4.A) ⟨rfl, rfl, rfl⟩ rfl Asin4.ok (by norm_num)
    (end_pn (D := 7 * 2 ^ 19) (p := 3) (by norm_num) (by norm_num)) (by norm_num)
    GeoAsinData.ok F32.Inst.asinf_p0.sound _ _

end Mathri.Atan.F32.P3.Inst
