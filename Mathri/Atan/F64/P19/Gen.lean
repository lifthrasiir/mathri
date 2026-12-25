/-
`mathri_acos_p19`, within `2^19` ulp, in scalar code with FMA: the kernel of `mathri_asin_p18`, its
table, and `fma(-x, r, π/2)` (`Mathri.Atan.Geo.ops4c`); `Mathri.Atan.F64.P0.SqInst` is the slow path. No
axiom.
-/
module

public import Mathri.Atan.F64.P18.GeoAsinData
public import Mathri.Atan.F64.P0.SqInst

@[expose] public section

namespace Mathri.Atan.F64.P19.Gen

open Mathri.Atan Mathri.Atan.Geo

def certified : CertifiedAcos where
  fn := fn wLoC wHiS true (cols4 P18.GeoAsinData.T P18.GeoAsinData.U) ops4c (.f64 0x3ff921fb54442d18) P0.SqInst.acos_p0.fn
    "acos_p0_full" "mathri_acos_p19"
  p := 19
  theorem_ := "Mathri.Atan.F64.P19.Gen.certified"
  sound := acos_spec4 (A := Asin4.A) (D := 17 * 2 ^ 30) (p := 19) ⟨rfl, rfl⟩ rfl Asin4.ok (by norm_num)
    (by norm_num) rfl P18.GeoAsinData.okc P0.SqInst.acos_p0.sound _ _

end Mathri.Atan.F64.P19.Gen
