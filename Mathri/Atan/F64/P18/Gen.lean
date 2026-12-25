/-
`mathri_asin_p18`, within `2^18` ulp, in scalar code with FMA: the program of `mathri_asin_p0` with
coefficients to `t^4` (`Mathri.Atan.Geo.ops4`); `Mathri.Atan.F64.P0.SqInst` is the slow path. No axiom.
-/
module

public import Mathri.Atan.F64.P18.GeoAsinData
public import Mathri.Atan.F64.P0.SqInst

@[expose] public section

namespace Mathri.Atan.F64.P18.Gen

open Mathri.Atan Mathri.Atan.Geo

def certified : CertifiedAsin where
  fn := fn wLoS wHiS true (cols4 GeoAsinData.T GeoAsinData.U) ops4 (.var .zero) P0.SqInst.asin_p0.fn "asin_p0_full" "mathri_asin_p18"
  p := 18
  theorem_ := "Mathri.Atan.F64.P18.Gen.certified"
  sound := asin_spec (A := Asin4.A) ⟨rfl, rfl⟩ rfl Asin4.ok (by norm_num)
    (end_pn (D := 35 * 2 ^ 30) (p := 18) (by norm_num) (by norm_num)) (by norm_num) (ops4_ok _ _) (by decide) GeoAsinData.ok P0.SqInst.asin_p0.sound _ _

end Mathri.Atan.F64.P18.Gen
