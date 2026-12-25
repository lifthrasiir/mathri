/-
`mathri_asin_p18`, within `2^18` ulp, in scalar code without FMA: the operations of the program with FMA
(`Mathri.Atan.F64.P18.Gen`) one by one (`Mathri.Atan.Geo.ops4n`), on the same table;
`Mathri.Atan.F64.P0.Inst` is the slow path. No axiom.
-/
module

public import Mathri.Atan.F64.P18.NoFma.GeoAsinCert
public import Mathri.Atan.F64.P0.Inst

@[expose] public section

namespace Mathri.Atan.F64.P18.NoFma.Gen

open Mathri.Atan Mathri.Atan.Geo Mathri.Atan.F64.P18.GeoAsinData

def certified : CertifiedAsin where
  fn := fnN wLoS wHiS true (cols4 T U) ops4n (.var .zero) Mathri.Atan.F64.P0.Inst.asin_p0NoFma.fn "asin_p0_full_nf" "mathri_asin_p18"
  p := 18
  theorem_ := "Mathri.Atan.F64.P18.NoFma.Gen.certified"
  sound := asin_spec4n (A := Asin4.A) ⟨rfl, rfl⟩ rfl Asin4.ok (D := 2 ^ 35) (p := 18) (by norm_num) rfl
    Mathri.Atan.F64.P18.NoFma.GeoAsinCert.ok Mathri.Atan.F64.P0.Inst.asin_p0NoFma.sound _ _

end Mathri.Atan.F64.P18.NoFma.Gen
