/-
`mathri_acos_p19`, within `2^19` ulp, in scalar code without FMA: the operations of the program with FMA
(`Mathri.Atan.F64.P19.Gen`) one by one (`Mathri.Atan.Geo.ops4nc`), on the same table;
`Mathri.Atan.F64.P0.Inst` is the slow path. No axiom.
-/
module

public import Mathri.Atan.F64.P18.NoFma.GeoAsinCert
public import Mathri.Atan.F64.P0.Inst

@[expose] public section

namespace Mathri.Atan.F64.P19.NoFma.Gen

open Mathri.Atan Mathri.Atan.Geo Mathri.Atan.F64.P18.GeoAsinData

def certified : CertifiedAcos where
  fn := fnN wLoC wHiS true (cols4 T U) ops4nc (.f64 0x3ff921fb54442d18) Mathri.Atan.F64.P0.Inst.acos_p0NoFma.fn "acos_p0_full_nf" "mathri_acos_p19"
  p := 19
  theorem_ := "Mathri.Atan.F64.P19.NoFma.Gen.certified"
  sound := acos_spec4n (A := Asin4.A) ⟨rfl, rfl⟩ rfl Asin4.ok (D := 2 ^ 34) (p := 19) (by norm_num) rfl
    Mathri.Atan.F64.P18.NoFma.GeoAsinCert.okc Mathri.Atan.F64.P0.Inst.acos_p0NoFma.sound _ _

end Mathri.Atan.F64.P19.NoFma.Gen
