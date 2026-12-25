/-
`mathri_atan_p22`, within `2^22` ulp, in scalar code without FMA: the operations of the program with FMA
(`Mathri.Atan.F64.P22.Gen`) one by one (`Mathri.Atan.Geo.ops4n`), on the same table;
`Mathri.Atan.F64.P0.XInst` is the slow path. No axiom.
-/
module

public import Mathri.Atan.F64.P22.NoFma.GeoAtanCert
public import Mathri.Atan.F64.P0.XInst

@[expose] public section

namespace Mathri.Atan.F64.P22.NoFma.Gen

open Mathri.Atan Mathri.Atan.Geo Mathri.Atan.F64.P22.GeoAtanData

def certified : CertifiedAtan where
  fn := fnN wLoT wHiT false (cols4 T U) ops4n (.var .zero) Mathri.Atan.F64.P0.XInst.atan_p0NoFma.fn "atan_p0_full_nf" "mathri_atan_p22"
  p := 22
  theorem_ := "Mathri.Atan.F64.P22.NoFma.Gen.certified"
  sound := atan_spec4n (A := Atan4.A) ⟨rfl, rfl⟩ rfl Atan4.ok (D := 2 ^ 31) (p := 22) (by norm_num) rfl
    Mathri.Atan.F64.P22.NoFma.GeoAtanCert.ok Mathri.Atan.F64.P0.XInst.atan_p0NoFma.sound _ _

end Mathri.Atan.F64.P22.NoFma.Gen
