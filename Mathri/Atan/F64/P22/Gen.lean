/-
`mathri_atan_p22`, within `2^22` ulp, in scalar code with FMA: the program of `mathri_atan_p0` with
coefficients to `t^4` (`Mathri.Atan.Geo.ops4`); `Mathri.Atan.F64.P0.XInst` is the slow path. No axiom.
-/
module

public import Mathri.Atan.F64.Geo.EndsFn
public import Mathri.Atan.F64.P22.GeoAtanData
public import Mathri.Atan.F64.P0.XInst

@[expose] public section

namespace Mathri.Atan.F64.P22.Gen

open Mathri.Atan Mathri.Atan.Geo

def certified : CertifiedAtan where
  fn := fnE (cols4 GeoAtanData.T GeoAtanData.U) ops4 P0.XInst.atan_p0.fn "atan_p0_full" "mathri_atan_p22"
  p := 22
  theorem_ := "Mathri.Atan.F64.P22.Gen.certified"
  sound := atanE_spec (A := Atan4.A) ⟨rfl, rfl⟩ rfl Atan4.ok (by norm_num)
    (end_pn (D := 9 * 2 ^ 28) (p := 22) (by norm_num) (by norm_num)) (by norm_num) (ops4_ok _ _) (by decide) GeoAtanData.ok P0.XInst.atan_p0.sound endsF_xp0 _ _

end Mathri.Atan.F64.P22.Gen
