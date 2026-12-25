/-
`mathri_acosf_p6`, within 64 ulp, in scalar code with FMA: `C - x·(c_0 + t·q)` on the rows of
`mathri_asinf_p3` (`Mathri.Atan.Geo32.fn`). No axiom.
-/
module

public import Mathri.Atan.F32.P3.GeoAsinData
public import Mathri.Atan.F32.Inst

@[expose] public section

namespace Mathri.Atan.F32.P6.AcosGen

open Mathri.Atan Mathri.Atan.Geo Mathri.Atan.Geo32

def certified : CertifiedAcosf where
  fn := fn wLoC wHiS true P3.GeoAsinData.T .c2 .acosLow (.f32 0x3fc90fdb) F32.Inst.acosf_p0.fn "acosf_p0_full"
    "mathri_acosf_p6"
  p := 6
  theorem_ := "Mathri.Atan.F32.P6.AcosGen.certified"
  sound := acosLow_spec (A := Asin4.A) ⟨rfl, rfl⟩ rfl Asin4.ok (D := 5 * 2 ^ 16) (p := 6)
    (by norm_num) (by norm_num) P3.GeoAsinData.okc (F32.Inst.acosf_p0.sound.mono (by decide)) _ _

end Mathri.Atan.F32.P6.AcosGen
