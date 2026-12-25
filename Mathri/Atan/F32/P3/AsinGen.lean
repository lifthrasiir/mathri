/-
`mathri_asinf_p3`, within 8 ulp, in scalar code with FMA: the program of `Mathri.Atan.F32.P0.GeoInst` with a
polynomial of degree 2. No axiom.
-/
module

public import Mathri.Atan.F32.P3.GeoAsinData
public import Mathri.Atan.F32.Inst

@[expose] public section

namespace Mathri.Atan.F32.P3.AsinGen

open Mathri.Atan Mathri.Atan.Geo Mathri.Atan.Geo32

def certified : CertifiedAsinf where
  fn := fn wLo wHiS true GeoAsinData.T .c2 .odd (.var .zero) F32.Inst.asinf_p0.fn "asinf_p0_full"
    "mathri_asinf_p3"
  p := 3
  theorem_ := "Mathri.Atan.F32.P3.AsinGen.certified"
  sound := asin_spec (A := Asin4.A) ⟨rfl, rfl⟩ rfl Asin4.ok (by norm_num)
    (end_pn (D := 7 * 2 ^ 19) (p := 3) (by norm_num) (by norm_num)) (by norm_num)
    GeoAsinData.ok (F32.Inst.asinf_p0.sound.mono (by decide)) _ _

end Mathri.Atan.F32.P3.AsinGen
