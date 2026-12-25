/-
`mathri_atanf_p6`, within 64 ulp, in scalar code with FMA: the program of `Mathri.Atan.F32.P0.GeoInst` with a
polynomial of degree 2. No axiom.
-/
module

public import Mathri.Atan.F32.P6.GeoAtanData
public import Mathri.Atan.F32.Geo.Big

@[expose] public section

namespace Mathri.Atan.F32.P6.AtanGen

open Mathri.Atan Mathri.Atan.Geo Mathri.Atan.Geo32

def certified : CertifiedAtanf where
  fn := fn wLo wHiT false GeoAtanData.T .c2 .odd (.var .zero) bigFn "atanf_big"
    "mathri_atanf_p6"
  p := 6
  theorem_ := "Mathri.Atan.F32.P6.AtanGen.certified"
  sound := atan_spec (A := Atan4.A) ⟨rfl, rfl⟩ rfl Atan4.ok (by norm_num)
    (end_pn (D := 5 * 2 ^ 16) (p := 6) (by norm_num) (by norm_num)) (by norm_num)
    GeoAtanData.ok (big_ok.mono (by decide)) _ _

end Mathri.Atan.F32.P6.AtanGen
