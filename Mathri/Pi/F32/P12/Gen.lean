/-
`mathri_sinpif_p12` and `mathri_cospif_p12`: the binary32 `sinpi` and `cospi` of
`Mathri.Pi.F32.Mod1.Fn` on an odd kernel of degree 5, within `2300·2^-24` (`Mathri.Pi.F32.P12.Cert`).
-/
module

public import Mathri.Pi.F32.P12.Cert

@[expose] public section

namespace Mathri.Pi.F32.P12.Gen

open Mathri.Pi Mathri.Pi.Mod1
open Mathri.Pi.F32.P12 (Cert.c Cert.cs Cert.ε Cert.ker_ok Cert.sp_ok)

def sinpif_p12 : CertifiedPi32 where
  which := .sin
  fn := mFn false Cert.c Cert.cs .sin "mathri_sinpif_p12"
  p := some 12
  theorem_ := "Mathri.Pi.F32.P12.Gen.sinpif_p12"
  sound := mFn_spec Cert.ker_ok Cert.sp_ok (by unfold PBound Cert.ε; norm_num) _

def cospif_p12 : CertifiedPi32 where
  which := .cos
  fn := mFn false Cert.c Cert.cs .cos "mathri_cospif_p12"
  p := some 12
  theorem_ := "Mathri.Pi.F32.P12.Gen.cospif_p12"
  sound := mFn_spec Cert.ker_ok Cert.sp_ok (by unfold PBound Cert.ε; norm_num) _

end Mathri.Pi.F32.P12.Gen
