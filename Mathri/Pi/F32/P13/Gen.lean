/-
`mathri_tanpif_p13`: the binary32 `tanpi` of `Mathri.Pi.F32.Mod1.Fn` on the kernel of
`Mathri.Pi.F32.P12.Cert`: within `4605` ulp.
-/
module

public import Mathri.Pi.F32.P12.Cert

@[expose] public section

namespace Mathri.Pi.F32.P13.Gen

open Mathri.Pi Mathri.Pi.Mod1
open Mathri.Pi.F32.P12 (Cert.c Cert.cs Cert.ε Cert.ker_ok Cert.sp_ok)

def tanpif_p13 : CertifiedPi32 where
  which := .tan
  fn := mFn false Cert.c Cert.cs .tan "mathri_tanpif_p13"
  p := some 13
  theorem_ := "Mathri.Pi.F32.P13.Gen.tanpif_p13"
  sound := mFn_spec Cert.ker_ok Cert.sp_ok (by unfold PBound tanB Cert.ε; norm_num) _

end Mathri.Pi.F32.P13.Gen
