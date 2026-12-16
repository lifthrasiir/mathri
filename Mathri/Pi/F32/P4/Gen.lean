/-
`mathri_tanpif_p4`: the binary32 `tanpi` as the quotient of the kernel of
`Mathri.Pi.F32.P2.Cert` at `r` and at `1/2 - |r|` (`Mathri.Pi.F32.Mod1.Fn`): within `10.7` ulp.
-/
module

public import Mathri.Pi.F32.P2.Cert

@[expose] public section

namespace Mathri.Pi.F32.P4.Gen

open Mathri.Pi Mathri.Pi.Mod1
open Mathri.Pi.F32.P2 (Cert.c Cert.cs Cert.ε Cert.ker_ok Cert.sp_ok)

def tanpif_p4 : CertifiedPi32 where
  which := .tan
  fn := mFn false Cert.c Cert.cs .tan "mathri_tanpif_p4"
  p := some 4
  theorem_ := "Mathri.Pi.F32.P4.Gen.tanpif_p4"
  sound := mFn_spec Cert.ker_ok Cert.sp_ok (by unfold PBound tanB Cert.ε; norm_num) _

end Mathri.Pi.F32.P4.Gen
