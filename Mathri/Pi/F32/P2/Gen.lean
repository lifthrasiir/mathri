/-
`mathri_sinpif_p2` and `mathri_cospif_p2`: the binary32 `sinpi` and `cospi` on one odd kernel
of degree 9 for `sin(πr)`, `|r| ≤ 1/2`, after the exact reduction modulo 1
(`Mathri.Pi.F32.Mod1.Fn`), all in binary32. The kernel is within `3.42·2^-24` (`Mathri.Pi.F32.P2.Cert`):
`sinpi` within `3.92` ulp, `cospi` within `3.99` (the rounding of `1/2 - a` below `a = 1/4`).
-/
module

public import Mathri.Pi.F32.P2.Cert

@[expose] public section

namespace Mathri.Pi.F32.P2.Gen

open Mathri.Pi Mathri.Pi.Mod1
open Mathri.Pi.F32.P2 (Cert.c Cert.cs Cert.ε Cert.ker_ok Cert.sp_ok)

def sinpif_p2 : CertifiedPi32 where
  which := .sin
  fn := mFn false Cert.c Cert.cs .sin "mathri_sinpif_p2"
  p := some 2
  theorem_ := "Mathri.Pi.F32.P2.Gen.sinpif_p2"
  sound := mFn_spec Cert.ker_ok Cert.sp_ok (by unfold PBound Cert.ε; norm_num) _

def cospif_p2 : CertifiedPi32 where
  which := .cos
  fn := mFn false Cert.c Cert.cs .cos "mathri_cospif_p2"
  p := some 2
  theorem_ := "Mathri.Pi.F32.P2.Gen.cospif_p2"
  sound := mFn_spec Cert.ker_ok Cert.sp_ok (by unfold PBound Cert.ε; norm_num) _

end Mathri.Pi.F32.P2.Gen
