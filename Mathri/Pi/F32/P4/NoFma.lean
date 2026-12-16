/-
`mathri_tanpif_p4` without FMA: the `tanpi` of `Mathri.Pi.F32.Mod1.Fn` with Horner's rule in
products and sums (`nf`), on the kernel of degree 9 of the FMA program (`Mathri.Pi.F32.P4.Gen`).
Without FMA the kernel is within `4.1·2^-24` (`Mathri.Pi.F32.P4.NoFma.Cert`), and `tanpi` within
`12.0` ulp.
-/
module

public import Mathri.Pi.F32.P4.NoFma.Cert

@[expose] public section

namespace Mathri.Pi.F32.P4.NoFma

open Mathri.Pi Mathri.Pi.Mod1
open Mathri.Pi.F32.P4.NoFma (Cert.c Cert.cs Cert.ε Cert.ker_ok Cert.sp_ok)

def tanpif_p4 : CertifiedPi32 where
  which := .tan
  fn := mFn true Cert.c Cert.cs .tan "mathri_tanpif_p4"
  p := some 4
  theorem_ := "Mathri.Pi.F32.P4.NoFma.tanpif_p4"
  sound := mFn_spec Cert.ker_ok Cert.sp_ok (by unfold PBound tanB Cert.ε; norm_num) _

end Mathri.Pi.F32.P4.NoFma
