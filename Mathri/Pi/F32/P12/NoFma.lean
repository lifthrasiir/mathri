/-
`mathri_sinpif_p12` and `mathri_cospif_p12` without FMA: the program of `Mathri.Pi.F32.Mod1.Fn`
with Horner's rule in products and sums (`nf`), on the kernel of degree 5 of the FMA programs
(`Mathri.Pi.F32.P12.Gen`). Without FMA the kernel is still within `2300·2^-24`
(`Mathri.Pi.F32.P12.NoFma.Cert`): `sinpi` within `2300.5` ulp, `cospi` within `2300.6`.
-/
module

public import Mathri.Pi.F32.P12.NoFma.Cert

@[expose] public section

namespace Mathri.Pi.F32.P12.NoFma

open Mathri.Pi Mathri.Pi.Mod1
open Mathri.Pi.F32.P12.NoFma (Cert.c Cert.cs Cert.ε Cert.ker_ok Cert.sp_ok)

def sinpif_p12 : CertifiedPi32 where
  which := .sin
  fn := mFn true Cert.c Cert.cs .sin "mathri_sinpif_p12"
  p := some 12
  theorem_ := "Mathri.Pi.F32.P12.NoFma.sinpif_p12"
  sound := mFn_spec Cert.ker_ok Cert.sp_ok (by unfold PBound Cert.ε; norm_num) _

def cospif_p12 : CertifiedPi32 where
  which := .cos
  fn := mFn true Cert.c Cert.cs .cos "mathri_cospif_p12"
  p := some 12
  theorem_ := "Mathri.Pi.F32.P12.NoFma.cospif_p12"
  sound := mFn_spec Cert.ker_ok Cert.sp_ok (by unfold PBound Cert.ε; norm_num) _

end Mathri.Pi.F32.P12.NoFma
