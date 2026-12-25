/-
`mathri_sinhcf_p0`: the binary32 `sinh(x)/x` within an ulp, on the kernel of the FMA-free `mathri_sinhf_p0`,
with no axiom. It has no FMA, so that it serves both kinds of targets.
-/
module

public import Mathri.Special.Sinhc.F32.Fn

@[expose] public section

namespace Mathri.Special.Sinhc.F32.P0.Gen

/-- The certified function. -/
def certified : CertifiedSinhc32 where
  fn := shcFn "mathri_sinhcf_p0"
  p := 0
  theorem_ := "Mathri.Special.Sinhc.F32.P0.Gen.certified"
  sound := shcFn_spec _

end Mathri.Special.Sinhc.F32.P0.Gen
