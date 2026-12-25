/-
`mathri_rgammaf_p0`: the binary32 `1/Γ(x)` within an ulp, from the body of the FMA-free
`mathri_tgamma_p0_free` (`mathri_tgamma_p0` off its quick kernel), with no axiom. It has no FMA, so that it serves both kinds of targets.
-/
module

public import Mathri.Special.Rgamma.F32.Fn
public import Mathri.Special.Tgamma.F64.P0.Wide

@[expose] public section

namespace Mathri.Special.Rgamma.F32.P0.Gen

/-- The certified function. -/
def certified : CertifiedRgamma32 where
  fn := rgfFn "mathri_rgammaf_p0" "tgamma_nf_frame" Tgamma.F64.P0.GenFree.p0Wide.fn
  p := 0
  theorem_ := "Mathri.Special.Rgamma.F32.P0.Gen.certified"
  sound := rgfFn_spec Tgamma.F64.P0.GenFree.p0Wide.sound _ _

end Mathri.Special.Rgamma.F32.P0.Gen
