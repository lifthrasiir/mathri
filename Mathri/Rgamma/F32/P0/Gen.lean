/-
`mathri_rgammaf_p0`: the binary32 `1/Γ(x)` within an ulp, from the body of the FMA-free
`mathri_tgamma_p0`, with no axiom. It has no FMA, so that it serves both kinds of targets.
-/
module

public import Mathri.Rgamma.F32.Fn
public import Mathri.Tgamma.F64.P0.Gen

@[expose] public section

namespace Mathri.Rgamma.F32.P0.Gen

/-- The certified function. -/
def certified : CertifiedRgamma32 where
  fn := rgfFn "mathri_rgammaf_p0" "tgamma_nf_frame" Tgamma.F64.P0.Gen.p0NoFma.fn
  p := 0
  theorem_ := "Mathri.Rgamma.F32.P0.Gen.certified"
  sound := rgfFn_spec Tgamma.F64.P0.Gen.p0NoFma.sound _ _

end Mathri.Rgamma.F32.P0.Gen
