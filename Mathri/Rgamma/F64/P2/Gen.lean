/-
`mathri_rgamma_p2`: the binary64 `1/Γ(x)` within 4 ulp, from the body of the FMA-free
`mathri_tgamma_p0`, with no axiom. It has no FMA, so that it serves both kinds of targets.
-/
module

public import Mathri.Rgamma.F64.Bound
public import Mathri.Tgamma.F64.P0.Gen

@[expose] public section

namespace Mathri.Rgamma.F64.P2.Gen

/-- The certified function. -/
def certified : CertifiedRgamma64 where
  fn := rgdFn "mathri_rgamma_p2" "tgamma_nf_frame" Tgamma.F64.P0.Gen.p0NoFma.fn
  p := 2
  theorem_ := "Mathri.Rgamma.F64.P2.Gen.certified"
  sound := rgdFn_spec Tgamma.F64.P0.Gen.p0NoFma.sound _ _

end Mathri.Rgamma.F64.P2.Gen
