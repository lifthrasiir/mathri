/-
`mathri_sincf_p0`: the binary32 `sinc` within an ulp, from the body of `mathri_sin_p9`, with no axiom.
-/
module

public import Mathri.Special.Sinc.F32.Fn
public import Mathri.Sin.F64.P9.Gen

@[expose] public section

namespace Mathri.Special.Sinc.F32.P0.Gen

/-- The certified function. -/
def certified : CertifiedSinc32 where
  fn := sfFn "mathri_sincf_p0" "sin_p9_frame" Sin.F64.P9.Gen.certified.fn
  p := 0
  theorem_ := "Mathri.Special.Sinc.F32.P0.Gen.certified"
  sound := sfFn_spec Sin.F64.P9.Gen.certified.sound (by decide) _ _

end Mathri.Special.Sinc.F32.P0.Gen
