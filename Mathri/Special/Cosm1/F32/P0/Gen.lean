/-
`mathri_cosm1f_p0`: the binary32 `cos(x) - 1` within an ulp, from the body of `mathri_sin_p9`, with no axiom.
-/
module

public import Mathri.Special.Cosm1.F32.Fn
public import Mathri.Sin.F64.P9.Gen

@[expose] public section

namespace Mathri.Special.Cosm1.F32.P0.Gen

/-- The certified function. -/
def certified : CertifiedCosm132 where
  fn := cfFn "mathri_cosm1f_p0" "sin_p9_frame" Sin.F64.P9.Gen.certified.fn
  p := 0
  theorem_ := "Mathri.Special.Cosm1.F32.P0.Gen.certified"
  sound := cfFn_spec Sin.F64.P9.Gen.certified.sound (by decide) _ _

end Mathri.Special.Cosm1.F32.P0.Gen
