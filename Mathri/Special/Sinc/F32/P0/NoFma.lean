/-
`mathri_sincf_p0` without FMA, from the body of the FMA-free `mathri_sin_p9`.
-/
module

public import Mathri.Special.Sinc.F32.Fn
public import Mathri.Sin.F64.P9.NoFma

@[expose] public section

namespace Mathri.Special.Sinc.F32.P0.NoFma

/-- The certified function. -/
def certified : CertifiedSinc32 where
  fn := sfFn "mathri_sincf_p0" "sin_p9_nf_frame" Sin.F64.P9.NoFma.certified.fn
  p := 0
  theorem_ := "Mathri.Special.Sinc.F32.P0.NoFma.certified"
  sound := sfFn_spec Sin.F64.P9.NoFma.certified.sound (by decide) _ _

end Mathri.Special.Sinc.F32.P0.NoFma
