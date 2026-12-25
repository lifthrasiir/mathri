/-
`mathri_cosm1f_p0` without FMA, from the body of the FMA-free `mathri_sin_p9`.
-/
module

public import Mathri.Special.Cosm1.F32.Fn
public import Mathri.Sin.F64.P9.NoFma

@[expose] public section

namespace Mathri.Special.Cosm1.F32.P0.NoFma

/-- The certified function. -/
def certified : CertifiedCosm132 where
  fn := cfFn "mathri_cosm1f_p0" "sin_p9_nf_frame" Sin.F64.P9.NoFma.certified.fn
  p := 0
  theorem_ := "Mathri.Special.Cosm1.F32.P0.NoFma.certified"
  sound := cfFn_spec Sin.F64.P9.NoFma.certified.sound (by decide) _ _

end Mathri.Special.Cosm1.F32.P0.NoFma
