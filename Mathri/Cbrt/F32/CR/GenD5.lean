/-
`mathri_cbrtf_cr_d5`: the correctly rounded binary32 `cbrt` with a polynomial of degree 5
(`Mathri.Cbrt.F32.Fn`): the FMA-free `mathri_cbrtf_cr`, for tests and measurements.
-/
module

public import Mathri.Cbrt.F32.CR.Spec
public import Mathri.Cbrt.Promise

@[expose] public section

namespace Mathri.Cbrt.F32.CR.GenD5

/-- The certified function. -/
def cr : CertifiedCbrtfCR where
  fn := ⟨"mathri_cbrtf_cr_d5", Mathri.Cbrt.F32.fn.body⟩
  theorem_ := "Mathri.Cbrt.F32.CR.GenD5.cr"
  sound := Mathri.Cbrt.F32.fn_cr

end Mathri.Cbrt.F32.CR.GenD5
