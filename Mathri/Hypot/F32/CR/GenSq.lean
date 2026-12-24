/-
`mathri_hypotf_cr_sq`: the correctly rounded binary32 `hypot` with the two squares rounded apart
and the tests on the arguments (`Mathri.Hypot.F32.CR.Fn`): the FMA-free `mathri_hypotf_cr` and the
cold path of the one with FMA, for tests and measurements.
-/
module

public import Mathri.Hypot.F32.CR.Fn

@[expose] public section

namespace Mathri.Hypot.F32.CR.GenSq

/-- The certified function. -/
def certified : CertifiedHypotfCR where
  fn := ⟨"mathri_hypotf_cr_sq", Mathri.Hypot.F32.crFn.body⟩
  theorem_ := "Mathri.Hypot.F32.hypotfCR_spec"
  sound := Mathri.Hypot.F32.crFn_run ▸ Mathri.Hypot.F32.hypotfCR_spec

end Mathri.Hypot.F32.CR.GenSq
