/-
`mathri_cbrtf_cr` (docs/cbrtf.md): the binary32 `cbrt`, correctly rounded in every rounding mode,
with no axiom (`Mathri.Cbrt.F32.fn_spec`).
-/
module

public import Mathri.Cbrt.F32.CR.Spec
public import Mathri.Cbrt.Promise

@[expose] public section

namespace Mathri.Cbrt.F32.CR.Gen

/-- `mathri_cbrtf_cr`. -/
def fn : Mathri.IR.Fn1 := Mathri.Cbrt.F32.fn

/-- **`mathri_cbrtf_cr` is correctly rounded in every rounding mode**, with no axiom. -/
theorem spec (m : Mathri.IR.Mode) : CbrtSpec32RM m (fn.runM m) := Mathri.Cbrt.F32.fn_spec m

/-- `mathri_cbrtf_cr` in round-to-nearest, as the family promises. -/
def cr : CertifiedCbrtfCR where
  fn := fn
  theorem_ := "Mathri.Cbrt.F32.CR.Gen.cr"
  sound := Mathri.Cbrt.F32.fn_cr

end Mathri.Cbrt.F32.CR.Gen
