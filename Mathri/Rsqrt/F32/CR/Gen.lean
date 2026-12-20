/-
`mathri_rsqrtf_cr` (docs/rsqrtf.md): the binary32 `rsqrt`, correctly rounded in every rounding
mode, with no axiom (`Mathri.Rsqrt.F32.fn_spec`).
-/
module

public import Mathri.Rsqrt.F32.CR.Spec
public import Mathri.Rsqrt.Promise

@[expose] public section

namespace Mathri.Rsqrt.F32.CR.Gen

/-- `mathri_rsqrtf_cr`. -/
def fn : Mathri.IR.Fn1 := Mathri.Rsqrt.F32.fn

/-- **`mathri_rsqrtf_cr` is correctly rounded in every rounding mode**, with no axiom. -/
theorem spec (m : Mathri.IR.Mode) : RsqrtSpec32RM m (fn.runM m) := Mathri.Rsqrt.F32.fn_spec m

/-- `mathri_rsqrtf_cr` in round-to-nearest, as the family promises. -/
def cr : CertifiedRsqrtfCR where
  fn := fn
  theorem_ := "Mathri.Rsqrt.F32.CR.Gen.cr"
  sound := Mathri.Rsqrt.F32.fn_cr

end Mathri.Rsqrt.F32.CR.Gen
