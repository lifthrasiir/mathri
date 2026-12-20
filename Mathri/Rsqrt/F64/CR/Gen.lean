/-
`mathri_rsqrt_cr` (docs/rsqrt.md): the binary64 `rsqrt`, correctly rounded in every rounding
mode, with no axiom (`Mathri.Rsqrt.F64.fn_spec`). It uses no FMA, so it serves both ladders.
-/
module

public import Mathri.Rsqrt.F64.CR.Spec
public import Mathri.Rsqrt.Promise

@[expose] public section

namespace Mathri.Rsqrt.F64.CR.Gen

/-- `mathri_rsqrt_cr`. -/
def fn : Mathri.IR.Fn1D := Mathri.Rsqrt.F64.fn

/-- **`mathri_rsqrt_cr` is correctly rounded in every rounding mode**, with no axiom. -/
theorem spec (m : Mathri.IR.Mode) : RsqrtSpec64RM m (fn.runM m) := Mathri.Rsqrt.F64.fn_spec m

/-- `mathri_rsqrt_cr` in round-to-nearest, as the family promises. -/
def cr : CertifiedRsqrtCR where
  fn := fn
  theorem_ := "Mathri.Rsqrt.F64.CR.Gen.cr"
  sound := Mathri.Rsqrt.F64.fn_cr

end Mathri.Rsqrt.F64.CR.Gen
