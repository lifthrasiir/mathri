/-
`mathri_cbrt_cr` (docs/cbrt.md): the binary64 `cbrt`, correctly rounded in every rounding
mode, with no axiom (`Mathri.Cbrt.F64.fn_spec`). It uses no FMA, so it serves both ladders.
-/
module

public import Mathri.Cbrt.F64.CR.Spec
public import Mathri.Cbrt.Promise

@[expose] public section

namespace Mathri.Cbrt.F64.CR.Gen

/-- `mathri_cbrt_cr`. -/
def fn : Mathri.IR.Fn1D := Mathri.Cbrt.F64.fn

/-- **`mathri_cbrt_cr` is correctly rounded in every rounding mode**, with no axiom. -/
theorem spec (m : Mathri.IR.Mode) : CbrtSpec64RM m (fn.runM m) := Mathri.Cbrt.F64.fn_spec m

/-- `mathri_cbrt_cr` in round-to-nearest, as the family promises. -/
def cr : CertifiedCbrtCR where
  fn := fn
  theorem_ := "Mathri.Cbrt.F64.CR.Gen.cr"
  sound := Mathri.Cbrt.F64.fn_cr

end Mathri.Cbrt.F64.CR.Gen
