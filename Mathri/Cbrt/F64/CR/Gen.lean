/-
`mathri_cbrt_cr` (docs/cbrt.md): the binary64 `cbrt`, correctly rounded in every rounding mode, with
no axiom: with FMA, a fast path in round-to-nearest before the integer program
(`Mathri.Cbrt.F64.d6Fn_spec`); without, the integer program alone (`crNoFma`,
`Mathri.Cbrt.F64.fn_spec`).
-/
module

public import Mathri.Cbrt.F64.CR.D6Spec
public import Mathri.Cbrt.Promise

@[expose] public section

namespace Mathri.Cbrt.F64.CR.Gen

/-- `mathri_cbrt_cr`. -/
def fn : Mathri.IR.Fn1D := Mathri.Cbrt.F64.d6Fn

/-- **`mathri_cbrt_cr` is correctly rounded in every rounding mode**, with no axiom. -/
theorem spec (m : Mathri.IR.Mode) : CbrtSpec64RM m (fn.runM m) := Mathri.Cbrt.F64.d6Fn_spec m

/-- `mathri_cbrt_cr` in round-to-nearest, as the family promises. -/
def cr : CertifiedCbrtCR where
  fn := fn
  theorem_ := "Mathri.Cbrt.F64.CR.Gen.cr"
  sound := Mathri.Cbrt.F64.d6Fn_cr

/-- **The FMA-free `mathri_cbrt_cr` is correctly rounded in every rounding mode**, with no axiom. -/
theorem specNoFma (m : Mathri.IR.Mode) : CbrtSpec64RM m (Mathri.Cbrt.F64.fn.runM m) :=
  Mathri.Cbrt.F64.fn_spec m

/-- The FMA-free `mathri_cbrt_cr`: the integer program. -/
def crNoFma : CertifiedCbrtCR where
  fn := Mathri.Cbrt.F64.fn
  theorem_ := "Mathri.Cbrt.F64.CR.Gen.crNoFma"
  sound := Mathri.Cbrt.F64.fn_cr

end Mathri.Cbrt.F64.CR.Gen
