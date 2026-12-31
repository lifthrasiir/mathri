/-
`mathri_cbrt_cr` (docs/cbrt.md): the binary64 `cbrt`, correctly rounded in every rounding mode, with
no axiom: a fast path in every rounding mode before the integer program, with FMA
(`Mathri.Cbrt.F64.d6Fn_spec`) and without (`crNoFma`, `Mathri.Cbrt.F64.n6Fn_spec`).
-/
module

public import Mathri.Cbrt.F64.CR.D6Spec
public import Mathri.Cbrt.F64.CR.NoFmaSpec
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
theorem specNoFma (m : Mathri.IR.Mode) : CbrtSpec64RM m (Mathri.Cbrt.F64.n6Fn.runM m) :=
  Mathri.Cbrt.F64.n6Fn_spec m

/-- The FMA-free `mathri_cbrt_cr`. -/
def crNoFma : CertifiedCbrtCR where
  fn := Mathri.Cbrt.F64.n6Fn
  theorem_ := "Mathri.Cbrt.F64.CR.Gen.crNoFma"
  sound := Mathri.Cbrt.F64.n6Fn_cr

end Mathri.Cbrt.F64.CR.Gen
