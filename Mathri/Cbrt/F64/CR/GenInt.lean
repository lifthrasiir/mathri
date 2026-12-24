/-
`mathri_cbrt_cr_int`: the correctly rounded binary64 `cbrt` by the integer program alone, on every
input: the FMA-free `mathri_cbrt_cr` and the cold path of the one with FMA, for tests and
measurements.
-/
module

public import Mathri.Cbrt.F64.CR.Spec
public import Mathri.Cbrt.Promise

@[expose] public section

namespace Mathri.Cbrt.F64.CR.GenInt

/-- `mathri_cbrt_cr_int`. -/
def fn : Mathri.IR.Fn1D := ⟨"mathri_cbrt_cr_int", Mathri.Cbrt.F64.fn.body⟩

/-- The certified function. -/
def cr : CertifiedCbrtCR where
  fn := fn
  theorem_ := "Mathri.Cbrt.F64.CR.GenInt.cr"
  sound := Mathri.Cbrt.F64.fn_cr

end Mathri.Cbrt.F64.CR.GenInt
