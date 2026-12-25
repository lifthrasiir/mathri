/-
`mathri_rsqrt_cr_int`: the correctly rounded binary64 `rsqrt` by the integer program alone, on every
input: the cold path of `mathri_rsqrt_cr` and what it runs in the directed modes, for tests and
measurements.
-/
module

public import Mathri.Rsqrt.F64.CR.Spec
public import Mathri.Rsqrt.Promise

@[expose] public section

namespace Mathri.Rsqrt.F64.CR.GenInt

/-- `mathri_rsqrt_cr_int`. -/
def fn : Mathri.IR.Fn1D := ⟨"mathri_rsqrt_cr_int", Mathri.Rsqrt.F64.fn.body⟩

/-- The certified function. -/
def cr : CertifiedRsqrtCR where
  fn := fn
  theorem_ := "Mathri.Rsqrt.F64.CR.GenInt.cr"
  sound := Mathri.Rsqrt.F64.fn_cr

end Mathri.Rsqrt.F64.CR.GenInt
