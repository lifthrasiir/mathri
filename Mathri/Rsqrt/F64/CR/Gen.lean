/-
`mathri_rsqrt_cr` (docs/rsqrt.md): the binary64 `rsqrt`, correctly rounded in every rounding
mode, with no axiom: with FMA, a fast path in round-to-nearest before the integer program
(`Mathri.Rsqrt.F64.fastFn_spec`); without, the integer program alone (`crNoFma`,
`Mathri.Rsqrt.F64.fn_spec`).
-/
module

public import Mathri.Rsqrt.F64.CR.FastSpec
public import Mathri.Rsqrt.Promise

@[expose] public section

namespace Mathri.Rsqrt.F64.CR.Gen

/-- `mathri_rsqrt_cr`. -/
def fn : Mathri.IR.Fn1D := Mathri.Rsqrt.F64.fastFn

/-- **`mathri_rsqrt_cr` is correctly rounded in every rounding mode**, with no axiom. -/
theorem spec (m : Mathri.IR.Mode) : RsqrtSpec64RM m (fn.runM m) := Mathri.Rsqrt.F64.fastFn_spec m

/-- `mathri_rsqrt_cr` in round-to-nearest, as the family promises. -/
def cr : CertifiedRsqrtCR where
  fn := fn
  theorem_ := "Mathri.Rsqrt.F64.CR.Gen.cr"
  sound := Mathri.Rsqrt.F64.fastFn_cr

/-- **The FMA-free `mathri_rsqrt_cr` is correctly rounded in every rounding mode**, with no axiom. -/
theorem specNoFma (m : Mathri.IR.Mode) : RsqrtSpec64RM m (Mathri.Rsqrt.F64.fn.runM m) :=
  Mathri.Rsqrt.F64.fn_spec m

/-- The FMA-free `mathri_rsqrt_cr`: the integer program. -/
def crNoFma : CertifiedRsqrtCR where
  fn := Mathri.Rsqrt.F64.fn
  theorem_ := "Mathri.Rsqrt.F64.CR.Gen.crNoFma"
  sound := Mathri.Rsqrt.F64.fn_cr

end Mathri.Rsqrt.F64.CR.Gen
