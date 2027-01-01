/-
`mathri_rsqrt_cr_wide` (docs/rsqrt.md): `mathri_rsqrt_cr` with FMA with the kernel of `CR/FastWide.lean`, correctly rounded
in every rounding mode, with no axiom. The SPMD versions of `mathri_rsqrt_cr` run it.
-/
module

public import Mathri.Rsqrt.F64.CR.FastSpec
public import Mathri.Rsqrt.Promise

@[expose] public section

namespace Mathri.Rsqrt.F64.CR.GenWide

/-- **`mathri_rsqrt_cr_wide` is correctly rounded in every rounding mode**, with no axiom. -/
theorem spec (m : Mathri.IR.Mode) : RsqrtSpec64RM m (Mathri.Rsqrt.F64.wideFn.runM m) :=
  Mathri.Rsqrt.F64.wideFn_spec m

/-- `mathri_rsqrt_cr_wide` in round-to-nearest, as the family promises. -/
def cr : CertifiedRsqrtCR where
  fn := Mathri.Rsqrt.F64.wideFn
  theorem_ := "Mathri.Rsqrt.F64.CR.GenWide.cr"
  sound := Mathri.Rsqrt.F64.wideFn_cr

end Mathri.Rsqrt.F64.CR.GenWide
