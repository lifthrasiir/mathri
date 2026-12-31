/-
`mathri_rsqrtf_p2` (docs/rsqrtf.md): the binary32 `rsqrt` within `2^2` ulp, `1/√x` in binary32
arithmetic (a square root and a division) in every mode, with no axiom (`Mathri.Rsqrt.F32.P2.fn_specM`).
-/
module

public import Mathri.Rsqrt.F32.P2.Spec
public import Mathri.Rsqrt.Promise

@[expose] public section

namespace Mathri.Rsqrt.F32.P2.Gen

/-- Within `2^2` ulp. -/
def certified : CertifiedRsqrtf where
  fn := fn
  p := 2
  theorem_ := "Mathri.Rsqrt.F32.P2.Gen.certified"
  sound := fn_spec

/-- `mathri_rsqrtf_p2` keeps its promise in every rounding mode. -/
theorem certified_any (m : Mathri.IR.Mode) : RsqrtSpec32 (certified.fn.runM m) 2 :=
  fn_specM m

end Mathri.Rsqrt.F32.P2.Gen
