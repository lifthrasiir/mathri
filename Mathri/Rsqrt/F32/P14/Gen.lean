/-
`mathri_rsqrtf_p14` (docs/rsqrtf.md): the binary32 `rsqrt` within `2^14` ulp, a bit-trick seed and
one Newton step in binary32 arithmetic without FMA, with no axiom
(`Mathri.Rsqrt.F32.P14.fn_spec`). Outside round-to-nearest it runs `mathri_rsqrtf_cr`
(`certified_any`).
-/
module

public import Mathri.Rsqrt.F32.P14.Spec
public import Mathri.Rsqrt.F32.CR.Any

@[expose] public section

namespace Mathri.Rsqrt.F32.P14.Gen

/-- Within `2^14` ulp. -/
def certified : CertifiedRsqrtf where
  fn := fn
  p := 14
  theorem_ := "Mathri.Rsqrt.F32.P14.Gen.certified"
  sound := fn_spec

/-- `mathri_rsqrtf_p14`, with `mathri_rsqrtf_cr` outside round-to-nearest, keeps its promise in
every mode. -/
theorem certified_any (m : Mathri.IR.Mode) :
    RsqrtSpec32 (certified.fn.runAlt Mathri.Rsqrt.F32.CR.Any.certified0.fn m) 14 :=
  rsqrtf_alt certified Mathri.Rsqrt.F32.CR.Any.certified0 Mathri.Rsqrt.F32.CR.Any.any (by decide) m

end Mathri.Rsqrt.F32.P14.Gen
