/-
`mathri_exp10f_p16`: within 2^16 ulp with no axiom, in binary32 arithmetic below `37.5` in
magnitude (`Mathri.Exp10.e10pFastLIR` on the kernel of `Mathri.Exp10.F32.P16.Cert`, degree 2),
`mathri_exp10f_p0` (`Mathri.Exp10.F32.Fn`) elsewhere.
-/
module

public import Mathri.Exp10.F32.Inst
public import Mathri.Exp10.F32.PnFn
public import Mathri.Exp10.F32.P16.Cert

@[expose] public section

namespace Mathri.Exp10.F32.P16.Gen

open Mathri.Exp10 Mathri.Exp2 Mathri.Exp10.F32.Inst

/-- Within 2^16 ulp, in binary32 arithmetic below `37.5` in magnitude. -/
def p16 : CertifiedExp10f where
  fn := e10pLFn (e10pFastLIR (e2pKIR Cert.cw)) (e10FnFma E "mathri_exp10f_p0").body
    "mathri_exp10f_p16"
  p := 16
  theorem_ := "Mathri.Exp10.F32.P16.Gen.p16"
  sound := e10pLFn_spec (by norm_num)
    (fun x hx h => e10pFastLIR_spec (fun r ρ => e2pKIR_eval r ρ _) _ Cert.ε_nonneg Cert.ε_le8
      Cert.ε_le Cert.ker_ok x hx h)
    (exp10Spec32_rn (e10FnFma_faithful inst poly63 "mathri_exp10f_p0" .nearest))

end Mathri.Exp10.F32.P16.Gen
