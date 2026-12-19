/-
`mathri_exp10f_p16` without FMA: within 2^16 ulp with no axiom, in binary32 arithmetic below
`37.5` in magnitude (`Mathri.Exp10.e10pFastNIR` on the kernel without FMA of degree 2 of
`Mathri.Exp10.F32.P16.NoFma.Cert`), the FMA-free `mathri_exp10f_p0` (`Mathri.Exp10.F32.Fn`)
elsewhere.
-/
module

public import Mathri.Exp10.F32.Inst
public import Mathri.Exp10.F32.NoFma.PnFn
public import Mathri.Exp10.F32.P16.NoFma.Cert

@[expose] public section

namespace Mathri.Exp10.F32.P16.NoFma

open Mathri.Exp10 Mathri.Exp2 Mathri.Exp10.F32.Inst

/-- Within 2^16 ulp without FMA, in binary32 arithmetic below `37.5` in magnitude. -/
def certified : CertifiedExp10f where
  fn := e10pLFn (e10pFastNIR (e2pKNIR Cert.cw)) (e10FnB E "mathri_exp10f_p0").body
    "mathri_exp10f_p16"
  p := 16
  theorem_ := "Mathri.Exp10.F32.P16.NoFma.certified"
  sound := e10pLFn_spec (by norm_num)
    (fun x hx h => e10pFastNIR_spec (fun r ρ => e2pKNIR_eval r ρ _) _ Cert.ε_nonneg Cert.ε_le8
      Cert.ε_le Cert.ker_ok x hx h)
    (exp10Spec32_rn (e10FnB_faithful inst poly63 "mathri_exp10f_p0" .nearest))

end Mathri.Exp10.F32.P16.NoFma
