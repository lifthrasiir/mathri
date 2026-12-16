/-
`mathri_exp2f_p6`: within 2^6 ulp with no axiom, in binary32 arithmetic below `125` in magnitude
(`Mathri.Exp2.F32.PnFn`, the kernel of `Mathri.Exp2.F32.P6.Cert`), `mathri_exp2f_p0` elsewhere.
-/
module

public import Mathri.Exp2.F32.Inst
public import Mathri.Exp2.F32.PnFn
public import Mathri.Exp2.F32.P6.Cert

@[expose] public section

namespace Mathri.Exp2.F32.P6.Gen

open Mathri.Exp2

/-- Within 2^6 ulp, in binary32 arithmetic below `125` in magnitude. -/
def p6 : CertifiedExp2f where
  fn := e2pLFn Mathri.Exp2.F32.Inst.W (e2pKIR Mathri.Exp2.F32.P6.Cert.cw) "mathri_exp2f_p6"
  p := 6
  theorem_ := "Mathri.Exp2.F32.P6.Gen.p6"
  sound := e2pLFn_spec Mathri.Exp2.F32.Inst.inst (fun r ρ => e2pKIR_eval r ρ _) _ (by norm_num)
    Mathri.Exp2.F32.P6.Cert.ε_le Mathri.Exp2.F32.P6.Cert.ε_le8 Mathri.Exp2.F32.P6.Cert.ker_ok

end Mathri.Exp2.F32.P6.Gen
