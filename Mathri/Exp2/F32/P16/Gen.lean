/-
`mathri_exp2f_p16`: within 2^16 ulp with no axiom, in binary32 arithmetic below `125` in magnitude
(`Mathri.Exp2.F32.PnFn`, the kernel of `Mathri.Exp2.F32.P16.Cert`), `mathri_exp2f_p0` elsewhere.
-/
module

public import Mathri.Exp2.F32.Inst
public import Mathri.Exp2.F32.PnFn
public import Mathri.Exp2.F32.P16.Cert

@[expose] public section

namespace Mathri.Exp2.F32.P16.Gen

open Mathri.Exp2

/-- Within 2^16 ulp, in binary32 arithmetic below `125` in magnitude. -/
def p16 : CertifiedExp2f where
  fn := e2pLFn Mathri.Exp2.F32.Inst.W (e2pKIR Mathri.Exp2.F32.P16.Cert.cw) "mathri_exp2f_p16"
  p := 16
  theorem_ := "Mathri.Exp2.F32.P16.Gen.p16"
  sound := e2pLFn_spec Mathri.Exp2.F32.Inst.inst (fun r ρ => e2pKIR_eval r ρ _) _ (by norm_num)
    Mathri.Exp2.F32.P16.Cert.ε_le Mathri.Exp2.F32.P16.Cert.ε_le8 Mathri.Exp2.F32.P16.Cert.ker_ok

end Mathri.Exp2.F32.P16.Gen
