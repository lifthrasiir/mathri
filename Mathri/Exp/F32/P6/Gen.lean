/-
`mathri_expf_p6`: within 2^6 ulp with no axiom, in binary32 arithmetic below `87` in magnitude
(`Mathri.Exp.F32.PnFn`, the kernel of `Mathri.Exp.F32.P6.Cert`), `mathri_expf_p0` elsewhere.
-/
module

public import Mathri.Exp.F32.Inst
public import Mathri.Exp.F32.PnFn
public import Mathri.Exp.F32.P6.Cert

@[expose] public section

namespace Mathri.Exp.F32.P6.Gen

open Mathri.Exp Mathri.Exp2

/-- Within 2^6 ulp, in binary32 arithmetic below `87` in magnitude. -/
def p6 : CertifiedExpf where
  fn := epLFn Mathri.Exp.F32.Inst.E (e2pKIR Mathri.Exp.F32.P6.Cert.cw) "mathri_expf_p6"
  p := 6
  theorem_ := "Mathri.Exp.F32.P6.Gen.p6"
  sound := epLFn_spec Mathri.Exp.F32.Inst.inst (fun r ρ => e2pKIR_eval r ρ _) _ (by norm_num)
    Mathri.Exp.F32.P6.Cert.ε_nonneg Mathri.Exp.F32.P6.Cert.ε_le8 Mathri.Exp.F32.P6.Cert.ε_le
    Mathri.Exp.F32.P6.Cert.ker_ok

end Mathri.Exp.F32.P6.Gen
