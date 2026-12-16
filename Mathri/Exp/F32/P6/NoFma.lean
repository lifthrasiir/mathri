/-
`mathri_expf_p6` without FMA: within 2^6 ulp with no axiom, in binary32 arithmetic below
`87` in magnitude (`Mathri.Exp.epNFn` on the kernel without FMA of `Mathri.Exp.F32.P6.NoFma.Cert`),
`mathri_expf_p0` of `Mathri.Exp.F32.Fn` (FMA-free) elsewhere.
-/
module

public import Mathri.Exp.F32.Inst
public import Mathri.Exp.F32.NoFma.PnFn
public import Mathri.Exp.F32.P6.NoFma.Cert

@[expose] public section

namespace Mathri.Exp.F32.P6.NoFma

open Mathri.Exp Mathri.Exp2

/-- Within 2^6 ulp without FMA, in binary32 arithmetic below `87` in magnitude. -/
def certified : CertifiedExpf where
  fn := epNFn Mathri.Exp.F32.Inst.E (e2pKNIR Mathri.Exp.F32.P6.NoFma.Cert.cw) "mathri_expf_p6"
  p := 6
  theorem_ := "Mathri.Exp.F32.P6.NoFma.certified"
  sound := epNFn_spec Mathri.Exp.F32.Inst.inst (fun r ρ => e2pKNIR_eval r ρ _) _ (by norm_num)
    Mathri.Exp.F32.P6.NoFma.Cert.ε_nonneg Mathri.Exp.F32.P6.NoFma.Cert.ε_le8 Mathri.Exp.F32.P6.NoFma.Cert.ε_le Mathri.Exp.F32.P6.NoFma.Cert.ker_ok

end Mathri.Exp.F32.P6.NoFma
