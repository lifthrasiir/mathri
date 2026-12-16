/-
`mathri_exp2f_p6` without FMA: within 2^6 ulp with no axiom, in binary32 arithmetic below
`125` in magnitude (`Mathri.Exp2.e2pLFn` on the kernel without FMA of `Mathri.Exp2.F32.P6.NoFma.Cert`),
`mathri_exp2f_p0` of `Mathri.Exp2.F32.Fn` (FMA-free) elsewhere.
-/
module

public import Mathri.Exp2.F32.Inst
public import Mathri.Exp2.F32.PnFn
public import Mathri.Exp2.F32.P6.NoFma.Cert

@[expose] public section

namespace Mathri.Exp2.F32.P6.NoFma

open Mathri.Exp2

/-- Within 2^6 ulp without FMA, in binary32 arithmetic below `125` in magnitude. -/
def certified : CertifiedExp2f where
  fn := e2pLFn Mathri.Exp2.F32.Inst.W (e2pKNIR Mathri.Exp2.F32.P6.NoFma.Cert.cw) "mathri_exp2f_p6"
  p := 6
  theorem_ := "Mathri.Exp2.F32.P6.NoFma.certified"
  sound := e2pLFn_spec Mathri.Exp2.F32.Inst.inst (fun r ρ => e2pKNIR_eval r ρ _) _ (by norm_num)
    Mathri.Exp2.F32.P6.NoFma.Cert.ε_le Mathri.Exp2.F32.P6.NoFma.Cert.ε_le8 Mathri.Exp2.F32.P6.NoFma.Cert.ker_ok

end Mathri.Exp2.F32.P6.NoFma
