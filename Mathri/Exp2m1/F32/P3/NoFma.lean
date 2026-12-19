/-
`mathri_exp2m1f_p3` without FMA: within 2^3 ulp with no axiom, in binary32 arithmetic on
`0 < |x| < 87` (`Mathri.Exp2m1.e2m1pFn_spec`: the reduction of `exp2f_p6`, the kernel of
`Mathri.Exp2m1.F32.P3.NoFma.Cert`), `mathri_exp2m1f_p0` elsewhere.
-/
module

public import Mathri.Exp2m1.F32.P0.Gen
public import Mathri.Exp2m1.F32.PnFn
public import Mathri.Exp2m1.F32.P3.NoFma.Cert

@[expose] public section

namespace Mathri.Exp2m1.F32.P3.NoFma

open Mathri.Exp2m1 Mathri.Expm1

/-- Within 2^3 ulp without FMA, in binary32 arithmetic on `0 < |x| < 87`. -/
def certified : CertifiedExp2m1f where
  fn := em1pFn false e2m1TIR e2m1RIR
    (e2m1KNIR Mathri.Exp2m1.F32.P3.NoFma.Cert.cwL Mathri.Exp2m1.F32.P3.NoFma.Cert.cw0
      Mathri.Exp2m1.F32.P3.NoFma.Cert.cw)
    Mathri.Exp2m1.F32.P0.Gen.certified.fn.body "mathri_exp2m1f_p3"
  p := 3
  theorem_ := "Mathri.Exp2m1.F32.P3.NoFma.certified"
  sound := e2m1pFn_spec (fun r ρ => e2m1KNIR_eval _ _ _ r ρ) _
    Mathri.Exp2m1.F32.P0.Gen.certified.sound Mathri.Exp2m1.F32.P3.NoFma.Cert.ker_ok (by norm_num)
    Mathri.Exp2m1.F32.P3.NoFma.Cert.ε_nonneg Mathri.Exp2m1.F32.P3.NoFma.Cert.ε_le
    Mathri.Exp2m1.F32.P3.NoFma.Cert.ok0 Mathri.Exp2m1.F32.P3.NoFma.Cert.ok1

end Mathri.Exp2m1.F32.P3.NoFma
