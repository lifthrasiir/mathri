/-
`mathri_exp10m1f_p14` without FMA: within 2^14 ulp with no axiom, in binary32 arithmetic on
`0 < |x| < 37.5` (`Mathri.Exp10m1.e10m1pFn_spec`: the reduction `Mathri.Exp10m1.e10m1RedN`, the
kernel
of `Mathri.Exp10m1.F32.P14.NoFma.Cert`), `mathri_exp10m1f_p0` elsewhere.
-/
module

public import Mathri.Exp10m1.F32.P0.Gen
public import Mathri.Exp10m1.F32.PnFn
public import Mathri.Exp10m1.F32.P14.NoFma.Cert

@[expose] public section

namespace Mathri.Exp10m1.F32.P14.NoFma

open Mathri.Exp10m1

/-- Within 2^14 ulp without FMA, in binary32 arithmetic on `0 < |x| < 37.5`. -/
def certified : CertifiedExp10m1f where
  fn := e10m1pFn false e10m1TNIR e10m1RNIR (e10m1KNIR Mathri.Exp10m1.F32.P14.NoFma.Cert.cwL
    Mathri.Exp10m1.F32.P14.NoFma.Cert.cw0 Mathri.Exp10m1.F32.P14.NoFma.Cert.cw)
    Mathri.Exp10m1.F32.P0.Gen.certified.fn.body "mathri_exp10m1f_p14"
  p := 14
  theorem_ := "Mathri.Exp10m1.F32.P14.NoFma.certified"
  sound := e10m1pFn_spec e10m1TNIR_eval e10m1RNIR_eval (fun r ρ => e10m1KNIR_eval _ _ _ r ρ) _
    Mathri.Exp10m1.F32.P0.Gen.certified.sound e10m1RedN Mathri.Exp10m1.F32.P14.NoFma.Cert.ker_ok
    (by norm_num) (by norm_num)
    (by norm_num) Mathri.Exp10m1.F32.P14.NoFma.Cert.ε_nonneg Mathri.Exp10m1.F32.P14.NoFma.Cert.ε_le
    Mathri.Exp10m1.F32.P14.NoFma.Cert.ok0 Mathri.Exp10m1.F32.P14.NoFma.Cert.ok1

end Mathri.Exp10m1.F32.P14.NoFma
