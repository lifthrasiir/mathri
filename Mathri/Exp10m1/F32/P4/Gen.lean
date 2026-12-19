/-
`mathri_exp10m1f_p4` with FMA: within 2^4 ulp with no axiom, in binary32 arithmetic on
`0 < |x| < 37.5` (`Mathri.Exp10m1.e10m1pFn_spec`: the reduction `Mathri.Exp10m1.e10m1Red2`, the
kernel
of `Mathri.Exp10m1.F32.P4.Cert`), `mathri_exp10m1f_p0` elsewhere.
-/
module

public import Mathri.Exp10m1.F32.P0.Gen
public import Mathri.Exp10m1.F32.PnFn
public import Mathri.Exp10m1.F32.P4.Cert

@[expose] public section

namespace Mathri.Exp10m1.F32.P4.Gen

open Mathri.Exp10m1

/-- Within 2^4 ulp with FMA, in binary32 arithmetic on `0 < |x| < 37.5`. -/
def p4 : CertifiedExp10m1f where
  fn := e10m1pFn true e10m1TFIR e10m1R2IR (e10m1KIR Mathri.Exp10m1.F32.P4.Cert.cwL
    Mathri.Exp10m1.F32.P4.Cert.cw0 Mathri.Exp10m1.F32.P4.Cert.cw)
    Mathri.Exp10m1.F32.P0.Gen.certified.fn.body "mathri_exp10m1f_p4"
  p := 4
  theorem_ := "Mathri.Exp10m1.F32.P4.Gen.p4"
  sound := e10m1pFn_spec e10m1TFIR_eval e10m1R2IR_eval (fun r ρ => e10m1KIR_eval _ _ _ r ρ) _
    Mathri.Exp10m1.F32.P0.Gen.certified.sound e10m1Red2 Mathri.Exp10m1.F32.P4.Cert.ker_ok (by
    norm_num) (by norm_num)
    (by norm_num) Mathri.Exp10m1.F32.P4.Cert.ε_nonneg Mathri.Exp10m1.F32.P4.Cert.ε_le
    Mathri.Exp10m1.F32.P4.Cert.ok0 Mathri.Exp10m1.F32.P4.Cert.ok1

end Mathri.Exp10m1.F32.P4.Gen
