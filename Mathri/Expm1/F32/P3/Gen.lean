/-
`mathri_expm1f_p3` with FMA: within 2^3 ulp with no axiom, in binary32 arithmetic on
`0 < |x| < 87` (`Mathri.Expm1.em1pFn`: the reduction `Mathri.Expm1.em1Red2`, the kernel of
`Mathri.Expm1.F32.P3.Cert`), `mathri_expm1f_p0` elsewhere.
-/
module

public import Mathri.Expm1.F32.P0.Gen
public import Mathri.Expm1.F32.PnFn
public import Mathri.Expm1.F32.P3.Cert

@[expose] public section

namespace Mathri.Expm1.F32.P3.Gen

open Mathri.Expm1

/-- Within 2^3 ulp with FMA, in binary32 arithmetic on `0 < |x| < 87`. -/
def p3 : CertifiedExpm1f where
  fn := em1pFn true em1TFIR em1R2IR (em1KIR Mathri.Expm1.F32.P3.Cert.cw0 Mathri.Expm1.F32.P3.Cert.cw) Mathri.Expm1.F32.P0.Gen.certified.fn.body
    "mathri_expm1f_p3"
  p := 3
  theorem_ := "Mathri.Expm1.F32.P3.Gen.p3"
  sound := em1pFn_spec em1TFIR_eval em1R2IR_eval (fun r ρ => em1KIR_eval _ _ r ρ) _ Mathri.Expm1.F32.P0.Gen.certified.sound
    em1Red2 Mathri.Expm1.F32.P3.Cert.ker_ok (by norm_num) (by norm_num) (by norm_num) Mathri.Expm1.F32.P3.Cert.ε_nonneg
    Mathri.Expm1.F32.P3.Cert.ε_le Mathri.Expm1.F32.P3.Cert.ok0 Mathri.Expm1.F32.P3.Cert.ok1

end Mathri.Expm1.F32.P3.Gen
