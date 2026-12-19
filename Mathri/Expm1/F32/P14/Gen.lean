/-
`mathri_expm1f_p14` with FMA: within 2^14 ulp with no axiom, in binary32 arithmetic on
`0 < |x| < 87` (`Mathri.Expm1.em1pFn`: the reduction `Mathri.Expm1.em1Red1`, the kernel of
`Mathri.Expm1.F32.P14.Cert`), `mathri_expm1f_p0` elsewhere.
-/
module

public import Mathri.Expm1.F32.P0.Gen
public import Mathri.Expm1.F32.PnFn
public import Mathri.Expm1.F32.P14.Cert

@[expose] public section

namespace Mathri.Expm1.F32.P14.Gen

open Mathri.Expm1

/-- Within 2^14 ulp with FMA, in binary32 arithmetic on `0 < |x| < 87`. -/
def p14 : CertifiedExpm1f where
  fn := em1pFn true em1TFIR em1R1IR (em1KIR Mathri.Expm1.F32.P14.Cert.cw0 Mathri.Expm1.F32.P14.Cert.cw) Mathri.Expm1.F32.P0.Gen.certified.fn.body
    "mathri_expm1f_p14"
  p := 14
  theorem_ := "Mathri.Expm1.F32.P14.Gen.p14"
  sound := em1pFn_spec em1TFIR_eval em1R1IR_eval (fun r ρ => em1KIR_eval _ _ r ρ) _ Mathri.Expm1.F32.P0.Gen.certified.sound
    em1Red1 Mathri.Expm1.F32.P14.Cert.ker_ok (by norm_num) (by norm_num) (by norm_num) Mathri.Expm1.F32.P14.Cert.ε_nonneg
    Mathri.Expm1.F32.P14.Cert.ε_le Mathri.Expm1.F32.P14.Cert.ok0 Mathri.Expm1.F32.P14.Cert.ok1

end Mathri.Expm1.F32.P14.Gen
