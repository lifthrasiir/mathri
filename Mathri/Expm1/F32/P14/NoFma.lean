/-
`mathri_expm1f_p14` without FMA: within 2^14 ulp with no axiom, in binary32 arithmetic on
`0 < |x| < 87` (`Mathri.Expm1.em1pFn`: the reduction `Mathri.Expm1.em1RedN`, the kernel of
`Mathri.Expm1.F32.P14.NoFma.Cert`), `mathri_expm1f_p0` elsewhere.
-/
module

public import Mathri.Expm1.F32.P0.Gen
public import Mathri.Expm1.F32.PnFn
public import Mathri.Expm1.F32.P14.NoFma.Cert

@[expose] public section

namespace Mathri.Expm1.F32.P14.NoFma

open Mathri.Expm1

/-- Within 2^14 ulp without FMA, in binary32 arithmetic on `0 < |x| < 87`. -/
def certified : CertifiedExpm1f where
  fn := em1pFn false em1TNIR em1RNIR (em1KNIR Mathri.Expm1.F32.P14.NoFma.Cert.cw0 Mathri.Expm1.F32.P14.NoFma.Cert.cw) Mathri.Expm1.F32.P0.Gen.noFma.fn.body
    "mathri_expm1f_p14"
  p := 14
  theorem_ := "Mathri.Expm1.F32.P14.NoFma.certified"
  sound := em1pFn_spec em1TNIR_eval em1RNIR_eval (fun r ρ => em1KNIR_eval _ _ r ρ) _ Mathri.Expm1.F32.P0.Gen.noFma.sound
    em1RedN Mathri.Expm1.F32.P14.NoFma.Cert.ker_ok (by norm_num) (by norm_num) (by norm_num) Mathri.Expm1.F32.P14.NoFma.Cert.ε_nonneg
    Mathri.Expm1.F32.P14.NoFma.Cert.ε_le Mathri.Expm1.F32.P14.NoFma.Cert.ok0 Mathri.Expm1.F32.P14.NoFma.Cert.ok1

end Mathri.Expm1.F32.P14.NoFma
