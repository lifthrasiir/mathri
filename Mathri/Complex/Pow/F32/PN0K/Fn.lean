/-
`mathri_cpowf_pn0k`: `mathri_cpow_pn5k`, rounded.
-/
module

public import Mathri.Complex.Pow.F32.Core
public import Mathri.Complex.Pow.F64.PN5K.Fn

@[expose] public section

namespace Mathri.Complex.Pow.F32.PN0K

/-- `z^w` within `1 + κ·2^-20` ulp of the modulus, from the certified `log_cr`, `log1p_cr`,
`atan2_cr`, `exp_cr`, `sin_cr` and `cos_cr`. -/
def impl (l : _root_.Mathri.Log.CertifiedLogCR) (l1 : _root_.Mathri.Log1p.CertifiedLog1pCR)
    (a : _root_.Mathri.Atan2.CertifiedAtan2CR) (e : _root_.Mathri.Exp.CertifiedExpCR)
    (s : _root_.Mathri.Sin.CertifiedSin64CR) (c : _root_.Mathri.Cos.CertifiedCos64CR) :
    CImpl cpowf where
  fn := Pow.F32.powFn32 "mathri_cpowf_pn0k" (F64.PN5K.impl l l1 a e s c).fn
  p := 0
  theorem_ := "Mathri.Complex.Pow.F32.PN0K.impl"
  sound := Pow.F32.powFn32_spec _ (F64.PN5K.impl l l1 a e s c).sound

end Mathri.Complex.Pow.F32.PN0K
