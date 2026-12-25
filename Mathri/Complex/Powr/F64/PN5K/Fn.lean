/-
`mathri_cpowr_pn5k`: the program of `Mathri.Complex.Pow.F64.Core`, on `mathri_clog_pe3` and `mathri_cexp_pe3`.
-/
module

public import Mathri.Complex.Powr.Promise
public import Mathri.Complex.Pow.F64.Fn
public import Mathri.Complex.Log.F64.PE3.Fn
public import Mathri.Complex.Exp.F64.PE3.Fn

@[expose] public section

namespace Mathri.Complex.Powr.F64.PN5K

/-- `z^w` within `32·(1 + κ)` ulp of the modulus, from the certified `log_cr`, `log1p_cr`,
`atan2_cr`, `exp_cr`, `sin_cr` and `cos_cr`. -/
def impl (l : _root_.Mathri.Log.CertifiedLogCR) (l1 : _root_.Mathri.Log1p.CertifiedLog1pCR)
    (a : _root_.Mathri.Atan2.CertifiedAtan2CR) (e : _root_.Mathri.Exp.CertifiedExpCR)
    (s : _root_.Mathri.Sin.CertifiedSin64CR) (c : _root_.Mathri.Cos.CertifiedCos64CR) :
    CImpl cpowr where
  fn := Pow.F64.coreFn "mathri_cpowr_pn5k" false true "mathri_cpowr_special" (Log.clogPE3 l l1 a).fn
    (Exp.F64.PE3.impl e s c).fn
  p := 5
  theorem_ := "Mathri.Complex.Powr.F64.PN5K.impl"
  sound := Pow.F64.core_spec _ _ _ (Log.clogPE3 l l1 a).sound
    (Exp.F64.PE3.impl e s c).sound

end Mathri.Complex.Powr.F64.PN5K
