/-
`mathri_cpown_pn5k`: the program of `Mathri.Complex.Pow.F64.Core` on `n` rounded to binary64, on
`mathri_clog_pe3` and `mathri_cexp_pe3`.
-/
module

public import Mathri.Complex.Pown.Promise
public import Mathri.Complex.Pown.F64.Core
public import Mathri.Complex.Log.F64.PE3.Fn
public import Mathri.Complex.Exp.F64.PE3.Fn

@[expose] public section

namespace Mathri.Complex.Pown.F64.PN5K

/-- `z^n` within `32·(1 + κ)` ulp of the modulus, from the certified `log_cr`, `log1p_cr`,
`atan2_cr`, `exp_cr`, `sin_cr` and `cos_cr`. -/
def impl (l : _root_.Mathri.Log.CertifiedLogCR) (l1 : _root_.Mathri.Log1p.CertifiedLog1pCR)
    (a : _root_.Mathri.Atan2.CertifiedAtan2CR) (e : _root_.Mathri.Exp.CertifiedExpCR)
    (s : _root_.Mathri.Sin.CertifiedSin64CR) (c : _root_.Mathri.Cos.CertifiedCos64CR) :
    CImpl cpown where
  fn := Pown.F64.pownFn "mathri_cpown_pn5k" false (Pow.F64.coreFn "mathri_cpow_pn5k" false false
    "mathri_cpow_special" (Log.clogPE3 l l1 a).fn
    (Exp.F64.PE3.impl e s c).fn)
  p := 5
  theorem_ := "Mathri.Complex.Pown.F64.PN5K.impl"
  sound := Pown.F64.pown_spec _ _ _ (Log.clogPE3 l l1 a).sound
    (Exp.F64.PE3.impl e s c).sound

end Mathri.Complex.Pown.F64.PN5K
