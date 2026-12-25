/-
`mathri_clog1p_pe3`: the program of `Mathri.Complex.Log.F64.Fn` on the correctly rounded binary64
`log`, `log1p` and `atan2`.
-/
module

public import Mathri.Complex.Log1p.Promise
public import Mathri.Complex.Log.F64.Fn
public import Mathri.Complex.Log.F64.Base
public import Mathri.Complex.Log.F64.Spec

@[expose] public section

namespace Mathri.Complex.Log1p

/-- `log(1 + z)` within 8 ulp in each part, from the certified
`log_cr`, `log1p_cr` and `atan2_cr`. -/
def clog1pPE3 (l : _root_.Mathri.Log.CertifiedLogCR) (l1 : _root_.Mathri.Log1p.CertifiedLog1pCR)
    (a : _root_.Mathri.Atan2.CertifiedAtan2CR) : CImpl clog1p where
  fn := Log.clogFn64 "mathri_clog1p_pe3" true none Log.wShift1 l.fn l1.fn a.fn
  p := 3
  theorem_ := "Mathri.Complex.Log1p.clog1pPE3"
  sound := Log.clogFn64_spec _ _ Log.scale64_1 (Log.logs1 l.sound l1.sound) a.sound

end Mathri.Complex.Log1p
