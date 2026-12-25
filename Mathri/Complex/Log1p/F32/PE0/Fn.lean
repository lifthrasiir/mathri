/-
`mathri_clog1pf_pe0`: the program of `Mathri.Complex.Log.F32.Fn` on the correctly rounded binary64
`log`, `log1p` and `atan2`.
-/
module

public import Mathri.Complex.Log1p.Promise
public import Mathri.Complex.Log.F32.Fn
public import Mathri.Complex.Log.F32.Base
public import Mathri.Complex.Log.F32.Spec

@[expose] public section

namespace Mathri.Complex.Log1p

/-- `log(1 + z)` within 1 ulp in each part, from the certified
`log_cr`, `log1p_cr` and `atan2_cr`. -/
def clog1pfPE0 (l : _root_.Mathri.Log.CertifiedLogCR) (l1 : _root_.Mathri.Log1p.CertifiedLog1pCR)
    (a : _root_.Mathri.Atan2.CertifiedAtan2CR) : CImpl clog1pf where
  fn := Log.clogFn "mathri_clog1pf_pe0" true none l.fn l1.fn a.fn
  p := 0
  theorem_ := "Mathri.Complex.Log1p.clog1pfPE0"
  sound := Log.clogFn_spec _ _ Log.scale1 (Log.logs1 l.sound l1.sound) a.sound

end Mathri.Complex.Log1p
