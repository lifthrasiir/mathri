/-
`mathri_clog10f_pe0`: the program of `Mathri.Complex.Log.F32.Fn` on the correctly rounded binary64
`log10`, `log10p1` and `atan2`.
-/
module

public import Mathri.Complex.Log10.Promise
public import Mathri.Complex.Log.F32.Fn
public import Mathri.Complex.Log.F32.Base
public import Mathri.Complex.Log.F32.Spec

@[expose] public section

namespace Mathri.Complex.Log10

/-- `log(z)/log(10)` within 1 ulp in each part, from the certified
`log10_cr`, `log10p1_cr` and `atan2_cr`. -/
def clog10fPE0 (l : _root_.Mathri.Log10.CertifiedLog10CR) (l1 : _root_.Mathri.Log10p1.CertifiedLog10p1CR)
    (a : _root_.Mathri.Atan2.CertifiedAtan2CR) : CImpl clog10f where
  fn := Log.clogFn "mathri_clog10f_pe0" false (some Log.wInvLn10) l.fn l1.fn a.fn
  p := 0
  theorem_ := "Mathri.Complex.Log10.clog10fPE0"
  sound := Log.clogFn_spec _ _ Log.scale10 (Log.logs10 l.sound l1.sound) a.sound

end Mathri.Complex.Log10
