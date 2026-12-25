/-
`mathri_clog10_pe3`: the program of `Mathri.Complex.Log.F64.Fn` on the correctly rounded binary64
`log10`, `log10p1` and `atan2`.
-/
module

public import Mathri.Complex.Log10.Promise
public import Mathri.Complex.Log.F64.Fn
public import Mathri.Complex.Log.F64.Base
public import Mathri.Complex.Log.F64.Spec

@[expose] public section

namespace Mathri.Complex.Log10

/-- `log(z)/log(10)` within 8 ulp in each part, from the certified
`log10_cr`, `log10p1_cr` and `atan2_cr`. -/
def clog10PE3 (l : _root_.Mathri.Log10.CertifiedLog10CR) (l1 : _root_.Mathri.Log10p1.CertifiedLog10p1CR)
    (a : _root_.Mathri.Atan2.CertifiedAtan2CR) : CImpl clog10 where
  fn := Log.clogFn64 "mathri_clog10_pe3" false (some Log.wInvLn10) Log.wShift10 l.fn l1.fn a.fn
  p := 3
  theorem_ := "Mathri.Complex.Log10.clog10PE3"
  sound := Log.clogFn64_spec _ _ Log.scale64_10 (Log.logs10 l.sound l1.sound) a.sound

end Mathri.Complex.Log10
