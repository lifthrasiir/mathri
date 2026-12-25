/-
`mathri_clog10p1_pe3`: the program of `Mathri.Complex.Log.F64.Fn` on the correctly rounded binary64
`log10`, `log10p1` and `atan2`.
-/
module

public import Mathri.Complex.Log10p1.Promise
public import Mathri.Complex.Log.F64.Fn
public import Mathri.Complex.Log.F64.Base
public import Mathri.Complex.Log.F64.Spec

@[expose] public section

namespace Mathri.Complex.Log10p1

/-- `log(1 + z)/log(10)` within 8 ulp in each part, from the certified
`log10_cr`, `log10p1_cr` and `atan2_cr`. -/
def clog10p1PE3 (l : _root_.Mathri.Log10.CertifiedLog10CR) (l1 : _root_.Mathri.Log10p1.CertifiedLog10p1CR)
    (a : _root_.Mathri.Atan2.CertifiedAtan2CR) : CImpl clog10p1 where
  fn := Log.clogFn64 "mathri_clog10p1_pe3" true (some Log.wInvLn10) Log.wShift10 l.fn l1.fn a.fn
  p := 3
  theorem_ := "Mathri.Complex.Log10p1.clog10p1PE3"
  sound := Log.clogFn64_spec _ _ Log.scale64_10 (Log.logs10 l.sound l1.sound) a.sound

end Mathri.Complex.Log10p1
