/-
`mathri_clog2p1_pe3`: the program of `Mathri.Complex.Log.F64.Fn` on the correctly rounded binary64
`log2`, `log2p1` and `atan2`.
-/
module

public import Mathri.Complex.Log2p1.Promise
public import Mathri.Complex.Log.F64.Fn
public import Mathri.Complex.Log.F64.Base
public import Mathri.Complex.Log.F64.Spec

@[expose] public section

namespace Mathri.Complex.Log2p1

/-- `log(1 + z)/log(2)` within 8 ulp in each part, from the certified
`log2_cr`, `log2p1_cr` and `atan2_cr`. -/
def clog2p1PE3 (l : _root_.Mathri.Log2.CertifiedLog2CR) (l1 : _root_.Mathri.Log2p1.CertifiedLog2p1CR)
    (a : _root_.Mathri.Atan2.CertifiedAtan2CR) : CImpl clog2p1 where
  fn := Log.clogFn64 "mathri_clog2p1_pe3" true (some Log.wInvLn2) Log.wShift2 l.fn l1.fn a.fn
  p := 3
  theorem_ := "Mathri.Complex.Log2p1.clog2p1PE3"
  sound := Log.clogFn64_spec _ _ Log.scale64_2 (Log.logs2 l.sound l1.sound) a.sound

end Mathri.Complex.Log2p1
