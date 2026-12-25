/-
`mathri_log_p20`: the binary64 `log` within `2^20` ulp, one pass on 512 intervals with a polynomial of
degree 3 (`Mathri.Log.lnFn`), with `Mathri.Log.F64.Inst.p0` as the slow path. It needs FMA. No axiom.
-/
module

public import Mathri.Log.F64.P20.Data
public import Mathri.Log.F64.Inst
public import Mathri.Log.F64.NoFma.PnData

@[expose] public section

namespace Mathri.Log.F64.P20.Gen

open Mathri.Log Mathri.Log

/-- Within `2^20` ulp. -/
def certified : CertifiedLog where
  fn := lnFn Data.P Data.Q F64.Inst.p0.fn "mathri_log_p20"
  p := 20
  theorem_ := "Mathri.Log.F64.P20.Gen.certified"
  sound := lnFn_log Data.inst Data.one F64.Inst.p0.sound _

/-- The FMA-free variant (`Mathri.Log.lnFnN`). -/
def noFma : CertifiedLog where
  fn := lnFnN F64.NoFma.PnData.P F64.NoFma.PnTab.C F64.NoFma.PnData.Q20 F64.Inst.p0NoFma.fn "mathri_log_p20"
  p := 20
  theorem_ := "Mathri.Log.F64.P20.Gen.noFma"
  sound := lnFnN_log F64.NoFma.PnData.inst20 F64.NoFma.PnData.one20 F64.Inst.p0NoFma.sound _

end Mathri.Log.F64.P20.Gen
