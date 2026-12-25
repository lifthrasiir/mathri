/-
`mathri_log10_p3` without FMA: the binary64 `log10` within `2^3` ulp, one pass on 512 intervals with a
polynomial of degree 5 (`Mathri.Log.lnFnN`), with `Mathri.Log10.F64.Inst.p0NoFma` as the slow path. No axiom.
-/
module

public import Mathri.Log10.F64.NoFma.PnData
public import Mathri.Log10.F64.Inst

@[expose] public section

namespace Mathri.Log10.F64.P3.GenNoFma

open Mathri.Log Mathri.Log10

/-- Within `2^3` ulp. -/
def certified : CertifiedLog10 where
  fn := lnFnN NoFma.PnData.P NoFma.PnTab.C NoFma.PnData.Q3 F64.Inst.p0NoFma.fn "mathri_log10_p3"
  p := 3
  theorem_ := "Mathri.Log10.F64.P3.GenNoFma.certified"
  sound := lnFnN_spec NoFma.PnData.inst3 NoFma.PnData.one3 F64.Inst.p0NoFma.sound _

end Mathri.Log10.F64.P3.GenNoFma
