/-
`mathri_log10_p20`: the binary64 `log10` within `2^20` ulp, one pass on 512 intervals with a polynomial of
degree 3 (`Mathri.Log.lnFn`), with `Mathri.Log10.F64.Inst.p0` as the slow path. It needs FMA. No axiom.
-/
module

public import Mathri.Log10.F64.P20.Data
public import Mathri.Log10.F64.Inst

@[expose] public section

namespace Mathri.Log10.F64.P20.Gen

open Mathri.Log Mathri.Log10

/-- Within `2^20` ulp. -/
def certified : CertifiedLog10 where
  fn := lnFn Data.P Data.Q F64.Inst.p0.fn "mathri_log10_p20"
  p := 20
  theorem_ := "Mathri.Log10.F64.P20.Gen.certified"
  sound := lnFn_spec Data.inst Data.one F64.Inst.p0.sound _

end Mathri.Log10.F64.P20.Gen
