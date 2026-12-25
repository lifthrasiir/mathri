/-
`mathri_log10_p2`: the binary64 `log10` within `2^2` ulp, one pass on 512 intervals with a polynomial of
degree 5 (`Mathri.Log.lnFn`), with `Mathri.Log10.F64.Inst.p0` as the slow path. It needs FMA. No axiom.
-/
module

public import Mathri.Log10.F64.P2.Data
public import Mathri.Log10.F64.Inst

@[expose] public section

namespace Mathri.Log10.F64.P2.Gen

open Mathri.Log Mathri.Log10

/-- Within `2^2` ulp. -/
def certified : CertifiedLog10 where
  fn := lnFn Data.P Data.Q F64.Inst.p0.fn "mathri_log10_p2"
  p := 2
  theorem_ := "Mathri.Log10.F64.P2.Gen.certified"
  sound := lnFn_spec Data.inst Data.one F64.Inst.p0.sound _

end Mathri.Log10.F64.P2.Gen
