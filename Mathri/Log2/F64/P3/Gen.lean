/-
`mathri_log2_p3`, the binary64 `log2` within 2^3 ulp with no axiom (`Mathri.Log2.lr64Fn_log2`):
the fast path of `Mathri.Log2.F64.PnFn` on positive normal inputs, with the data `P2` checked in
`Mathri.Log2.F64.P3.Data`, and `mathri_log2_p0` elsewhere. It needs FMA.
-/
module

public import Mathri.Log2.F64.PnSpec
public import Mathri.Log2.F64.P3.Data
public import Mathri.Log2.F64.Inst

@[expose] public section

namespace Mathri.Log2.F64.P3.Gen

open Mathri.Log2 Mathri.Log2.F64

/-- Within 2^3 ulp. -/
def p3 : CertifiedLog2 where
  fn := lr64Fn P3.Data.P2 P3.Data.Q2 (l64pFn Data.W "mathri_log2_p0").body "mathri_log2_p3"
  p := 3
  theorem_ := "Mathri.Log2.F64.P3.Gen.p3"
  sound := lr64Fn_log2 P3.Data.inst2 (l64pFn_faithful Inst.inst Inst.pinst _) _

end Mathri.Log2.F64.P3.Gen
