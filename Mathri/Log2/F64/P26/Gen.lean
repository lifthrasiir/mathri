/-
`mathri_log2_p26`, the binary64 `log2` within 2^26 ulp with no axiom (`Mathri.Log2.lr64Fn_log2`):
the fast path of `Mathri.Log2.F64.PnFn` on positive normal inputs, with the data `P2` checked in
`Mathri.Log2.F64.P26.Data`, and `mathri_log2_p0` elsewhere. It needs FMA. Without FMA, `p26NoFma`
(`Mathri.Log2.lr64nFn_log2`): the same data, every product rounded before its sum, and the FMA-free
`p0` elsewhere.
-/
module

public import Mathri.Log2.F64.PnSpec
public import Mathri.Log2.F64.P26.Data
public import Mathri.Log2.F64.Inst
public import Mathri.Log2.F64.P26.NoFma

@[expose] public section

namespace Mathri.Log2.F64.P26.Gen

open Mathri.Log2 Mathri.Log2.F64

/-- Within 2^26 ulp. -/
def p26 : CertifiedLog2 where
  fn := lr64Fn P26.Data.P2 P26.Data.Q2 (l64pFn Data.W "mathri_log2_p0").body "mathri_log2_p26"
  p := 26
  theorem_ := "Mathri.Log2.F64.P26.Gen.p26"
  sound := lr64Fn_log2 P26.Data.inst2 (l64pFn_faithful Inst.inst Inst.pinst _) _

/-- Within 2^26 ulp, without FMA. -/
def p26NoFma : CertifiedLog2 where
  fn := lr64nFn P26.Data.P2 (lrq2n _ _ _ _ P26.Data.ok2) Inst.p0NoFma.fn.body "mathri_log2_p26"
  p := 26
  theorem_ := "Mathri.Log2.F64.P26.Gen.p26NoFma"
  sound := lr64nFn_log2 (f0 := Inst.p0NoFma.fn) (P26.Data.inst2.ofQc (lrq2n _ _ _ _ P26.Data.ok2) rfl)
    (by norm_num [baseLUp]) Inst.p0NoFma.sound _

end Mathri.Log2.F64.P26.Gen
