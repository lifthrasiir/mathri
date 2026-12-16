/-
`mathri_log2_p3`, the binary64 `log2` within 2^3 ulp with no axiom (`Mathri.Log2.lr64Fn_log2`):
the fast path of `Mathri.Log2.F64.PnFn` on positive normal inputs, with the data `P2` checked in
`Mathri.Log2.F64.P3.Data`, and `mathri_log2_p0` elsewhere. It needs FMA. Without FMA, `p3NoFma`
(`Mathri.Log2.lr3nFn_log2`): the same data, `z·R` and `w·C0` split into exact products, and the
FMA-free `p0` elsewhere.
-/
module

public import Mathri.Log2.F64.PnSpec
public import Mathri.Log2.F64.P3.Data
public import Mathri.Log2.F64.Inst
public import Mathri.Log2.F64.P3.NoFma
public import Mathri.Log2.F64.P3.NoFma.Kernel

@[expose] public section

namespace Mathri.Log2.F64.P3.Gen

open Mathri.Log2 Mathri.Log2.F64

/-- Within 2^3 ulp. -/
def p3 : CertifiedLog2 where
  fn := lr64Fn P3.Data.P2 P3.Data.Q2 (l64pFn Data.W "mathri_log2_p0").body "mathri_log2_p3"
  p := 3
  theorem_ := "Mathri.Log2.F64.P3.Gen.p3"
  sound := lr64Fn_log2 P3.Data.inst2 (l64pFn_faithful Inst.inst Inst.pinst _) _

/-- Within 2^3 ulp, without FMA. -/
def p3NoFma : CertifiedLog2 where
  fn := lr3nFn P3.Data.P2 (lrq5n _ _ _ _ _ _ _ _ _ _ P3.Data.ok2) Inst.p0NoFma.fn.body "mathri_log2_p3"
  p := 3
  theorem_ := "Mathri.Log2.F64.P3.Gen.p3NoFma"
  sound := lr3nFn_log2 (f0 := Inst.p0NoFma.fn)
    (P3.Data.inst2.ofQc (lrq5n _ _ _ _ _ _ _ _ _ _ P3.Data.ok2) rfl) rfl (by norm_num)
    (by norm_num [baseLUp]) Inst.p0NoFma.sound _

end Mathri.Log2.F64.P3.Gen
