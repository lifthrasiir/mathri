/-
`mathri_log2_p1`, the binary64 `log2` within 2 ulp with no axiom (`Mathri.Log2.lq64Fn_log2`): the
fast path of `Mathri.Log2.F64.P1.Fn` on positive normal inputs, with the data `P2` checked in
`Mathri.Log2.F64.P1.Data`, and `mathri_log2_p0` elsewhere. Without FMA, `p1NoFma` (`Mathri.Log2.lq64nFn_log2`): the same data,
the products split, and the shell of `cr` on the other inputs.
-/
module

public import Mathri.Log2.F64.P1.Spec
public import Mathri.Log2.F64.P1.NoFma
public import Mathri.Log2.F64.P1.Data
public import Mathri.Log2.F64.Inst

@[expose] public section

namespace Mathri.Log2.F64.P1.Gen

open Mathri.Log2 Mathri.Log2.F64

/-- Within 2 ulp. -/
def p1 : CertifiedLog2 where
  fn := lq64Fn P1.Data.P2 (l64pFn Data.W "mathri_log2_p0").body "mathri_log2_p1"
  p := 1
  theorem_ := "Mathri.Log2.F64.P1.Gen.p1"
  sound := lq64Fn_log2 P1.Data.inst2 (l64pFn_faithful Inst.inst Inst.pinst _) _

/-- Within 2 ulp, without FMA. -/
def p1NoFma : CertifiedLog2 where
  fn := lq64nFn P1.Data.P2 "mathri_log2_p1"
  p := 1
  theorem_ := "Mathri.Log2.F64.P1.Gen.p1NoFma"
  sound := lq64nFn_log2 P1.Data.inst2 _

end Mathri.Log2.F64.P1.Gen
