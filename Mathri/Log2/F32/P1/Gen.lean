/-
`mathri_log2f_p1`, the binary32 `log2` within 2 ulp with no axiom (`Mathri.Log2.lq32Fn_log2`): the
fast path of `Mathri.Log2.F32.P1.Fn` on positive normal inputs, with the data `P2` checked in
`Mathri.Log2.F32.P1.Data`, and `mathri_log2f_p0` elsewhere. Without FMA, `p1NoFma`
(`Mathri.Log2.lqn32Fn_log2`): the program of `Mathri.Log2.F32.P1.NoFma.Fn` with the data `N2` of
`Mathri.Log2.F32.P1.NoFma.Data`, and the FMA-free `mathri_log2f_p0` elsewhere.
-/
module

public import Mathri.Log2.F32.P1.Spec
public import Mathri.Log2.F32.P1.Data
public import Mathri.Log2.F32.Inst
public import Mathri.Log2.F32.P1.NoFma
public import Mathri.Log2.F32.P1.NoFma.Data
public import Mathri.Log2.F32.P0.Gen

@[expose] public section

namespace Mathri.Log2.F32.P1.Gen

open Mathri.Log2

/-- Within 2 ulp. -/
def p1 : CertifiedLog2f where
  fn := lq32Fn P1.Data.P2 F32.Inst.p0.fn.body "mathri_log2f_p1"
  p := 1
  theorem_ := "Mathri.Log2.F32.P1.Gen.p1"
  sound := lq32Fn_log2 P1.Data.inst2 F32.Inst.p0.sound _

/-- Within 2 ulp, without FMA: `c` from a table. -/
def p1NoFma : CertifiedLog2f where
  fn := lqn32Fn P1.NoFma.Data.N2 true P0.Gen.noFma.fn.body "mathri_log2f_p1"
  p := 1
  theorem_ := "Mathri.Log2.F32.P1.Gen.p1NoFma"
  sound := lqn32Fn_log2 P1.NoFma.Data.instN2 true P0.Gen.noFma.sound _

/-- Within 2 ulp, without FMA, for the SPMD versions: `c` by a select, where a gather would cost
more. -/
def p1NoFmaSpmd : CertifiedLog2f where
  fn := lqn32Fn P1.NoFma.Data.N2 false P0.Gen.noFma.fn.body "mathri_log2f_p1"
  p := 1
  theorem_ := "Mathri.Log2.F32.P1.Gen.p1NoFmaSpmd"
  sound := lqn32Fn_log2 P1.NoFma.Data.instN2 false P0.Gen.noFma.sound _

end Mathri.Log2.F32.P1.Gen
