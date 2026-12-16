/-
`mathri_logf_p1`, the binary32 `log` within 2 ulp with no axiom (`Mathri.Log.lq32Fn_log`): the fast
path of `Mathri.Log2.F32.P1.Fn` in base `e` on positive normal inputs, with the data `PE` checked in
`Mathri.Log2.F32.P1.Data`, and `mathri_logf_p0` elsewhere. Without FMA, `p1NoFma`
(`Mathri.Log.lqn32Fn_log`): the program of `Mathri.Log2.F32.P1.NoFma.Fn` with the data `NE` of
`Mathri.Log2.F32.P1.NoFma.Data`, and the FMA-free `mathri_logf_p0` elsewhere.
-/
module

public import Mathri.Log.F32.P1.Spec
public import Mathri.Log2.F32.P1.Data
public import Mathri.Log.F32.Inst
public import Mathri.Log.F32.P1.NoFma
public import Mathri.Log2.F32.P1.NoFma.Data
public import Mathri.Log.F32.P0.Gen

@[expose] public section

namespace Mathri.Log.F32.P1.Gen

open Mathri.Log Mathri.Log2

/-- Within 2 ulp. -/
def p1 : CertifiedLogf where
  fn := lq32Fn Log2.F32.P1.Data.PE Log.F32.Inst.p0.fn.body "mathri_logf_p1"
  p := 1
  theorem_ := "Mathri.Log.F32.P1.Gen.p1"
  sound := lq32Fn_log Log2.F32.P1.Data.instE Log.F32.Inst.p0.sound _

/-- Within 2 ulp, without FMA: `c` from a table. -/
def p1NoFma : CertifiedLogf where
  fn := lqn32Fn Log2.F32.P1.NoFma.Data.NE true Log.F32.P0.Gen.noFma.fn.body "mathri_logf_p1"
  p := 1
  theorem_ := "Mathri.Log.F32.P1.Gen.p1NoFma"
  sound := lqn32Fn_log Log2.F32.P1.NoFma.Data.instNE true Log.F32.P0.Gen.noFma.sound _

/-- Within 2 ulp, without FMA, for the SPMD versions: `c` by a select, where a gather would cost
more. -/
def p1NoFmaSpmd : CertifiedLogf where
  fn := lqn32Fn Log2.F32.P1.NoFma.Data.NE false Log.F32.P0.Gen.noFma.fn.body "mathri_logf_p1"
  p := 1
  theorem_ := "Mathri.Log.F32.P1.Gen.p1NoFmaSpmd"
  sound := lqn32Fn_log Log2.F32.P1.NoFma.Data.instNE false Log.F32.P0.Gen.noFma.sound _

end Mathri.Log.F32.P1.Gen
