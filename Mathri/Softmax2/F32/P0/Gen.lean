/-
`mathri_softmax2f_p0`: `softmax2f` within one ulp, with no axiom (`Mathri.Softmax2.F32.sm2Fn_spec`),
around the body of `mathri_exp_p1` (`certified`) or of its FMA-free variant (`noFma`).
-/
module

public import Mathri.Softmax2.F32.P0.Spec
public import Mathri.Exp.F64.Inst

@[expose] public section

namespace Mathri.Softmax2.F32.P0.Gen

open Mathri.Softmax2 Mathri.Softmax2.F32

/-- With FMA. -/
def certified : CertifiedSoftmax2f where
  fn := sm2Fn "" Exp.F64.Inst.p1.fn "mathri_softmax2f_p0"
  p := 0
  theorem_ := "Mathri.Softmax2.F32.P0.Gen.certified"
  sound := sm2Fn_spec _ _ Exp.F64.Inst.p1.sound _

/-- Without FMA. -/
def noFma : CertifiedSoftmax2f where
  fn := sm2Fn "_nofma" Exp.F64.Inst.p1NoFma.fn "mathri_softmax2f_p0"
  p := 0
  theorem_ := "Mathri.Softmax2.F32.P0.Gen.noFma"
  sound := sm2Fn_spec _ _ Exp.F64.Inst.p1NoFma.sound _

end Mathri.Softmax2.F32.P0.Gen
