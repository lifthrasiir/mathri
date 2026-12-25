/-
`mathri_logaddexpf_p0`: `logaddexpf` within one ulp, under `Mathri.TMD.logaddexpf_zero`
(`Mathri.Special.Logaddexp.F32.la2Fn_spec`), around the bodies of `mathri_exp_p1` and `mathri_log1p_p0`
(`certified`) or of their FMA-free variants (`noFma`). Where the result cancels, both run `near`, on the
FMA-free double-double kernel of the binary64 `exp2`.
-/
module

public import Mathri.Special.Logaddexp.F32.P0.Spec
public import Mathri.Exp.F64.Inst
public import Mathri.Exp2.F64.Inst
public import Mathri.Log1p.F64.P0.Inst
public import Mathri.Log2.F64.Dd.Cert

@[expose] public section

namespace Mathri.Special.Logaddexp.F32.P0.Gen

open Mathri.Special.Logaddexp Mathri.Special.Logaddexp.F32

/-- With FMA. -/
def certified : CertifiedLogaddexpf where
  fn := la2Fn "" Exp.F64.Inst.p1.fn Log1p.F64.P0.Inst.log1p_p0.fn Exp2.F64.Data.W Log2.F64.Dd.Data.Q
    "mathri_logaddexpf_p0"
  p := 0
  theorem_ := "Mathri.Special.Logaddexp.F32.P0.Gen.certified"
  sound := la2Fn_spec _ _ _ Exp.F64.Inst.p1.sound Log1p.F64.P0.Inst.log1p_p0.sound Exp2.F64.Inst.inst
    Log2.ddQ_ok _

/-- Without FMA. -/
def noFma : CertifiedLogaddexpf where
  fn := la2Fn "_nofma" Exp.F64.Inst.p1NoFma.fn Log1p.F64.P0.Inst.log1p_p0NoFma.fn Exp2.F64.Data.W
    Log2.F64.Dd.Data.Q "mathri_logaddexpf_p0"
  p := 0
  theorem_ := "Mathri.Special.Logaddexp.F32.P0.Gen.noFma"
  sound := la2Fn_spec _ _ _ Exp.F64.Inst.p1NoFma.sound Log1p.F64.P0.Inst.log1p_p0NoFma.sound
    Exp2.F64.Inst.inst Log2.ddQ_ok _

end Mathri.Special.Logaddexp.F32.P0.Gen
