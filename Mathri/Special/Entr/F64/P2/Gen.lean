/-
`mathri_entr_p2`: the binary64 `entr` within 4 ulp, with no axiom (`Mathri.Special.Entr.F64.entr_spec`), around the
body of `mathri_log_p0` (`certified`) or of its FMA-free variant (`noFma`).
-/
module

public import Mathri.Special.Entr.F64.P2.Spec
public import Mathri.Log.F64.Inst

@[expose] public section

namespace Mathri.Special.Entr.F64.P2.Gen

open Mathri.Special.Entr Mathri.Special.Entr.F64

/-- With FMA. -/
def certified : CertifiedEntr where
  fn := entrFn "" (Xlogy.F64.lnIR "entr_log_p0" Log.F64.Inst.p0.fn.body) "mathri_entr_p2"
  p := 2
  theorem_ := "Mathri.Special.Entr.F64.P2.Gen.certified"
  sound := entr_spec _ _ Log.F64.Inst.p0.sound _

/-- Without FMA. -/
def noFma : CertifiedEntr where
  fn := entrFn "_nofma" (Xlogy.F64.lnIR "entr_log_p0_nofma" Log.F64.Inst.p0NoFma.fn.body) "mathri_entr_p2"
  p := 2
  theorem_ := "Mathri.Special.Entr.F64.P2.Gen.noFma"
  sound := entr_spec _ _ Log.F64.Inst.p0NoFma.sound _

end Mathri.Special.Entr.F64.P2.Gen
