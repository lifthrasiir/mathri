/-
`mathri_entrf_p0`: `entrf` within one ulp, with no axiom: `-(x·log(x))` in
binary64, around the body of `mathri_log_p0` (`certified`) or of its FMA-free variant (`noFma`).
-/
module

public import Mathri.Special.Entr.F32.P0.Spec
public import Mathri.Log.F64.Inst

@[expose] public section

namespace Mathri.Special.Entr.F32.P0.Gen

open Mathri.Special.Entr Mathri.Special.Entr.F32

/-- With FMA. -/
def certified : CertifiedEntrf where
  fn := entrFn "" Log.F64.Inst.p0.fn "mathri_entrf_p0"
  p := 0
  theorem_ := "Mathri.Special.Entr.F32.P0.Gen.certified"
  sound := entr_spec _ Log.F64.Inst.p0.sound _

/-- Without FMA. -/
def noFma : CertifiedEntrf where
  fn := entrFn "_nofma" Log.F64.Inst.p0NoFma.fn "mathri_entrf_p0"
  p := 0
  theorem_ := "Mathri.Special.Entr.F32.P0.Gen.noFma"
  sound := entr_spec _ Log.F64.Inst.p0NoFma.sound _

end Mathri.Special.Entr.F32.P0.Gen
