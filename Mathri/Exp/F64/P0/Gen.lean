/-
`mathri_exp_p0`: the faithful binary64 `exp` on the kernel of `mathri_exp_cr`'s first stage
(`Mathri.Exp.quickEP0Fn`), with `Mathri.Exp.F64.Inst.p0` as the slow path. No axiom.
-/
module

public import Mathri.Exp.F64.Inst
public import Mathri.Exp.F64.P0.Fn
public import Mathri.Exp2.F64.CR.QuickData

@[expose] public section

namespace Mathri.Exp.F64.P0.Gen

open Mathri.Exp Mathri.Exp2.F64.CR

def certified : CertifiedExp where
  fn := quickEP0Fn QuickData.T512 Inst.p0.fn "exp_p0_full" "mathri_exp_p0"
  p := 0
  theorem_ := "Mathri.Exp.F64.P0.Gen.certified"
  sound := quickEP0Fn_spec QuickData.tabOK Inst.p0.sound _ _

end Mathri.Exp.F64.P0.Gen
