/-
`mathri_exp_p49`: within 2^49 ulp with no axiom, by Schraudolph's trick (`Mathri.Exp.F64.P49.Fn`)
below `700` in magnitude, `mathri_exp_p0` elsewhere. The fast path has no FMA; `p49NoFma` has the FMA-free `p0` as its slow path.
-/
module

public import Mathri.Exp.F64.Inst
public import Mathri.Exp.F64.P49.Spec

@[expose] public section

namespace Mathri.Exp.F64.P49.Gen

open Mathri.Exp Mathri.Exp2

/-- Within 2^49 ulp, below `700` in magnitude by Schraudolph's trick. -/
def p49 : CertifiedExp where
  fn := ef64sFn Mathri.Exp.F64.Inst.p0.fn wSchAE "mathri_exp_p49"
  p := 49
  theorem_ := "Mathri.Exp.F64.P49.Gen.p49"
  sound := ef64sFn_spec Mathri.Exp.F64.Inst.p0.sound _

/-- Within 2^49 ulp without FMA: the same fast path, and the FMA-free `p0` on the other inputs. -/
def p49NoFma : CertifiedExp where
  fn := ef64sFn Mathri.Exp.F64.Inst.p0NoFma.fn wSchAE "mathri_exp_p49"
  p := 49
  theorem_ := "Mathri.Exp.F64.P49.Gen.p49NoFma"
  sound := ef64sFn_spec Mathri.Exp.F64.Inst.p0NoFma.sound _

end Mathri.Exp.F64.P49.Gen
