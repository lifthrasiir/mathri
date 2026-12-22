/-
`mathri_exp2_p49`: within 2^49 ulp with no axiom, by Schraudolph's trick
(`Mathri.Exp2.F64.P49.Fn`) below `1012` in magnitude, `mathri_exp2_p0` elsewhere. The fast path has no
FMA (the product by `2^16` is exact); `p49NoFma` has the FMA-free `p0` as its slow path.
-/
module

public import Mathri.Exp2.F64.Inst
public import Mathri.Exp2.F64.P49.Spec

@[expose] public section

namespace Mathri.Exp2.F64.P49.Gen

open Mathri.Exp2

/-- Within 2^49 ulp, below `1012` in magnitude by Schraudolph's trick. -/
def p49 : CertifiedExp2 where
  fn := e64sFn Mathri.Exp2.F64.Inst.p0.fn wSchA2 "mathri_exp2_p49"
  p := 49
  theorem_ := "Mathri.Exp2.F64.P49.Gen.p49"
  sound := e64sFn_spec Mathri.Exp2.F64.Inst.p0.sound _

/-- Within 2^49 ulp without FMA: the same fast path, and the FMA-free `p0` on the other inputs. -/
def p49NoFma : CertifiedExp2 where
  fn := e64sFn Mathri.Exp2.F64.Inst.p0NoFma.fn wSchA2 "mathri_exp2_p49"
  p := 49
  theorem_ := "Mathri.Exp2.F64.P49.Gen.p49NoFma"
  sound := e64sFn_spec Mathri.Exp2.F64.Inst.p0NoFma.sound _

end Mathri.Exp2.F64.P49.Gen
