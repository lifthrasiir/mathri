/-
`mathri_exp10_p49`: within 2^49 ulp with no axiom, by Schraudolph's trick
(`Mathri.Exp10.F64.P49.Fn`) below `304` in magnitude, `mathri_exp10_p0` elsewhere. The program has
no FMA; `p49NoFma` has the FMA-free `p0` as its slow path.
-/
module

public import Mathri.Exp10.F64.P0.Gen
public import Mathri.Exp10.F64.P49.Spec

@[expose] public section

namespace Mathri.Exp10.F64.P49.Gen

open Mathri.Exp10 Mathri.Exp2

/-- Within 2^49 ulp, below `304` in magnitude by Schraudolph's trick. -/
def p49 : CertifiedExp10 where
  fn := e10sFn Mathri.Exp10.F64.P0.Gen.certified.fn wSchAT "mathri_exp10_p49"
  p := 49
  theorem_ := "Mathri.Exp10.F64.P49.Gen.p49"
  sound := e10sFn_spec Mathri.Exp10.F64.P0.Gen.certified.sound _

/-- Within 2^49 ulp without FMA: the same fast path, and the FMA-free `p0` on the other inputs. -/
def p49NoFma : CertifiedExp10 where
  fn := e10sFn Mathri.Exp10.F64.P0.Gen.noFma.fn wSchAT "mathri_exp10_p49"
  p := 49
  theorem_ := "Mathri.Exp10.F64.P49.Gen.p49NoFma"
  sound := e10sFn_spec Mathri.Exp10.F64.P0.Gen.noFma.sound _

end Mathri.Exp10.F64.P49.Gen
