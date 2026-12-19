/-
`mathri_expm1_p9`: within 2^9 ulp in round-to-nearest with no axiom, `mathri_expm1_p0` below
`17·2^-11` in magnitude and `mathri_exp_p1(x) - 1` elsewhere (`Mathri.Expm1.em1PnFn_spec`), with
FMA and without (the FMA-free programs of both).
-/
module

public import Mathri.Expm1.F64.PnFn
public import Mathri.Expm1.F64.P0.Gen
public import Mathri.Exp.F64.Inst

@[expose] public section

namespace Mathri.Expm1.F64.P9.Gen

open Mathri.Expm1

/-- `mathri_expm1_p9`: within 2^9 ulp. -/
def certified : CertifiedExpm1 where
  fn := em1PnFn Mathri.Expm1.F64.P0.Gen.certified.fn.body Mathri.Exp.F64.Inst.p1.fn.body
    "mathri_expm1_p9"
  p := 9
  theorem_ := "Mathri.Expm1.F64.P9.Gen.certified"
  sound := em1PnFn_spec (p := 1) (by norm_num) Mathri.Expm1.F64.P0.Gen.certified.sound
    Mathri.Exp.F64.Inst.p1.sound (by norm_num) (by norm_num) _

/-- `mathri_expm1_p9` without FMA: within 2^9 ulp. -/
def noFma : CertifiedExpm1 where
  fn := em1PnFn Mathri.Expm1.F64.P0.Gen.noFma.fn.body Mathri.Exp.F64.Inst.p1NoFma.fn.body
    "mathri_expm1_p9"
  p := 9
  theorem_ := "Mathri.Expm1.F64.P9.Gen.noFma"
  sound := em1PnFn_spec (p := 1) (by norm_num) Mathri.Expm1.F64.P0.Gen.noFma.sound
    Mathri.Exp.F64.Inst.p1NoFma.sound (by norm_num) (by norm_num) _

end Mathri.Expm1.F64.P9.Gen
