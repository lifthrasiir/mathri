/-
`mathri_exp2m1_p10`: within 2^10 ulp in round-to-nearest with no axiom, `mathri_exp2m1_p0` below
`2^-7` in magnitude and `mathri_exp2_p1(x) - 1` elsewhere (`Mathri.Exp2m1.m1DFn_spec`), with FMA
and without (the FMA-free programs of both).
-/
module

public import Mathri.Exp2m1.F64.PnFn
public import Mathri.Exp2m1.F64.P0.Gen

@[expose] public section

namespace Mathri.Exp2m1.F64.P10.Gen

open Mathri.Exp2m1

/-- `mathri_exp2m1_p10`: within 2^10 ulp. -/
def certified : CertifiedExp2m1 where
  fn := m1DFn Mathri.Exp2m1.F64.P0.Gen.certified.fn.body Mathri.Exp2.F64.Inst.p1.fn.body
    "mathri_exp2m1_p10"
  p := 10
  theorem_ := "Mathri.Exp2m1.F64.P10.Gen.certified"
  sound := m1DFn_spec (p := 1) (by norm_num) Mathri.Exp2m1.F64.P0.Gen.certified.sound
    Mathri.Exp2.F64.Inst.p1.sound (by norm_num) (by norm_num) _

/-- `mathri_exp2m1_p10` without FMA: within 2^10 ulp. -/
def noFma : CertifiedExp2m1 where
  fn := m1DFn Mathri.Exp2m1.F64.P0.Gen.fullNoFma.fn.body Mathri.Exp2.F64.Inst.p1NoFma.fn.body
    "mathri_exp2m1_p10"
  p := 10
  theorem_ := "Mathri.Exp2m1.F64.P10.Gen.noFma"
  sound := m1DFn_spec (p := 1) (by norm_num) Mathri.Exp2m1.F64.P0.Gen.fullNoFma.sound
    Mathri.Exp2.F64.Inst.p1NoFma.sound (by norm_num) (by norm_num) _

end Mathri.Exp2m1.F64.P10.Gen
