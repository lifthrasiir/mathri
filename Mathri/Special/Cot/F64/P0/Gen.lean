/-
`mathri_cot_p0` (docs/cot.md): the binary64 `cot` within one ulp at every input, with no axiom
(`Mathri.Special.Cot.F64.P0.Spec`): the reductions and the pair kernel without FMA of `mathri_tan_p0`, divided
as double-doubles. It has no FMA and serves both ladders.
-/
module

public import Mathri.Special.Cot.F64.P0.Spec

@[expose] public section

namespace Mathri.Special.Cot.F64.P0.Gen

open Mathri.Special.Cot

/-- The certified function. -/
def certified : Mathri.Special.Cot.CertifiedPole Real.cot where
  fn := fn64 .cot "cot_nf_kernel" "mathri_cot_p0"
  p := 0
  theorem_ := "Mathri.Special.Cot.F64.P0.Gen.certified"
  sound := (funext fun x => (Real.cot_eq_cos_div_sin x).symm : Kind.cot.F = Real.cot) ▸ fn64_pole rfl _ _

end Mathri.Special.Cot.F64.P0.Gen
