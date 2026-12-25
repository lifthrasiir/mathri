/-
`mathri_csc_p0` (docs/csc.md): the binary64 `csc` within one ulp at every input, with no axiom
(`Mathri.Special.Cot.F64.P0.Spec`): the reductions and the pair kernel without FMA of `mathri_tan_p0`, divided
as double-doubles. It has no FMA and serves both ladders.
-/
module

public import Mathri.Special.Cot.F64.P0.Spec
public import Mathri.Special.Csc.Spec

@[expose] public section

namespace Mathri.Special.Csc.F64.P0.Gen

open Mathri.Special.Cot

/-- The certified function. -/
def certified : Mathri.Special.Cot.CertifiedPole Mathri.Special.Csc.cscR where
  fn := fn64 .csc "csc_nf_kernel" "mathri_csc_p0"
  p := 0
  theorem_ := "Mathri.Special.Csc.F64.P0.Gen.certified"
  sound := fn64_pole (k := .csc) rfl _ _

end Mathri.Special.Csc.F64.P0.Gen
