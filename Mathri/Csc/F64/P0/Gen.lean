/-
`mathri_csc_p0` (docs/csc.md): the binary64 `csc` within one ulp at every input, with no axiom
(`Mathri.Cot.F64.P0.Spec`): the reductions and the pair kernel without FMA of `mathri_tan_p0`, divided
as double-doubles. It has no FMA and serves both ladders.
-/
module

public import Mathri.Cot.F64.P0.Spec
public import Mathri.Csc.Spec

@[expose] public section

namespace Mathri.Csc.F64.P0.Gen

open Mathri.Cot

/-- The certified function. -/
def certified : Mathri.Cot.CertifiedPole Mathri.Csc.cscR where
  fn := fn64 .csc "csc_nf_kernel" "mathri_csc_p0"
  p := 0
  theorem_ := "Mathri.Csc.F64.P0.Gen.certified"
  sound := fn64_pole (k := .csc) rfl _ _

end Mathri.Csc.F64.P0.Gen
