/-
`mathri_exp10_p0`: the binary64 `exp10`, faithful in round-to-nearest with no axiom, on the
instance `Mathri.Exp10.F64.Inst`: with FMA (`Mathri.Exp10.e10Fn64_spec`) and without
(`Mathri.Exp10.e10nFn64_spec`), each proved on its own.
-/
module

public import Mathri.Exp10.F64.Inst
public import Mathri.Exp10.Spec
public import Mathri.Exp10.F64.Spec
public import Mathri.Exp10.F64.NoFma

@[expose] public section

namespace Mathri.Exp10.F64.P0.Gen

open Mathri.Exp10

/-- `mathri_exp10_p0`: faithful. -/
def certified : CertifiedExp10 where
  fn := e10Fn64 Mathri.Exp10.F64.Inst.E "mathri_exp10_p0"
  p := 0
  theorem_ := "Mathri.Exp10.F64.P0.Gen.certified"
  sound := e10Fn64_spec Mathri.Exp10.F64.Inst.inst _

/-- `mathri_exp10_p0` without FMA: faithful. -/
def noFma : CertifiedExp10 where
  fn := e10nFn64 Mathri.Exp10.F64.Inst.En "mathri_exp10_p0"
  p := 0
  theorem_ := "Mathri.Exp10.F64.P0.Gen.noFma"
  sound := e10nFn64_spec Mathri.Exp10.F64.Inst.inst Mathri.Exp10.F64.Inst.instN _

end Mathri.Exp10.F64.P0.Gen
