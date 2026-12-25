/-
`mathri_exp10_p0`: the binary64 `exp10`, faithful in round-to-nearest with no axiom: with FMA the
kernel of `mathri_exp10_cr`'s first stage (`Mathri.Exp10.quick10P0Fn_spec`), with the program over the
whole range (`full`, `Mathri.Exp10.e10Fn64_spec`, on the instance `Mathri.Exp10.F64.Inst`) as the slow
path; without FMA that program's variant (`Mathri.Exp10.e10nFn64_spec`), proved on its own.
-/
module

public import Mathri.Exp10.F64.Inst
public import Mathri.Exp10.Spec
public import Mathri.Exp10.F64.Spec
public import Mathri.Exp10.F64.NoFma
public import Mathri.Exp10.F64.P0.Fn
public import Mathri.Exp2.F64.CR.QuickData

@[expose] public section

namespace Mathri.Exp10.F64.P0.Gen

open Mathri.Exp10

/-- Faithful over the whole range: the slow path. -/
def full : CertifiedExp10 where
  fn := e10Fn64 Mathri.Exp10.F64.Inst.E "mathri_exp10_p0"
  p := 0
  theorem_ := "Mathri.Exp10.F64.P0.Gen.full"
  sound := e10Fn64_spec Mathri.Exp10.F64.Inst.inst _

/-- `mathri_exp10_p0`: faithful. -/
def certified : CertifiedExp10 where
  fn := quick10P0Fn Mathri.Exp2.F64.CR.QuickData.T512 full.fn "exp10_p0_full" "mathri_exp10_p0"
  p := 0
  theorem_ := "Mathri.Exp10.F64.P0.Gen.certified"
  sound := quick10P0Fn_spec Mathri.Exp2.F64.CR.QuickData.tabOK full.sound _ _

/-- `mathri_exp10_p0` without FMA: faithful. -/
def noFma : CertifiedExp10 where
  fn := e10nFn64 Mathri.Exp10.F64.Inst.En "mathri_exp10_p0"
  p := 0
  theorem_ := "Mathri.Exp10.F64.P0.Gen.noFma"
  sound := e10nFn64_spec Mathri.Exp10.F64.Inst.inst Mathri.Exp10.F64.Inst.instN _

end Mathri.Exp10.F64.P0.Gen
