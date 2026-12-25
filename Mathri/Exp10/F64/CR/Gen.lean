/-
`mathri_exp10_cr`: the binary64 `exp10`, correctly rounded in round-to-nearest under the axiom
`Mathri.TMD.exp10_tmd`: with FMA in two stages (`Mathri.Exp10.quick10Fn`), the second of which is the
program on a double-double kernel (`Mathri.Exp10.F64.CR.GenDd`) and alone needs the axiom; without
FMA that kernel's variant (`Mathri.Exp10.e10nCRFn64_spec`), on the instance `Mathri.Exp10.F64.Inst`.
-/
module

public import Mathri.Exp10.F64.TinyRest
public import Mathri.Exp10.F64.CR.GenDd
public import Mathri.Exp10.F64.CR.Quick
public import Mathri.Exp10.F64.Inst
public import Mathri.Exp10.F64.CR.LinAcc
public import Mathri.Exp2.F64.CR.QuickData
public import Mathri.Exp2.F64.Inst

@[expose] public section

namespace Mathri.Exp10.F64.CR.Gen

open Mathri.Exp10

/-- `mathri_exp10_cr`. -/
def cr : CertifiedExp10CR where
  fn := quick10Fn Mathri.Exp2.F64.CR.QuickData.T512 GenDd.certified.fn "exp10_cr_full"
    (Mathri.Exp2.tinyCR Mathri.Exp10.wTiny10 GenDd.certified.fn "exp10_cr_rest") "mathri_exp10_cr"
  theorem_ := "Mathri.Exp10.F64.CR.Gen.cr"
  sound := quick10Fn_spec Mathri.Exp2.F64.CR.QuickData.tabOK GenDd.certified.sound
    (Mathri.Exp10.tinyCR_spec GenDd.certified.sound _) _ _

/-- `mathri_exp10_cr` without FMA. -/
def crNoFma : CertifiedExp10CR where
  fn := e10nCRFn64 Mathri.Exp10.F64.Inst.En
    (accE10 Mathri.Exp10.F64.Inst.I Mathri.Exp2.F64.Data.D) "mathri_exp10_cr"
  theorem_ := "Mathri.Exp10.F64.CR.Gen.crNoFma"
  sound := e10nCRFn64_spec Mathri.Exp10.F64.Inst.inst Mathri.Exp10.F64.Inst.instN
    (accE10_ir _ _)
    (accE10_spec Mathri.Exp10.F64.Inst.instI Mathri.Exp2.F64.Inst.dataOK
      Mathri.Exp2.F64.Inst.linOK) _

end Mathri.Exp10.F64.CR.Gen
