/-
`mathri_expm1_cr`: correctly rounded under the axiom `Mathri.TMD.expm1_tmd`. With FMA (`certified`) in
two stages (`Mathri.Expm1.quickMFn`), the second of which is `Mathri.Expm1.F64.CR.GenDd` and alone
needs the axiom; without (`noFma`) around the FMA-free kernel of `mathri_exp_p0`
(`Mathri.Exp.F64.Inst`) and the reduction and kernel data of `exp`'s accurate path
(`Mathri.Exp.F64.Inst.I`, `Mathri.Exp2.F64.Data.D`; docs/expm1.md).
-/
module

public import Mathri.Exp.F64.KernelF
public import Mathri.Exp.F64.Inst
public import Mathri.Exp2.F64.CR.QuickHData
public import Mathri.Exp2.F64.Inst
public import Mathri.Expm1.F64.CR.GenDd
public import Mathri.Expm1.F64.CR.Quick
public import Mathri.Expm1.F64.CR.Spec

@[expose] public section

namespace Mathri.Expm1.F64.CR.Gen

open Mathri.Expm1 Mathri.Exp Mathri.Exp.F64.Inst

/-- The correctly rounded function with FMA. -/
def certified : CertifiedExpm1CR where
  fn := quickMFn Mathri.Exp2.F64.CR.QuickHData.H512 GenDd.certified.fn "expm1_cr_full" "mathri_expm1_cr"
  theorem_ := "Mathri.Expm1.F64.CR.Gen.certified"
  sound := quickMFn_spec Mathri.Exp2.F64.CR.QuickHData.tabOK Mathri.Exp2.F64.CR.QuickHData.shortOK
    GenDd.certified.sound _ _

/-- The FMA-free correctly rounded function. -/
def noFma : CertifiedExpm1CR where
  fn := em64CRFn (efnKer64IR En) (fun {_} => emEstNIR) (fun {_} => dkLoIR) emAccSCall
    (emAccPCall I Mathri.Exp2.F64.Data.D) (emAccNCall I Mathri.Exp2.F64.Data.D) "mathri_expm1_cr"
  theorem_ := "Mathri.Expm1.F64.CR.Gen.noFma"
  sound := em64nCRFn_spec (efnKer64IR_Eval En) (fun _ hx hl hhi => efnKer64_spec inst instN hx hl hhi)
    instI Mathri.Exp2.F64.Inst.dataOK Mathri.Exp2.F64.Inst.linOK _

end Mathri.Expm1.F64.CR.Gen
