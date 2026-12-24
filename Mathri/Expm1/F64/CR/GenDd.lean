/-
`mathri_expm1_cr_dd`: correctly rounded under the axiom `Mathri.TMD.expm1_tmd`, around the kernel of
`mathri_exp_p0` (`Mathri.Exp.F64.Inst`) and the reduction and kernel data of `exp`'s accurate path
(`Mathri.Exp.F64.Inst.I`, `Mathri.Exp2.F64.Data.D`; docs/expm1.md). `mathri_expm1_cr` calls it when
its first stage fails and off its range (`Mathri.Expm1.F64.CR.Gen`); by itself it is a work version.
-/
module

public import Mathri.Exp.F64.KernelF
public import Mathri.Exp.F64.Inst
public import Mathri.Exp2.F64.Inst
public import Mathri.Expm1.F64.CR.Spec

@[expose] public section

namespace Mathri.Expm1.F64.CR.GenDd

open Mathri.Expm1 Mathri.Exp Mathri.Exp.F64.Inst

/-- The correctly rounded function with FMA. -/
def certified : CertifiedExpm1CR where
  fn := em64CRFn (efKer64FIR E) (fun {_} => emEstIR) (fun {_} => fmaLoIR) emAccSCall
    (emAccPCall I Mathri.Exp2.F64.Data.D) (emAccNCall I Mathri.Exp2.F64.Data.D) "mathri_expm1_cr_dd"
  theorem_ := "Mathri.Expm1.F64.CR.GenDd.certified"
  sound := em64CRFn_spec (efKer64FIR_Eval E) (fun _ hx hl hhi => efKer64F_spec inst hx hl hhi) instI
    Mathri.Exp2.F64.Inst.dataOK Mathri.Exp2.F64.Inst.linOK _

end Mathri.Expm1.F64.CR.GenDd
