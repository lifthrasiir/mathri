/-
`mathri_expm1_in`: the interval binary64 `expm1` under the axiom `Mathri.TMD.expm1_in_tmd`, with FMA
(`certified`) and without (`inNoFma`), around the kernels of `mathri_exp_p0`
(`Mathri.Exp.F64.Inst`) and the reduction and kernel data of `exp`'s accurate path
(`Mathri.Exp.F64.Inst.I`, `Mathri.Exp2.F64.Data.D`; docs/expm1.md).
-/
module

public import Mathri.Exp.F64.KernelF
public import Mathri.Exp.F64.Inst
public import Mathri.Exp2.F64.Inst
public import Mathri.Expm1.F64.IN.Spec

@[expose] public section

namespace Mathri.Expm1.F64.IN.Gen

open Mathri.Expm1 Mathri.Exp Mathri.Exp.F64.Inst

/-- The interval function with FMA. -/
def certified : CertifiedExpm1In where
  fn := em64InFn (efKer64FIR E) (fun {_} => emEstIR) (fun {_} => fmaLoIR) emAccSZCall
    (emAccPZCall I Mathri.Exp2.F64.Data.D) (emAccNZCall I Mathri.Exp2.F64.Data.D) "mathri_expm1_in"
  theorem_ := "Mathri.Expm1.F64.IN.Gen.certified"
  sound := em64InFn_spec (efKer64FIR_Eval E) (fun _ hx hl hhi => efKer64F_spec inst hx hl hhi) instI
    Mathri.Exp2.F64.Inst.dataOK Mathri.Exp2.F64.Inst.linOK _

/-- The FMA-free interval function. -/
def inNoFma : CertifiedExpm1In where
  fn := em64InFn (efnKer64IR En) (fun {_} => emEstNIR) (fun {_} => dkLoIR) emAccSZCall
    (emAccPZCall I Mathri.Exp2.F64.Data.D) (emAccNZCall I Mathri.Exp2.F64.Data.D) "mathri_expm1_in"
  theorem_ := "Mathri.Expm1.F64.IN.Gen.inNoFma"
  sound := em64nInFn_spec (efnKer64IR_Eval En) (fun _ hx hl hhi => efnKer64_spec inst instN hx hl hhi)
    instI Mathri.Exp2.F64.Inst.dataOK Mathri.Exp2.F64.Inst.linOK _

end Mathri.Expm1.F64.IN.Gen
