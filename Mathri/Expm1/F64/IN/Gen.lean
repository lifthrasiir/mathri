/-
`mathri_expm1_in`: the interval binary64 `expm1` under the axiom `Mathri.TMD.expm1_in_tmd`, with FMA
(`certified`) and without (`inNoFma`). With FMA the kernel of `mathri_expm1_cr`'s first stage with the
neighbour test (`Mathri.Expm1.kerE`, `Mathri.Expm1.m1InFn`) comes before `full`, which alone needs the
axiom; without, `Mathri.Expm1.kerNE` (`Mathri.Expm1.m1InnFn`) before `fullNoFma`. `full` and `fullNoFma` are around the kernels of `mathri_exp_p0`
(`Mathri.Exp.F64.Inst`) and the reduction and kernel data of `exp`'s accurate path
(`Mathri.Exp.F64.Inst.I`, `Mathri.Exp2.F64.Data.D`; docs/expm1.md).
-/
module

public import Mathri.Exp.F64.KernelF
public import Mathri.Exp.F64.Inst
public import Mathri.Exp2.F64.CR.QuickHData
public import Mathri.Exp2.F64.Inst
public import Mathri.Expm1.F64.IN.Spec
public import Mathri.Expm1.F64.NoFma.Quick
public import Mathri.Expm1.F64.Quick

@[expose] public section

namespace Mathri.Expm1.F64.IN.Gen

open Mathri.Expm1 Mathri.Exp Mathri.Exp.F64.Inst

/-- The interval function with FMA and integer steps: the slow path. -/
def full : CertifiedExpm1In where
  fn := em64InFn (efKer64FIR E) (fun {_} => emEstIR) (fun {_} => fmaLoIR) emAccSZCall
    (emAccPZCall I Mathri.Exp2.F64.Data.D) (emAccNZCall I Mathri.Exp2.F64.Data.D) "mathri_expm1_in_full"
  theorem_ := "Mathri.Expm1.F64.IN.Gen.full"
  sound := em64InFn_spec (efKer64FIR_Eval E) (fun _ hx hl hhi => efKer64F_spec inst hx hl hhi) instI
    Mathri.Exp2.F64.Inst.dataOK Mathri.Exp2.F64.Inst.linOK _

/-- The interval function with FMA. -/
def certified : CertifiedExpm1In where
  fn := m1InFn (kerE Mathri.Exp2.F64.CR.QuickHData.H512) quickMLoIn quickMHi quickMDIn full.fn "expm1_in_full"
    "mathri_expm1_in"
  theorem_ := "Mathri.Expm1.F64.IN.Gen.certified"
  sound := quickMIn_spec Mathri.Exp2.F64.CR.QuickHData.tabOK Mathri.Exp2.F64.CR.QuickHData.shortOK
    full.sound _ _

/-- The slow path without FMA: the program over the whole range. -/
def fullNoFma : CertifiedExpm1In where
  fn := em64InFn (efnKer64IR En) (fun {_} => emEstNIR) (fun {_} => dkLoIR) emAccSZCall
    (emAccPZCall I Mathri.Exp2.F64.Data.D) (emAccNZCall I Mathri.Exp2.F64.Data.D) "mathri_expm1_in_full"
  theorem_ := "Mathri.Expm1.F64.IN.Gen.fullNoFma"
  sound := em64nInFn_spec (efnKer64IR_Eval En) (fun _ hx hl hhi => efnKer64_spec inst instN hx hl hhi)
    instI Mathri.Exp2.F64.Inst.dataOK Mathri.Exp2.F64.Inst.linOK _

/-- The interval function without FMA. -/
def inNoFma : CertifiedExpm1In where
  fn := m1InnFn (kerNE Mathri.Exp2.F64.CR.QuickHData.H512) quickMLoIn quickMHi quickMDN fullNoFma.fn
    "expm1_in_full" "mathri_expm1_in"
  theorem_ := "Mathri.Expm1.F64.IN.Gen.inNoFma"
  sound := quickMNIn_spec Mathri.Exp2.F64.CR.QuickHData.tabOK Mathri.Exp2.F64.CR.QuickHData.shortOK
    fullNoFma.sound _ _

end Mathri.Expm1.F64.IN.Gen
