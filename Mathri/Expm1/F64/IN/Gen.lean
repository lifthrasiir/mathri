/-
`mathri_expm1_in`: the interval binary64 `expm1` under the axiom `Mathri.TMD.expm1_in_tmd`, with FMA
(`certified`) and without (`inNoFma`). With FMA the kernel of `mathri_expm1_cr`'s first stage with the
neighbour test (`Mathri.Expm1.kerE`, `Mathri.Expm1.m1WInFn`) comes before the ends of a tiny and a huge `x`
(`Mathri.Expm1.expm1OuterFn`) and `full`, which alone needs the axiom; without, `Mathri.Expm1.kerNE` (`Mathri.Expm1.m1WInFn`) before `fullNoFma`. `full` and `fullNoFma` are around the kernels of `mathri_exp_p0`
(`Mathri.Exp.F64.Inst`) and the reduction and kernel data of `exp`'s accurate path
(`Mathri.Exp.F64.Inst.I`, `Mathri.Exp2.F64.Data.D`; docs/expm1.md).
-/
module

public import Mathri.Exp.F64.KernelF
public import Mathri.Exp.F64.Inst
public import Mathri.Exp2.F64.CR.QuickHData
public import Mathri.Exp2.F64.Inst
public import Mathri.Expm1.F64.IN.Outer
public import Mathri.Expm1.F64.IN.Spec
public import Mathri.Expm1.F64.Ker
public import Mathri.Expm1.F64.NoFma.Ker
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

/-- The interval function with FMA; `D = 0x1.09p-61`. -/
def certified : CertifiedExpm1In where
  fn := m1WInFn true (kerE Mathri.Exp2.F64.CR.QuickHData.H512) quickMLoIn quickMHiW quickMHpW
    0x3c20900000000000 (expm1OuterFn full.fn "expm1_in_full" "mathri_expm1_in") "expm1_in_rest" "mathri_expm1_in"
  theorem_ := "Mathri.Expm1.F64.IN.Gen.certified"
  sound := quickMIn_spec true (fun _ => kerE_okW Mathri.Exp2.F64.CR.QuickHData.tabOK Mathri.Exp2.F64.CR.QuickHData.shortOK)
    (d := 265 / 2 ^ 69) (by decide +kernel) (by unfold macβ; norm_num) (by norm_num) (expm1OuterFn_spec full.sound _ _) _ _

/-- The slow path without FMA: the program over the whole range. -/
def fullNoFma : CertifiedExpm1In where
  fn := em64InFn (efnKer64IR En) (fun {_} => emEstNIR) (fun {_} => dkLoIR) emAccSZCall
    (emAccPZCall I Mathri.Exp2.F64.Data.D) (emAccNZCall I Mathri.Exp2.F64.Data.D) "mathri_expm1_in_full"
  theorem_ := "Mathri.Expm1.F64.IN.Gen.fullNoFma"
  sound := em64nInFn_spec (efnKer64IR_Eval En) (fun _ hx hl hhi => efnKer64_spec inst instN hx hl hhi)
    instI Mathri.Exp2.F64.Inst.dataOK Mathri.Exp2.F64.Inst.linOK _

/-- The interval function without FMA; `D = 0x1.17p-61`. -/
def inNoFma : CertifiedExpm1In where
  fn := m1WInFn false (kerNE Mathri.Exp2.F64.CR.QuickHData.H512) quickMLoIn quickMHiW quickMHpW
    0x3c21700000000000 (expm1OuterFn fullNoFma.fn "expm1_in_nf_full" "mathri_expm1_in") "expm1_in_nf_rest"
    "mathri_expm1_in"
  theorem_ := "Mathri.Expm1.F64.IN.Gen.inNoFma"
  sound := quickMIn_spec false (fun _ => kerNE_ok Mathri.Exp2.F64.CR.QuickHData.tabOK Mathri.Exp2.F64.CR.QuickHData.shortOK)
    (d := 279 / 2 ^ 69) (by decide +kernel) (by unfold macβ; norm_num) (by norm_num) (expm1OuterFn_spec fullNoFma.sound _ _) _ _

end Mathri.Expm1.F64.IN.Gen
