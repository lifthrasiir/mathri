/-
`mathri_expm1_cr`: correctly rounded under the axiom `Mathri.TMD.expm1_tmd`. With FMA (`certified`) in
three stages: a short kernel (`Mathri.Expm1.kerE`, `Mathri.Expm1.m1CRFn`), a double-double one (`Mathri.Expm1.midMFn`), and
the program with an integer path, `Mathri.Expm1.F64.CR.GenDd`, which alone needs the axiom. Without
(`noFma`) in two: the kernel `Mathri.Expm1.kerNE` (`Mathri.Expm1.m1WCRFn`), and `fullNoFma`, around the FMA-free kernel of `mathri_exp_p0` (`Mathri.Exp.F64.Inst`) and the reduction and
kernel data of `exp`'s accurate path (`Mathri.Exp.F64.Inst.I`, `Mathri.Exp2.F64.Data.D`; docs/expm1.md).
-/
module

public import Mathri.Exp.F64.Inst
public import Mathri.Exp.F64.KernelF
public import Mathri.Exp2.F64.CR.QuickHData
public import Mathri.Exp2.F64.Inst
public import Mathri.Exp2.F64.P0.Data
public import Mathri.Expm1.F64.CR.GenDd
public import Mathri.Expm1.F64.CR.Mid
public import Mathri.Expm1.F64.CR.Spec
public import Mathri.Expm1.F64.Ker
public import Mathri.Expm1.F64.NoFma.Ker
public import Mathri.Expm1.F64.Quick
public import Mathri.Pow.F64.CR.DdData

@[expose] public section

namespace Mathri.Expm1.F64.CR.Gen

open Mathri.Expm1 Mathri.Exp Mathri.Exp.F64.Inst

/-- The correctly rounded function with FMA. -/
def certified : CertifiedExpm1CR where
  fn := m1CRFn (kerE Mathri.Exp2.F64.CR.QuickHData.H512) quickMLoCR quickMHi quickMDCR
    (midMFn Mathri.Exp2.F64.P0.Data.T256 GenDd.certified.fn "expm1_cr_full" "expm1_cr_mid")
    "expm1_cr_mid" "mathri_expm1_cr"
  theorem_ := "Mathri.Expm1.F64.CR.Gen.certified"
  sound := quickMCR8_spec Mathri.Exp2.F64.CR.QuickHData.tabOK Mathri.Exp2.F64.CR.QuickHData.shortOK
    (midMFn_spec Mathri.Exp2.F64.P0.Data.tab256OK Mathri.Pow.F64.CR.DdData.expOK
      GenDd.certified.sound _ _) _ _

/-- The slow path without FMA: the program over the whole range. -/
def fullNoFma : CertifiedExpm1CR where
  fn := em64CRFn (efnKer64IR En) (fun {_} => emEstNIR) (fun {_} => dkLoIR) emAccSCall
    (emAccPCall I Mathri.Exp2.F64.Data.D) (emAccNCall I Mathri.Exp2.F64.Data.D) "mathri_expm1_cr_full"
  theorem_ := "Mathri.Expm1.F64.CR.Gen.fullNoFma"
  sound := em64nCRFn_spec (efnKer64IR_Eval En) (fun _ hx hl hhi => efnKer64_spec inst instN hx hl hhi)
    instI Mathri.Exp2.F64.Inst.dataOK Mathri.Exp2.F64.Inst.linOK _

/-- The correctly rounded function without FMA; `D = 0x1.2p-61`. -/
def noFma : CertifiedExpm1CR where
  fn := m1WCRFn false (kerNE Mathri.Exp2.F64.CR.QuickHData.H512) quickMLoCR quickMHiW quickMHnW
    0x3c22000000000000 fullNoFma.fn "expm1_cr_nf_full" "mathri_expm1_cr"
  theorem_ := "Mathri.Expm1.F64.CR.Gen.noFma"
  sound := quickMCR_spec false (fun _ => kerNE_ok Mathri.Exp2.F64.CR.QuickHData.tabOK Mathri.Exp2.F64.CR.QuickHData.shortOK)
    (d := 288 / 2 ^ 69) (by decide +kernel) (by unfold macβ; norm_num) (by norm_num) fullNoFma.sound _ _

end Mathri.Expm1.F64.CR.Gen
