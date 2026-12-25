/-
`mathri_exp10m1_cr`: the binary64 `exp10m1`, correctly rounded in round-to-nearest under the axiom
`Mathri.TMD.exp10m1_tmd` (`Mathri.Exp10m1.crFn_spec`), around the kernels of the binary64 `exp10`
(`Mathri.Exp10.F64.Inst`), `expm1`'s polynomial, and the accurate path on `exp10`'s reduction and
`exp2`'s kernel data (`Mathri.Exp10.F64.Inst.I`, `Mathri.Exp2.F64.Data.D`): with FMA (`cr`) and
without (`crNoFma`, `Mathri.Exp10m1.crnFn_spec`), each proved on its own.
With FMA the kernel of `Mathri.Exp10m1.ker10` with a rounding test (`Mathri.Expm1.m1WCR2Fn`) comes first, and
`full` is the slow path, which alone needs the axiom.
Without FMA `Mathri.Exp10m1.kerN10` (`Mathri.Expm1.m1WCR2Fn`) comes before `fullNoFma`.
-/
module

public import Mathri.Exp10m1.F64.CR.Spec
public import Mathri.Exp10.F64.Inst
public import Mathri.Exp10.F64.NoFma
public import Mathri.Exp2.F64.Inst
public import Mathri.Exp2.F64.CR.QuickHData
public import Mathri.Exp10m1.F64.Ker
public import Mathri.Exp10m1.F64.NoFma.Ker
public import Mathri.Exp10m1.F64.Quick

@[expose] public section

namespace Mathri.Exp10m1.F64.CR.Gen

open Mathri.Exp10m1 Mathri.Exp10 Mathri.Expm1

/-- The correctly rounded function with FMA and an integer path: the slow path. -/
def full : CertifiedExp10m1CR where
  fn := crFn (e10Ker64IR Mathri.Exp10.F64.Inst.E) (fun {_} => emHorIR emCs) (fun {_} => fmaLoIR)
    (fun {_} => zloFmaIR) (accCall Mathri.Exp10.F64.Inst.I Mathri.Exp2.F64.Data.D) "mathri_exp10m1_cr_full"
  theorem_ := "Mathri.Exp10m1.F64.CR.Gen.full"
  sound := crFn_spec (e10Ker64IR_Eval _)
    (fun _ hx hl hhi => e10Ker64_spec Mathri.Exp10.F64.Inst.inst hx hl hhi)
    Mathri.Exp10.F64.Inst.instI Mathri.Exp2.F64.Inst.dataOK Mathri.Exp2.F64.Inst.linOK _

/-- `mathri_exp10m1_cr`; `D = 0x1.6ap-61`. -/
def cr : CertifiedExp10m1CR where
  fn := m1WCR2Fn true (ker10 Mathri.Exp2.F64.CR.QuickHData.H512) quick10mLoCR quick10mHiW quick10mHnW
    0x3c26a00000000000 full.fn "exp10m1_cr_full" "mathri_exp10m1_cr"
  theorem_ := "Mathri.Exp10m1.F64.CR.Gen.cr"
  sound := quick10mCR_spec true (fun _ => ker10_ok Mathri.Exp2.F64.CR.QuickHData.tabOK Mathri.Exp2.F64.CR.QuickHData.shortOK)
    (d := 362 / 2 ^ 69) (by decide +kernel) (by unfold macβ; norm_num) (by norm_num) full.sound _ _

/-- The slow path without FMA: the program over the whole range. -/
def fullNoFma : CertifiedExp10m1CR where
  fn := crFn (e10nKer64IR Mathri.Exp10.F64.Inst.En) (fun {_} => emHorNIR emCs) (fun {_} => dkLoIR)
    (fun {_} => zloDkIR) (accCall Mathri.Exp10.F64.Inst.I Mathri.Exp2.F64.Data.D) "mathri_exp10m1_cr_full"
  theorem_ := "Mathri.Exp10m1.F64.CR.Gen.fullNoFma"
  sound := crnFn_spec (e10nKer64IR_Eval _)
    (fun _ hx hl hhi => e10nKer64_spec Mathri.Exp10.F64.Inst.inst Mathri.Exp10.F64.Inst.instN hx hl
      hhi)
    Mathri.Exp10.F64.Inst.instI Mathri.Exp2.F64.Inst.dataOK Mathri.Exp2.F64.Inst.linOK _

/-- The correctly rounded function without FMA; `D = 0x1.6ap-61`. -/
def crNoFma : CertifiedExp10m1CR where
  fn := m1WCR2Fn false (kerN10 Mathri.Exp2.F64.CR.QuickHData.H512) quick10mLoCR quick10mHiW quick10mHnW
    0x3c26a00000000000 fullNoFma.fn "exp10m1_cr_full" "mathri_exp10m1_cr"
  theorem_ := "Mathri.Exp10m1.F64.CR.Gen.crNoFma"
  sound := quick10mCR_spec false (fun _ => kerN10_ok Mathri.Exp2.F64.CR.QuickHData.tabOK Mathri.Exp2.F64.CR.QuickHData.shortOK)
    (d := 362 / 2 ^ 69) (by decide +kernel) (by unfold macβ; norm_num) (by norm_num) fullNoFma.sound _ _

end Mathri.Exp10m1.F64.CR.Gen
