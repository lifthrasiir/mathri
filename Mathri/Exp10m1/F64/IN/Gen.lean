/-
`mathri_exp10m1_in`: the interval binary64 `exp10m1` under the axiom `Mathri.TMD.exp10m1_in_tmd`
(`Mathri.Exp10m1.inFn_spec`), around the kernels of the binary64 `exp10` (`Mathri.Exp10.F64.Inst`),
`expm1`'s polynomial, and the truncating accurate path on `exp10`'s reduction and `exp2`'s kernel
data (`Mathri.Exp10.F64.Inst.I`, `Mathri.Exp2.F64.Data.D`): with FMA (`certified`) and without
(`inNoFma`, `Mathri.Exp10m1.innFn_spec`), each proved on its own.
With FMA the kernel of `Mathri.Exp10m1.ker10` with the neighbour test (`Mathri.Expm1.m1InFn`) comes first, and
`full` is the slow path, which alone needs the axiom.
Without FMA `Mathri.Exp10m1.kerN10` (`Mathri.Expm1.m1InnFn`) comes before `fullNoFma`.
-/
module

public import Mathri.Exp10m1.F64.IN.Spec
public import Mathri.Exp10.F64.Inst
public import Mathri.Exp10.F64.NoFma
public import Mathri.Exp2.F64.Inst
public import Mathri.Exp2.F64.CR.QuickHData
public import Mathri.Exp10m1.F64.NoFma.Quick
public import Mathri.Exp10m1.F64.Quick

@[expose] public section

namespace Mathri.Exp10m1.F64.IN.Gen

open Mathri.Exp10m1 Mathri.Exp10 Mathri.Expm1

/-- The interval function with FMA and integer steps: the slow path. -/
def full : CertifiedExp10m1In where
  fn := inFn (e10Ker64IR Mathri.Exp10.F64.Inst.E) (fun {_} => emHorIR emCs) (fun {_} => fmaLoIR)
    (fun {_} => zloFmaIR) (accZCall Mathri.Exp10.F64.Inst.I Mathri.Exp2.F64.Data.D) "mathri_exp10m1_in_full"
  theorem_ := "Mathri.Exp10m1.F64.IN.Gen.full"
  sound := inFn_spec (e10Ker64IR_Eval _)
    (fun _ hx hl hhi => e10Ker64_spec Mathri.Exp10.F64.Inst.inst hx hl hhi)
    Mathri.Exp10.F64.Inst.instI Mathri.Exp2.F64.Inst.dataOK Mathri.Exp2.F64.Inst.linOK _

/-- The interval function with FMA. -/
def certified : CertifiedExp10m1In where
  fn := m1InFn (ker10 Mathri.Exp2.F64.CR.QuickHData.H512) quick10mLoIn quick10mHi quick10mDIn full.fn
    "exp10m1_in_full" "mathri_exp10m1_in"
  theorem_ := "Mathri.Exp10m1.F64.IN.Gen.certified"
  sound := quick10mIn_spec Mathri.Exp2.F64.CR.QuickHData.tabOK
    Mathri.Exp2.F64.CR.QuickHData.shortOK full.sound _ _

/-- The slow path without FMA: the program over the whole range. -/
def fullNoFma : CertifiedExp10m1In where
  fn := inFn (e10nKer64IR Mathri.Exp10.F64.Inst.En) (fun {_} => emHorNIR emCs) (fun {_} => dkLoIR)
    (fun {_} => zloDkIR) (accZCall Mathri.Exp10.F64.Inst.I Mathri.Exp2.F64.Data.D) "mathri_exp10m1_in_full"
  theorem_ := "Mathri.Exp10m1.F64.IN.Gen.fullNoFma"
  sound := innFn_spec (e10nKer64IR_Eval _)
    (fun _ hx hl hhi => e10nKer64_spec Mathri.Exp10.F64.Inst.inst Mathri.Exp10.F64.Inst.instN hx hl
      hhi)
    Mathri.Exp10.F64.Inst.instI Mathri.Exp2.F64.Inst.dataOK Mathri.Exp2.F64.Inst.linOK _

/-- The interval function without FMA. -/
def inNoFma : CertifiedExp10m1In where
  fn := m1InnFn (kerN10 Mathri.Exp2.F64.CR.QuickHData.H512) quick10mLoIn quick10mHi quick10mDN fullNoFma.fn
    "exp10m1_in_full" "mathri_exp10m1_in"
  theorem_ := "Mathri.Exp10m1.F64.IN.Gen.inNoFma"
  sound := quick10mNIn_spec Mathri.Exp2.F64.CR.QuickHData.tabOK Mathri.Exp2.F64.CR.QuickHData.shortOK
    fullNoFma.sound _ _

end Mathri.Exp10m1.F64.IN.Gen
