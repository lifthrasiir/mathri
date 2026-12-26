/-
`mathri_exp2m1_in`: the interval binary64 `2^x - 1` under the axiom `Mathri.TMD.exp2m1_in_tmd`, with
FMA (`certified`) and without (`inNoFma`), each proved on its own, around the kernels of
`mathri_exp2_p0` and the accurate-path data of `exp2` (`Mathri.Exp2.F64.Inst`,
`Mathri.Exp2.F64.Data`; docs/exp2m1.md).
With FMA the kernel of `Mathri.Exp2m1.ker2` with the neighbour test (`Mathri.Expm1.m1WInFn`) comes first, and
`full` is the slow path, which alone needs the axiom.
Without FMA `Mathri.Exp2m1.kerN2` (`Mathri.Expm1.m1WInFn`) comes before `fullNoFma`.
-/
module

public import Mathri.Exp2m1.F64.IN.Spec
public import Mathri.Exp2.F64.Inst
public import Mathri.Exp2.F64.CR.QuickData
public import Mathri.Exp2.F64.CR.QuickHData
public import Mathri.Exp2m1.F64.Ker
public import Mathri.Exp2m1.F64.NoFma.Ker
public import Mathri.Exp2m1.F64.Quick

@[expose] public section

namespace Mathri.Exp2m1.F64.IN.Gen

open Mathri.Exp2 Mathri.Exp2m1 Mathri.Expm1

/-- The interval function with FMA and integer steps: the slow path. -/
def full : CertifiedExp2m1In where
  fn := inFn (e64KerIR Mathri.Exp2.F64.Data.W) (fun {_} => emHorIR emCs) (fun {_} => fmaLoIR)
    accTZCall accSZCall (accPZCall Mathri.Exp2.F64.Data.D) (accNZCall Mathri.Exp2.F64.Data.D)
    "mathri_exp2m1_in_full"
  theorem_ := "Mathri.Exp2m1.F64.IN.Gen.full"
  sound := inFn_spec (e64KerIR_Eval _) (e64Ker_good Mathri.Exp2.F64.Inst.ker)
    Mathri.Exp2.F64.Inst.dataOK Mathri.Exp2.F64.Inst.linOK _

/-- The interval function with FMA; `D = 0x1.17p-61`. -/
def certified : CertifiedExp2m1In where
  fn := m1WInFn true (ker2 Mathri.Exp2.F64.CR.QuickData.C Mathri.Exp2.F64.CR.QuickHData.H512) quick2LoIn quick2HiW quick2HpW
    0x3c21700000000000 full.fn "exp2m1_in_full" "mathri_exp2m1_in"
  theorem_ := "Mathri.Exp2m1.F64.IN.Gen.certified"
  sound := quick2In_spec true (fun _ => ker2_ok Mathri.Exp2.F64.CR.QuickData.inst Mathri.Exp2.F64.CR.QuickHData.tabOK Mathri.Exp2.F64.CR.QuickHData.shortOK)
    (d := 279 / 2 ^ 69) (by decide +kernel) (by unfold macβ; norm_num) (by norm_num) full.sound _ _

/-- The slow path without FMA: the program over the whole range. -/
def fullNoFma : CertifiedExp2m1In where
  fn := inFn (e64nKerIR Mathri.Exp2.F64.Data.W) (fun {_} => emHorNIR emCs) (fun {_} => dkLoIR)
    accTZCall accSZCall (accPZCall Mathri.Exp2.F64.Data.D) (accNZCall Mathri.Exp2.F64.Data.D)
    "mathri_exp2m1_in_full"
  theorem_ := "Mathri.Exp2m1.F64.IN.Gen.fullNoFma"
  sound := innFn_spec (e64nKerIR_Eval _)
    (fun _ hx hlo hhi _ => e64nKer_ok Mathri.Exp2.F64.Inst.inst hx hlo hhi)
    Mathri.Exp2.F64.Inst.dataOK Mathri.Exp2.F64.Inst.linOK _

/-- The interval function without FMA; `D = 0x1.25p-61`. -/
def inNoFma : CertifiedExp2m1In where
  fn := m1WInFn false (kerN2 Mathri.Exp2.F64.CR.QuickHData.H512) quick2LoIn quick2HiW quick2HpW
    0x3c22500000000000 fullNoFma.fn "exp2m1_in_nf_full" "mathri_exp2m1_in"
  theorem_ := "Mathri.Exp2m1.F64.IN.Gen.inNoFma"
  sound := quick2In_spec false (fun _ => kerN2_ok Mathri.Exp2.F64.CR.QuickHData.tabOK Mathri.Exp2.F64.CR.QuickHData.shortOK)
    (d := 293 / 2 ^ 69) (by decide +kernel) (by unfold macβ; norm_num) (by norm_num) fullNoFma.sound _ _

end Mathri.Exp2m1.F64.IN.Gen
