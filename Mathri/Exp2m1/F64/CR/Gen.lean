/-
`mathri_exp2m1_cr`: the binary64 `2^x - 1`, correctly rounded under the axiom
`Mathri.TMD.exp2m1_tmd`, with FMA (`certified`) and without (`noFma`), each proved on its own, around
the kernel of `mathri_exp2_p0` and the accurate-path data of `exp2` (`Mathri.Exp2.F64.Inst`,
`Mathri.Exp2.F64.Data`; docs/exp2m1.md).
With FMA the kernel of `Mathri.Exp2m1.ker2` with a rounding test (`Mathri.Expm1.m1WCRFn`) comes first, and
`full` is the slow path, which alone needs the axiom.
Without FMA `Mathri.Exp2m1.kerN2` (`Mathri.Expm1.m1WCRFn`) comes before `fullNoFma`.
-/
module

public import Mathri.Exp2m1.F64.CR.Spec
public import Mathri.Exp2m1.F64.CR.AccTiny
public import Mathri.Exp2.F64.Inst
public import Mathri.Exp2.F64.CR.QuickData
public import Mathri.Exp2.F64.CR.QuickHData
public import Mathri.Exp2m1.F64.Ker
public import Mathri.Exp2m1.F64.NoFma.Ker
public import Mathri.Exp2m1.F64.Quick

@[expose] public section

namespace Mathri.Exp2m1.F64.CR.Gen

open Mathri.Exp2 Mathri.Exp2m1 Mathri.Expm1

/-- The correctly rounded function with FMA and an integer path: the slow path. -/
def full : CertifiedExp2m1CR where
  fn := crFn64 (e64KerIR Mathri.Exp2.F64.Data.W) (fun {_} => emHorIR emCs) (fun {_} => fmaLoIR)
    accTCall accSCall (accPCall Mathri.Exp2.F64.Data.D) (accNCall Mathri.Exp2.F64.Data.D)
    "mathri_exp2m1_cr_full"
  theorem_ := "Mathri.Exp2m1.F64.CR.Gen.full"
  sound := crFn64_spec (e64KerIR_Eval _) (e64Ker_good Mathri.Exp2.F64.Inst.ker) accT_good
    Mathri.Exp2.F64.Inst.dataOK Mathri.Exp2.F64.Inst.linOK _

/-- The correctly rounded function with FMA; `D = 0x1.2p-61`. -/
def certified : CertifiedExp2m1CR where
  fn := m1WCRFn true (ker2 Mathri.Exp2.F64.CR.QuickData.C Mathri.Exp2.F64.CR.QuickHData.H512) quick2LoCR quick2HiW quick2HnW
    0x3c22000000000000 full.fn "exp2m1_cr_full" "mathri_exp2m1_cr"
  theorem_ := "Mathri.Exp2m1.F64.CR.Gen.certified"
  sound := quick2CR_spec true (fun _ => ker2_ok Mathri.Exp2.F64.CR.QuickData.inst Mathri.Exp2.F64.CR.QuickHData.tabOK Mathri.Exp2.F64.CR.QuickHData.shortOK)
    (d := 288 / 2 ^ 69) (by decide +kernel) (by unfold macβ; norm_num) (by norm_num) full.sound _ _

/-- The slow path without FMA: the program over the whole range. -/
def fullNoFma : CertifiedExp2m1CR where
  fn := crFn64 (e64nKerIR Mathri.Exp2.F64.Data.W) (fun {_} => emHorNIR emCs) (fun {_} => dkLoIR)
    accTCall accSCall (accPCall Mathri.Exp2.F64.Data.D) (accNCall Mathri.Exp2.F64.Data.D)
    "mathri_exp2m1_cr_full"
  theorem_ := "Mathri.Exp2m1.F64.CR.Gen.fullNoFma"
  sound := crnFn_spec (e64nKerIR_Eval _)
    (fun _ hx hlo hhi _ => e64nKer_ok Mathri.Exp2.F64.Inst.inst hx hlo hhi) accT_good
    Mathri.Exp2.F64.Inst.dataOK Mathri.Exp2.F64.Inst.linOK _

/-- The correctly rounded function without FMA; `D = 0x1.2cp-61`. -/
def noFma : CertifiedExp2m1CR where
  fn := m1WCRFn false (kerN2 Mathri.Exp2.F64.CR.QuickHData.H512) quick2LoCR quick2HiW quick2HnW
    0x3c22c00000000000 fullNoFma.fn "exp2m1_cr_nf_full" "mathri_exp2m1_cr"
  theorem_ := "Mathri.Exp2m1.F64.CR.Gen.noFma"
  sound := quick2CR_spec false (fun _ => kerN2_ok Mathri.Exp2.F64.CR.QuickHData.tabOK Mathri.Exp2.F64.CR.QuickHData.shortOK)
    (d := 300 / 2 ^ 69) (by decide +kernel) (by unfold macβ; norm_num) (by norm_num) fullNoFma.sound _ _

end Mathri.Exp2m1.F64.CR.Gen
