/-
`mathri_exp2m1_in`: the interval binary64 `2^x - 1` under the axiom `Mathri.TMD.exp2m1_in_tmd`, with
FMA (`certified`) and without (`inNoFma`), each proved on its own, around the kernels of
`mathri_exp2_p0` and the accurate-path data of `exp2` (`Mathri.Exp2.F64.Inst`,
`Mathri.Exp2.F64.Data`; docs/exp2m1.md).
-/
module

public import Mathri.Exp2m1.F64.IN.Spec
public import Mathri.Exp2.F64.Inst

@[expose] public section

namespace Mathri.Exp2m1.F64.IN.Gen

open Mathri.Exp2 Mathri.Exp2m1 Mathri.Expm1

/-- The interval function with FMA. -/
def certified : CertifiedExp2m1In where
  fn := inFn (e64KerIR Mathri.Exp2.F64.Data.W) (fun {_} => emHorIR emCs) (fun {_} => fmaLoIR)
    accTZCall accSZCall (accPZCall Mathri.Exp2.F64.Data.D) (accNZCall Mathri.Exp2.F64.Data.D)
    "mathri_exp2m1_in"
  theorem_ := "Mathri.Exp2m1.F64.IN.Gen.certified"
  sound := inFn_spec (e64KerIR_Eval _) (e64Ker_good Mathri.Exp2.F64.Inst.ker)
    Mathri.Exp2.F64.Inst.dataOK Mathri.Exp2.F64.Inst.linOK _

/-- The FMA-free interval function. -/
def inNoFma : CertifiedExp2m1In where
  fn := inFn (e64nKerIR Mathri.Exp2.F64.Data.W) (fun {_} => emHorNIR emCs) (fun {_} => dkLoIR)
    accTZCall accSZCall (accPZCall Mathri.Exp2.F64.Data.D) (accNZCall Mathri.Exp2.F64.Data.D)
    "mathri_exp2m1_in"
  theorem_ := "Mathri.Exp2m1.F64.IN.Gen.inNoFma"
  sound := innFn_spec (e64nKerIR_Eval _)
    (fun _ hx hlo hhi _ => e64nKer_ok Mathri.Exp2.F64.Inst.inst hx hlo hhi)
    Mathri.Exp2.F64.Inst.dataOK Mathri.Exp2.F64.Inst.linOK _

end Mathri.Exp2m1.F64.IN.Gen
