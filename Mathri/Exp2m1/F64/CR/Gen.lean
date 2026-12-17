/-
`mathri_exp2m1_cr`: the binary64 `2^x - 1`, correctly rounded under the axiom
`Mathri.TMD.exp2m1_tmd`, with FMA (`certified`) and without (`noFma`), each proved on its own, around
the kernel of `mathri_exp2_p0` and the accurate-path data of `exp2` (`Mathri.Exp2.F64.Inst`,
`Mathri.Exp2.F64.Data`; docs/exp2m1.md).
-/
module

public import Mathri.Exp2m1.F64.CR.Spec
public import Mathri.Exp2m1.F64.CR.AccTiny
public import Mathri.Exp2.F64.Inst

@[expose] public section

namespace Mathri.Exp2m1.F64.CR.Gen

open Mathri.Exp2 Mathri.Exp2m1 Mathri.Expm1

/-- The correctly rounded function with FMA. -/
def certified : CertifiedExp2m1CR where
  fn := crFn64 (e64KerIR Mathri.Exp2.F64.Data.W) (fun {_} => emHorIR emCs) (fun {_} => fmaLoIR)
    accTCall accSCall (accPCall Mathri.Exp2.F64.Data.D) (accNCall Mathri.Exp2.F64.Data.D)
    "mathri_exp2m1_cr"
  theorem_ := "Mathri.Exp2m1.F64.CR.Gen.certified"
  sound := crFn64_spec (e64KerIR_Eval _) (e64Ker_good Mathri.Exp2.F64.Inst.ker) accT_good
    Mathri.Exp2.F64.Inst.dataOK Mathri.Exp2.F64.Inst.linOK _

/-- The FMA-free correctly rounded function. -/
def noFma : CertifiedExp2m1CR where
  fn := crFn64 (e64nKerIR Mathri.Exp2.F64.Data.W) (fun {_} => emHorNIR emCs) (fun {_} => dkLoIR)
    accTCall accSCall (accPCall Mathri.Exp2.F64.Data.D) (accNCall Mathri.Exp2.F64.Data.D)
    "mathri_exp2m1_cr"
  theorem_ := "Mathri.Exp2m1.F64.CR.Gen.noFma"
  sound := crnFn_spec (e64nKerIR_Eval _)
    (fun _ hx hlo hhi _ => e64nKer_ok Mathri.Exp2.F64.Inst.inst hx hlo hhi) accT_good
    Mathri.Exp2.F64.Inst.dataOK Mathri.Exp2.F64.Inst.linOK _

end Mathri.Exp2m1.F64.CR.Gen
