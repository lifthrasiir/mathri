/-
`mathri_exp2m1_p0`: the binary64 `2^x - 1`, faithful in round-to-nearest with no axiom, around the
kernel of `exp2` (`Mathri.Exp2.F64.Inst`): with FMA (`e64KerIR`) and without (`e64nKerIR`), each
proved on its own (`Mathri.Exp2m1.p0DFn_spec`).
-/
module

public import Mathri.Exp2m1.F64.Spec
public import Mathri.Exp2.F64.Inst

@[expose] public section

namespace Mathri.Exp2m1.F64.P0.Gen

open Mathri.Exp2 Mathri.Exp2m1

/-- `mathri_exp2m1_p0`: faithful. -/
def certified : CertifiedExp2m1 where
  fn := p0DFn (e64KerIR Mathri.Exp2.F64.Data.W) "mathri_exp2m1_p0"
  p := 0
  theorem_ := "Mathri.Exp2m1.F64.P0.Gen.certified"
  sound := p0DFn_spec (e64KerIR_Eval _) (e64Ker_good Mathri.Exp2.F64.Inst.ker) _

/-- `mathri_exp2m1_p0` without FMA: faithful. -/
def noFma : CertifiedExp2m1 where
  fn := p0DFn (e64nKerIR Mathri.Exp2.F64.Data.W) "mathri_exp2m1_p0"
  p := 0
  theorem_ := "Mathri.Exp2m1.F64.P0.Gen.noFma"
  sound := p0DFn_spec (e64nKerIR_Eval _)
    (fun _ hx hlo hhi _ => e64nKer_ok Mathri.Exp2.F64.Inst.inst hx hlo hhi) _

end Mathri.Exp2m1.F64.P0.Gen
