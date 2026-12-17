/-
`mathri_exp10_in`, the enclosure of the binary64 `exp10` under the axiom `Mathri.TMD.exp10_in_tmd`
(`Mathri.Exp10.e10InFn_spec`): the kernel and the data of `mathri_exp10_cr`
(`Mathri.Exp10.F64.Inst`), the exact cases `1 … 22`, and the accurate path with the truncating
output (`exp10_accurate_in`, `Mathri.Exp10.accInE10`), with FMA, and without (`inNoFma`: the
FMA-free kernel of `mathri_exp10_cr`'s FMA-free variant), each proved on its own.
-/
module

public import Mathri.Exp10.F64.Inst
public import Mathri.Exp10.F64.IN.AccIn
public import Mathri.Exp10.F64.NoFma
public import Mathri.Exp2.F64.Inst

@[expose] public section

namespace Mathri.Exp10.F64.IN.Gen

open Mathri.Exp10

/-- `mathri_exp10_in`. -/
def certified : CertifiedExp10In where
  fn := e10InFn (e10Ker64IR Mathri.Exp10.F64.Inst.E)
    (accInE10 Mathri.Exp10.F64.Inst.I Mathri.Exp2.F64.Data.D) "mathri_exp10_in"
  theorem_ := "Mathri.Exp10.F64.IN.Gen.certified"
  sound := e10InFn_spec (fun _ hx hl hhi => e10Ker64_spec Mathri.Exp10.F64.Inst.inst hx hl hhi)
    (e10Ker64IR_Eval _) (accInE10_ir _ _)
    (accInE10_spec Mathri.Exp10.F64.Inst.instI Mathri.Exp2.F64.Inst.dataOK
      Mathri.Exp2.F64.Inst.linOK Mathri.TMD.exp10_in_tmd) Mathri.TMD.exp10_in_tmd _

/-- `mathri_exp10_in` without FMA. -/
def inNoFma : CertifiedExp10In where
  fn := e10InFn (e10nKer64IR Mathri.Exp10.F64.Inst.En)
    (accInE10 Mathri.Exp10.F64.Inst.I Mathri.Exp2.F64.Data.D) "mathri_exp10_in"
  theorem_ := "Mathri.Exp10.F64.IN.Gen.inNoFma"
  sound := e10InFn_spec (fun _ hx hl hhi => e10nKer64_spec Mathri.Exp10.F64.Inst.inst
      Mathri.Exp10.F64.Inst.instN hx hl hhi)
    (e10nKer64IR_Eval _) (accInE10_ir _ _)
    (accInE10_spec Mathri.Exp10.F64.Inst.instI Mathri.Exp2.F64.Inst.dataOK
      Mathri.Exp2.F64.Inst.linOK Mathri.TMD.exp10_in_tmd) Mathri.TMD.exp10_in_tmd _

end Mathri.Exp10.F64.IN.Gen
