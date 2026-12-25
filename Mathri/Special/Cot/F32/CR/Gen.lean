/-
`mathri_cotf_cr` (docs/cotf.md): the binary32 `cot`, correctly rounded under `Mathri.TMD.cotf_cell`
(`Mathri.Special.Cot.F32.CR.Spec`), on the tables of `mathri_sinf_cr`. It has no FMA and serves both ladders;
the directed modes run `mathri_cotf_in`.
-/
module

public import Mathri.Special.Cot.F32.CR.Spec
public import Mathri.Special.Cot.Spec
public import Mathri.Special.Cot.F32.CR.Exc
import Mathri.Special.Cot.F32.CR.ExcCert
public import Mathri.Special.Cot.F32.CR.TMD
public import Mathri.Tan.F32.Inst

@[expose] public section

namespace Mathri.Special.Cot.F32.CR.Gen

open Mathri.Special.Cot

theorem hF : Kind.cot.F = Real.cot := funext fun x => (Real.cot_eq_cos_div_sin x).symm

set_option maxRecDepth 100000 in
/-- The axiom, as the program's proof takes it. -/
theorem cells : Kind.cot.Cells Mathri.TMD.cotfCellNear :=
  ⟨by rw [hF]; exact Mathri.TMD.cotf_cell.1, by dsimp only; rw [hF]; exact Mathri.TMD.cotf_cell.2,
    by decide +kernel⟩

/-- The program. -/
def fn : Mathri.IR.Fn1 := crFn .cot Mathri.Sin.F32.CR.Gen.W Exc.X Exc.H "mathri_cotf_cr"

/-- **`mathri_cotf_cr` is correctly rounded.** -/
theorem spec : Mathri.Special.Cot.PoleSpec32CR Real.cot fn.run := hF ▸ crFn_pole rfl Mathri.Tan.F32.Inst.inst cells ExcCert.excOK ExcCert.hashOK _

/-- The correctly rounded function. -/
def certified : Mathri.Special.Cot.CertifiedPolefCR Real.cot := ⟨fn, "Mathri.Special.Cot.F32.CR.Gen.certified", spec⟩

end Mathri.Special.Cot.F32.CR.Gen
