/-
`mathri_cscf_cr` (docs/cscf.md): the binary32 `csc`, correctly rounded under `Mathri.TMD.cscf_cell`
(`Mathri.Special.Cot.F32.CR.Spec`), on the tables of `mathri_sinf_cr`; the directed modes run
`mathri_cscf_in`. `fn`, with FMA, has the fast path of `Mathri.Special.Cot.F32.CR.Front` before that program,
which is `fnNoFma`.
-/
module

public import Mathri.Special.Cot.F32.CR.Spec
public import Mathri.Special.Csc.Spec
public import Mathri.Special.Csc.F32.CR.Exc
import Mathri.Special.Csc.F32.CR.ExcCert
public import Mathri.Special.Csc.F32.CR.TMD
public import Mathri.Tan.F32.Inst
public import Mathri.Special.Cot.F32.CR.Front

@[expose] public section

namespace Mathri.Special.Csc.F32.CR.Gen

open Mathri.Special.Cot

theorem hF : Kind.csc.F = Mathri.Special.Csc.cscR := rfl

set_option maxRecDepth 100000 in
/-- The axiom, as the program's proof takes it. -/
theorem cells : Kind.csc.Cells Mathri.TMD.cscfCellNear :=
  ⟨by rw [hF]; exact Mathri.TMD.cscf_cell.1, by dsimp only; rw [hF]; exact Mathri.TMD.cscf_cell.2,
    by decide +kernel⟩

/-- The program without FMA: every input through the core. -/
def fnNoFma : Mathri.IR.Fn1 := crFn .csc Mathri.Sin.F32.CR.Gen.W Exc.X Exc.H "mathri_cscf_cr"

/-- **`mathri_cscf_cr` is correctly rounded.** -/
theorem specNoFma : Mathri.Special.Cot.PoleSpec32CR Mathri.Special.Csc.cscR fnNoFma.run :=
  hF ▸ crFn_pole rfl Mathri.Tan.F32.Inst.inst cells ExcCert.excOK ExcCert.hashOK _

/-- The correctly rounded function without FMA. -/
def noFma : Mathri.Special.Cot.CertifiedPolefCR Mathri.Special.Csc.cscR :=
  ⟨fnNoFma, "Mathri.Special.Csc.F32.CR.Gen.noFma", specNoFma⟩

/-- The program with FMA: the fast path, then `fnNoFma`. -/
def fn : Mathri.IR.Fn1 := Mathri.Special.Cot.frontCRFn .csc "cscf_cr_slow" fnNoFma "mathri_cscf_cr"

/-- **With FMA: correctly rounded.** -/
theorem spec : Mathri.Special.Cot.PoleSpec32CR Mathri.Special.Csc.cscR fn.run :=
  Mathri.Special.Cot.frontCR_pole (k := .csc) specNoFma _

/-- The correctly rounded function with FMA. -/
def certified : Mathri.Special.Cot.CertifiedPolefCR Mathri.Special.Csc.cscR :=
  ⟨fn, "Mathri.Special.Csc.F32.CR.Gen.certified", spec⟩

end Mathri.Special.Csc.F32.CR.Gen
