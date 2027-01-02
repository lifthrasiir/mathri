/-
`mathri_secf_cr` (docs/secf.md): the binary32 `sec`, correctly rounded under `Mathri.TMD.secf_cell`
(`Mathri.Special.Cot.F32.CR.Spec`), on the tables of `mathri_sinf_cr`; the directed modes run
`mathri_secf_in`. `fn`, with FMA, has the fast path of `Mathri.Special.Cot.F32.CR.Front` before that program,
which is `fnNoFma`.
-/
module

public import Mathri.Special.Sec.F32.CR.Spec
public import Mathri.Special.Cot.F32.CR.Spec
public import Mathri.Special.Sec.Spec
public import Mathri.Special.Sec.F32.CR.Exc
import Mathri.Special.Sec.F32.CR.ExcCert
public import Mathri.Special.Sec.F32.CR.TMD
public import Mathri.Tan.F32.Inst
public import Mathri.Special.Cot.F32.CR.Front

@[expose] public section

namespace Mathri.Special.Sec.F32.CR.Gen

open Mathri.Special.Cot Mathri.Special.Sec

theorem hF : Kind.sec.F = Mathri.Special.Sec.secR := rfl

set_option maxRecDepth 100000 in
/-- The axiom, as the program's proof takes it. -/
theorem cells : Kind.sec.Cells Mathri.TMD.secfCellNear :=
  ⟨by rw [hF]; exact Mathri.TMD.secf_cell, trivial, by decide +kernel⟩

/-- The program without FMA: every input through the core. -/
def fnNoFma : Mathri.IR.Fn1 := crFn .sec Mathri.Sin.F32.CR.Gen.W Exc.X Exc.H "mathri_secf_cr"

/-- **`mathri_secf_cr` is correctly rounded.** -/
theorem specNoFma : SecSpec32CR fnNoFma.run :=
  crFn_sec Mathri.Tan.F32.Inst.inst cells ExcCert.excOK ExcCert.hashOK _

/-- The correctly rounded function without FMA. -/
def noFma : CertifiedSecfCR := ⟨fnNoFma, "Mathri.Special.Sec.F32.CR.Gen.noFma", specNoFma⟩

/-- The program with FMA: the fast path, then `fnNoFma`. -/
def fn : Mathri.IR.Fn1 := Mathri.Special.Cot.frontCRFn .sec "secf_cr_slow" fnNoFma "mathri_secf_cr"

/-- **With FMA: correctly rounded.** -/
theorem spec : SecSpec32CR fn.run := Mathri.Special.Cot.frontCR_sec specNoFma _

/-- The correctly rounded function with FMA. -/
def certified : CertifiedSecfCR := ⟨fn, "Mathri.Special.Sec.F32.CR.Gen.certified", spec⟩

end Mathri.Special.Sec.F32.CR.Gen
