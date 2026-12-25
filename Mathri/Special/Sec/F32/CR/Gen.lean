/-
`mathri_secf_cr` (docs/secf.md): the binary32 `sec`, correctly rounded under `Mathri.TMD.secf_cell`
(`Mathri.Special.Cot.F32.CR.Spec`), on the tables of `mathri_sinf_cr`. It has no FMA and serves both ladders;
the directed modes run `mathri_secf_in`.
-/
module

public import Mathri.Special.Sec.F32.CR.Spec
public import Mathri.Special.Cot.F32.CR.Spec
public import Mathri.Special.Sec.Spec
public import Mathri.Special.Sec.F32.CR.Exc
import Mathri.Special.Sec.F32.CR.ExcCert
public import Mathri.Special.Sec.F32.CR.TMD
public import Mathri.Tan.F32.Inst

@[expose] public section

namespace Mathri.Special.Sec.F32.CR.Gen

open Mathri.Special.Cot Mathri.Special.Sec

theorem hF : Kind.sec.F = Mathri.Special.Sec.secR := rfl

set_option maxRecDepth 100000 in
/-- The axiom, as the program's proof takes it. -/
theorem cells : Kind.sec.Cells Mathri.TMD.secfCellNear :=
  ⟨by rw [hF]; exact Mathri.TMD.secf_cell, trivial, by decide +kernel⟩

/-- The program. -/
def fn : Mathri.IR.Fn1 := crFn .sec Mathri.Sin.F32.CR.Gen.W Exc.X Exc.H "mathri_secf_cr"

/-- **`mathri_secf_cr` is correctly rounded.** -/
theorem spec : SecSpec32CR fn.run := crFn_sec Mathri.Tan.F32.Inst.inst cells ExcCert.excOK ExcCert.hashOK _

/-- The correctly rounded function. -/
def certified : CertifiedSecfCR := ⟨fn, "Mathri.Special.Sec.F32.CR.Gen.certified", spec⟩

end Mathri.Special.Sec.F32.CR.Gen
