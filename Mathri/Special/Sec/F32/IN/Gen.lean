/-
`mathri_secf_in` (docs/secf.md): the strict enclosure of the binary32 `sec`, the ends of the binary64
of `mathri_secf_cr`, under the same axiom `Mathri.TMD.secf_cell`. It has no FMA.
-/
module

public import Mathri.Special.Sec.F32.CR.Gen
import Mathri.Special.Sec.F32.CR.ExcCert

@[expose] public section

namespace Mathri.Special.Sec.F32.IN.Gen

open Mathri.Special.Cot Mathri.Special.Sec Mathri.Special.Sec.F32

/-- The program. -/
def fn : Mathri.IR.Fn1I := inFn .sec Mathri.Sin.F32.CR.Gen.W CR.Exc.X CR.Exc.H "mathri_secf_in"

/-- **`mathri_secf_in` encloses strictly.** -/
theorem spec : SecSpec32In fn.run := inFn_sec Mathri.Tan.F32.Inst.inst CR.Gen.cells CR.ExcCert.excOK CR.ExcCert.hashOK _

/-- The interval version. -/
def certified : CertifiedSecfIn := ⟨fn, "Mathri.Special.Sec.F32.IN.Gen.certified", spec⟩

end Mathri.Special.Sec.F32.IN.Gen
