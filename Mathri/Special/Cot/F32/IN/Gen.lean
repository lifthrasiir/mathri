/-
`mathri_cotf_in` (docs/cotf.md): the strict enclosure of the binary32 `cot`, the ends of the binary64
of `mathri_cotf_cr`, under the same axiom `Mathri.TMD.cotf_cell`. It has no FMA.
-/
module

public import Mathri.Special.Cot.F32.CR.Gen
import Mathri.Special.Cot.F32.CR.ExcCert

@[expose] public section

namespace Mathri.Special.Cot.F32.IN.Gen

open Mathri.Special.Cot Mathri.Special.Cot.F32

/-- The program. -/
def fn : Mathri.IR.Fn1I := inFn .cot Mathri.Sin.F32.CR.Gen.W CR.Exc.X CR.Exc.H "mathri_cotf_in"

/-- **`mathri_cotf_in` encloses strictly.** -/
theorem spec : Mathri.Special.Cot.PoleSpec32In Real.cot fn.run := CR.Gen.hF ▸ inFn_pole rfl Mathri.Tan.F32.Inst.inst CR.Gen.cells CR.ExcCert.excOK CR.ExcCert.hashOK _

/-- The interval version. -/
def certified : Mathri.Special.Cot.CertifiedPolefIn Real.cot := ⟨fn, "Mathri.Special.Cot.F32.IN.Gen.certified", spec⟩

end Mathri.Special.Cot.F32.IN.Gen
