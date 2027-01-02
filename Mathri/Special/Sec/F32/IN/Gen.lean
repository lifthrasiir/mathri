/-
`mathri_secf_in` (docs/secf.md): the strict enclosure of the binary32 `sec`, the ends of the binary64 of
`mathri_secf_cr`, under the same axiom `Mathri.TMD.secf_cell`. `fn`, with FMA, has the fast path of
`Mathri.Special.Cot.F32.CR.Front` before the program that takes the ends of that binary64, which is `fnNoFma`.
-/
module

public import Mathri.Special.Sec.F32.CR.Gen
import Mathri.Special.Sec.F32.CR.ExcCert

@[expose] public section

namespace Mathri.Special.Sec.F32.IN.Gen

open Mathri.Special.Cot Mathri.Special.Sec Mathri.Special.Sec.F32

/-- The program without FMA: every input through the core. -/
def fnNoFma : Mathri.IR.Fn1I := inFn .sec Mathri.Sin.F32.CR.Gen.W CR.Exc.X CR.Exc.H "mathri_secf_in"

/-- **`mathri_secf_in` encloses strictly.** -/
theorem specNoFma : SecSpec32In fnNoFma.run :=
  inFn_sec Mathri.Tan.F32.Inst.inst CR.Gen.cells CR.ExcCert.excOK CR.ExcCert.hashOK _

/-- The interval version without FMA. -/
def noFma : CertifiedSecfIn := ⟨fnNoFma, "Mathri.Special.Sec.F32.IN.Gen.noFma", specNoFma⟩

/-- The program with FMA: the fast path, then `fnNoFma`. -/
def fn : Mathri.IR.Fn1I := Mathri.Special.Cot.frontInFn .sec "secf_in_slow" fnNoFma "mathri_secf_in"

/-- **With FMA: encloses strictly.** -/
theorem spec : SecSpec32In fn.run := Mathri.Special.Cot.frontIn_sec specNoFma _

/-- The interval version with FMA. -/
def certified : CertifiedSecfIn := ⟨fn, "Mathri.Special.Sec.F32.IN.Gen.certified", spec⟩

end Mathri.Special.Sec.F32.IN.Gen
