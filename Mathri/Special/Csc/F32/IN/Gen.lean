/-
`mathri_cscf_in` (docs/cscf.md): the strict enclosure of the binary32 `csc`, the ends of the binary64 of
`mathri_cscf_cr`, under the same axiom `Mathri.TMD.cscf_cell`. `fn`, with FMA, has the fast path of
`Mathri.Special.Cot.F32.CR.Front` before the program that takes the ends of that binary64, which is `fnNoFma`.
-/
module

public import Mathri.Special.Csc.F32.CR.Gen
import Mathri.Special.Csc.F32.CR.ExcCert

@[expose] public section

namespace Mathri.Special.Csc.F32.IN.Gen

open Mathri.Special.Cot Mathri.Special.Csc.F32

/-- The program without FMA: every input through the core. -/
def fnNoFma : Mathri.IR.Fn1I := inFn .csc Mathri.Sin.F32.CR.Gen.W CR.Exc.X CR.Exc.H "mathri_cscf_in"

/-- **`mathri_cscf_in` encloses strictly.** -/
theorem specNoFma : Mathri.Special.Cot.PoleSpec32In Mathri.Special.Csc.cscR fnNoFma.run :=
  CR.Gen.hF ▸ inFn_pole rfl Mathri.Tan.F32.Inst.inst CR.Gen.cells CR.ExcCert.excOK CR.ExcCert.hashOK _

/-- The interval version without FMA. -/
def noFma : Mathri.Special.Cot.CertifiedPolefIn Mathri.Special.Csc.cscR :=
  ⟨fnNoFma, "Mathri.Special.Csc.F32.IN.Gen.noFma", specNoFma⟩

/-- The program with FMA: the fast path, then `fnNoFma`. -/
def fn : Mathri.IR.Fn1I := Mathri.Special.Cot.frontInFn .csc "cscf_in_slow" fnNoFma "mathri_cscf_in"

/-- **With FMA: encloses strictly.** -/
theorem spec : Mathri.Special.Cot.PoleSpec32In Mathri.Special.Csc.cscR fn.run :=
  Mathri.Special.Cot.frontIn_pole (k := .csc) specNoFma _

/-- The interval version with FMA. -/
def certified : Mathri.Special.Cot.CertifiedPolefIn Mathri.Special.Csc.cscR :=
  ⟨fn, "Mathri.Special.Csc.F32.IN.Gen.certified", spec⟩

end Mathri.Special.Csc.F32.IN.Gen
