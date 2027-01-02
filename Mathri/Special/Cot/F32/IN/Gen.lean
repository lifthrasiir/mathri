/-
`mathri_cotf_in` (docs/cotf.md): the strict enclosure of the binary32 `cot`, the ends of the binary64 of
`mathri_cotf_cr`, under the same axiom `Mathri.TMD.cotf_cell`. `fn`, with FMA, has the fast path of
`Mathri.Special.Cot.F32.CR.Front` before the program that takes the ends of that binary64, which is `fnNoFma`.
-/
module

public import Mathri.Special.Cot.F32.CR.Gen
import Mathri.Special.Cot.F32.CR.ExcCert

@[expose] public section

namespace Mathri.Special.Cot.F32.IN.Gen

open Mathri.Special.Cot Mathri.Special.Cot.F32

/-- The program without FMA: every input through the core. -/
def fnNoFma : Mathri.IR.Fn1I := inFn .cot Mathri.Sin.F32.CR.Gen.W CR.Exc.X CR.Exc.H "mathri_cotf_in"

/-- **`mathri_cotf_in` encloses strictly.** -/
theorem specNoFma : Mathri.Special.Cot.PoleSpec32In Real.cot fnNoFma.run :=
  CR.Gen.hF ▸ inFn_pole rfl Mathri.Tan.F32.Inst.inst CR.Gen.cells CR.ExcCert.excOK CR.ExcCert.hashOK _

/-- The interval version without FMA. -/
def noFma : Mathri.Special.Cot.CertifiedPolefIn Real.cot :=
  ⟨fnNoFma, "Mathri.Special.Cot.F32.IN.Gen.noFma", specNoFma⟩

/-- The program with FMA: the fast path, then `fnNoFma`. -/
def fn : Mathri.IR.Fn1I := Mathri.Special.Cot.frontInFn .cot "cotf_in_slow" fnNoFma "mathri_cotf_in"

/-- **With FMA: encloses strictly.** -/
theorem spec : Mathri.Special.Cot.PoleSpec32In Real.cot fn.run :=
  CR.Gen.hF ▸ Mathri.Special.Cot.frontIn_pole (k := .cot) (CR.Gen.hF.symm ▸ specNoFma) _

/-- The interval version with FMA. -/
def certified : Mathri.Special.Cot.CertifiedPolefIn Real.cot :=
  ⟨fn, "Mathri.Special.Cot.F32.IN.Gen.certified", spec⟩

end Mathri.Special.Cot.F32.IN.Gen
