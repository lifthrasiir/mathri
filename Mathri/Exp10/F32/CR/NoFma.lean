/-
`mathri_exp10f_cr` without FMA (docs/exp10f.md): the program of `Mathri.Exp10.F32.CR.Gen` with a
fast path in front (`Mathri.Exp10.e10FastFn`) that runs its exceptions around its own kernel
`efKerIR`, so that the SPMD versions skip the special cases on most inputs. Every input gets the
result of `Mathri.Exp10.F32.CR.Gen.fn`; the hard inputs and the checks are those of `Gen`.
-/
module

public import Mathri.Exp10.F32.CR.Gen
public import Mathri.Exp10.F32.CR.FastSpec

@[expose] public section

namespace Mathri.Exp10.F32.CR.NoFma

open Mathri.Exp10 Mathri.Exp Mathri.CellPoly

/-- `mathri_exp10f_cr` without FMA. -/
def fn : Mathri.IR.Fn1 := e10FastFn (efKerIR Gen.E) Gen.E Gen.X Gen.H "mathri_exp10f_cr"

/-- **`mathri_exp10f_cr` without FMA is correctly rounded in every rounding mode**, under
`Mathri.TMD.exp10f_cell`. -/
theorem spec (m : Mathri.IR.Mode) : Exp10Spec32RM m (fn.runM m) :=
  e10FastFn_spec (fun m ux x => efKerIR_evalM_cp m Gen.E ux x) Gen.ok Gen.ok.kerOK
    Mathri.TMD.exp10f_cell Gen.hashOK _ m

/-- `mathri_exp10f_cr` without FMA in round-to-nearest, as the family promises
(`Mathri.Exp10.exp10f`). -/
def cr : CertifiedExp10fCR where
  fn := fn
  theorem_ := "Mathri.Exp10.F32.CR.NoFma.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ exp10Spec32CR_of_RM (spec .nearest)

end Mathri.Exp10.F32.CR.NoFma
