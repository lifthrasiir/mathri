/-
`mathri_exp2f_cr` without FMA (docs/exp2f.md): the program of `Mathri.Exp2.F32.CR.Gen` with a fast
path in front (`Mathri.Exp2.e2FastFn`) that runs its exceptions around its own kernel `e2KerIR`, so
that the SPMD versions skip the special cases on most inputs. Every input gets the result of
`Mathri.Exp2.F32.CR.Gen.fn`; the hard inputs and the checks are those of `Gen`.
-/
module

public import Mathri.Exp2.F32.CR.Gen
public import Mathri.Exp2.F32.CR.FastSpec
import Mathri.Exp2.F32.CR.CoreFma

@[expose] public section

namespace Mathri.Exp2.F32.CR.NoFma

open Mathri.Exp2

/-- `mathri_exp2f_cr` without FMA. -/
def fn : Mathri.IR.Fn1 := e2FastFn (e2KerIR Gen.W) Gen.W Gen.E Gen.H "mathri_exp2f_cr"

/-- **`mathri_exp2f_cr` without FMA is correctly rounded in every rounding mode**, under
`Mathri.TMD.exp2f_cell`. -/
theorem spec (m : Mathri.IR.Mode) : Exp2Spec32RM m (fn.runM m) :=
  e2FastFn_spec (fun m ux x => e2KerIR_evalM_cp m Gen.W ux x) Gen.ok Gen.ok.kerOK rfl
    Mathri.TMD.exp2f_cell Gen.hashOK _ m

/-- `mathri_exp2f_cr` without FMA in round-to-nearest, as the family promises
(`Mathri.Exp2.exp2f`). -/
def cr : CertifiedExp2fCR where
  fn := fn
  theorem_ := "Mathri.Exp2.F32.CR.NoFma.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ exp2Spec32CR_of_RM (spec .nearest)

end Mathri.Exp2.F32.CR.NoFma
