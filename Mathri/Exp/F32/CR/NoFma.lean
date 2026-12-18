/-
`mathri_expf_cr` without FMA (docs/expf.md): the program of `Mathri.Exp.F32.CR.Gen` with a fast
path in front (`Mathri.Exp.efFastFn`) that runs its own kernel `efKerIR`, so that the SPMD
versions skip the special cases and the exceptions' lookup on most inputs. Every input gets the
result of `Mathri.Exp.F32.CR.Gen.fn`; the hard inputs and the checks are those of `Gen`.
-/
module

public import Mathri.Exp.F32.CR.Gen
public import Mathri.Exp.F32.CR.FastSpec

@[expose] public section

namespace Mathri.Exp.F32.CR.NoFma

open Mathri.Exp Mathri.CellPoly

set_option maxRecDepth 100000 in
theorem cover : efFastCover Mathri.TMD.expfCellNear Gen.hard = true := by decide +kernel

theorem fastOK : EfFastOK (fun m => efKerM m Gen.E) Mathri.TMD.expfCellNear Gen.hard where
  ker m _ hx hlo hhi := efCPKer_exp m Gen.ok.inst Gen.ok.red Gen.ok.poly hx hlo hhi
  cover := cover
  hardOK := Gen.hardOK
  hardEval m := Gen.hardEval m

/-- `mathri_expf_cr` without FMA. -/
def fn : Mathri.IR.Fn1 := efFastFn (efKerIR Gen.E) Gen.E Gen.X Gen.H "mathri_expf_cr"

/-- **`mathri_expf_cr` without FMA is correctly rounded in every rounding mode**, under
`Mathri.TMD.expf_cell`. -/
theorem spec (m : Mathri.IR.Mode) : ExpSpec32RM m (fn.runM m) :=
  efFastFn_spec (fun m ux x => efKerIR_evalM_cp m Gen.E ux x) Gen.ok fastOK Mathri.TMD.expf_cell
    Gen.hashOK _ m

/-- `mathri_expf_cr` without FMA in round-to-nearest, as the family promises (`Mathri.Exp.expf`). -/
def cr : CertifiedExpfCR where
  fn := fn
  theorem_ := "Mathri.Exp.F32.CR.NoFma.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ expSpec32CR_of_RM (spec .nearest)

end Mathri.Exp.F32.CR.NoFma
