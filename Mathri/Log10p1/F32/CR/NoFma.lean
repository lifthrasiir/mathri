/-
`mathri_log10p1f_cr_v` without FMA (docs/log1pf.md): the program of `Mathri.Log10p1.F32.CR.GenV` with every FMA a
product and a sum, around the slow program without FMA. What the SPMD versions of `mathri_log10p1f_cr` run on
x86 without FMA.
-/
module

public import Mathri.Log10p1.F32.CR.GenV
public import Mathri.Log10p1.F32.Inst

@[expose] public section

namespace Mathri.Log10p1.F32.CR.NoFma

/-- `mathri_log10p1f_cr_v` without FMA. -/
def fn : Mathri.IR.Fn1 := GenV.fnOf true Mathri.Log10p1.F32.Inst.crFn "log10p1f_cr_slow"

/-- **It is correctly rounded in every rounding mode**, under `Mathri.TMD.log10p1f_cell`. -/
theorem spec (m : Mathri.IR.Mode) : Log10p1Spec32RM m (fn.runM m) :=
  GenV.specOf true Mathri.Log10p1.F32.Inst.log10p1f_spec _ m

/-- `mathri_log10p1f_cr_v` without FMA in round-to-nearest, as the family promises. -/
def cr : CertifiedLog10p1fCR where
  fn := fn
  theorem_ := "Mathri.Log10p1.F32.CR.NoFma.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ log10p1Spec32CR_of_RM (spec .nearest)

end Mathri.Log10p1.F32.CR.NoFma
