/-
`mathri_log1pf_cr_v` without FMA (docs/log1pf.md): the program of `Mathri.Log1p.F32.CR.GenV` with every FMA a
product and a sum, around the slow program without FMA. What the SPMD versions of `mathri_log1pf_cr` run on
x86 without FMA.
-/
module

public import Mathri.Log1p.F32.CR.GenV
public import Mathri.Log1p.F32.CR.Gen

@[expose] public section

namespace Mathri.Log1p.F32.CR.NoFma

/-- `mathri_log1pf_cr_v` without FMA. -/
def fn : Mathri.IR.Fn1 := GenV.fnOf true Mathri.Log1p.F32.CR.Gen.log1pfFn "log1pf_cr_slow"

/-- **It is correctly rounded in every rounding mode**, under `Mathri.TMD.log1pf_cell`. -/
theorem spec (m : Mathri.IR.Mode) : Log1pSpec32RM m (fn.runM m) :=
  GenV.specOf true Mathri.Log1p.F32.CR.Gen.log1pf_spec _ m

/-- `mathri_log1pf_cr_v` without FMA in round-to-nearest, as the family promises. -/
def cr : CertifiedLog1pfCR where
  fn := fn
  theorem_ := "Mathri.Log1p.F32.CR.NoFma.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ log1pSpec32CR_of_RM (spec .nearest)

end Mathri.Log1p.F32.CR.NoFma
