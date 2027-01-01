/-
`mathri_expm1f_cr_vec`: `mathri_expm1f_cr` with FMA (`Mathri.Expm1.F32.CR.GenTab`) with its slow path printed in place
(`Mathri.FastM.tabAnyFn`), not as a cold call, which SPMD code makes lane by lane. The SPMD versions of
`mathri_expm1f_cr` run it: the table for a vector within the kernel's range, vector code of the older program too
for one with a lane outside. Correctly rounded in every rounding mode, as `GenTab.cr`.
-/
module

public import Mathri.Expm1.F32.CR.GenTab
public import Mathri.Exp2.F32.AnyMode.TabAny

@[expose] public section

namespace Mathri.Expm1.F32.CR.GenVec

open Mathri.IR Mathri.FastM Mathri.Expm1

def fn : Fn1 := tabAnyFn Tab.range Tab.kIR Mathri.Expm1.F32.CR.GenFma.fn "expm1f_cr_rest" "mathri_expm1f_cr_vec"

theorem spec (m : Mode) : Expm1Spec32RM m (fn.runM m) := by
  rw [show fn.runM m = GenTab.fn.runM m from tabAnyFn_eq m (Tab.kIR_evalM m) _ _ _ _]
  exact GenTab.spec m

def cr : Mathri.Expm1.CertifiedExpm1fCR where
  fn := fn
  theorem_ := "Mathri.Expm1.F32.CR.GenVec.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ Mathri.Expm1.expm1Spec32CR_of_RM (spec .nearest)

end Mathri.Expm1.F32.CR.GenVec
