/-
`mathri_exp10m1f_cr_vec`: `mathri_exp10m1f_cr` with FMA (`Mathri.Exp10m1.F32.CR.GenTab`) with its slow path printed in place
(`Mathri.FastM.tabAnyFn`), not as a cold call, which SPMD code makes lane by lane. The SPMD versions of
`mathri_exp10m1f_cr` run it: the table for a vector within the kernel's range, vector code of the older program too
for one with a lane outside. Correctly rounded in every rounding mode, as `GenTab.cr`.
-/
module

public import Mathri.Exp10m1.F32.CR.GenTab
public import Mathri.Exp2.F32.AnyMode.TabAny

@[expose] public section

namespace Mathri.Exp10m1.F32.CR.GenVec

open Mathri.IR Mathri.FastM Mathri.Exp10m1

def fn : Fn1 := tabAnyFn Tab.range Tab.kIR Mathri.Exp10m1.F32.CR.Gen.fn "exp10m1f_cr_rest" "mathri_exp10m1f_cr_vec"

theorem spec (m : Mode) : Exp10m1Spec32RM m (fn.runM m) := by
  rw [show fn.runM m = GenTab.fn.runM m from tabAnyFn_eq m (Tab.kIR_evalM m) _ _ _ _]
  exact GenTab.spec m

def cr : Mathri.Exp10m1.CertifiedExp10m1fCR where
  fn := fn
  theorem_ := "Mathri.Exp10m1.F32.CR.GenVec.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ Mathri.Exp10m1.x1Spec32CR_of_RM (spec .nearest)

end Mathri.Exp10m1.F32.CR.GenVec
