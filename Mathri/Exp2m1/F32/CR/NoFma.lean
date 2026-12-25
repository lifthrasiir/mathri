/-
`mathri_exp2m1f_cr` without FMA (docs/exp2m1f.md): in round-to-nearest the kernel in binary64 arithmetic
`Mathri.Exp2m1.wide2N` with a rounding test (`Mathri.Expm1.wideCRFn`), which needs no axiom; where the test
fails, outside its range and in the other rounding modes the program of `Mathri.Exp2m1.F32.CR.Gen`.
-/
module

public import Mathri.Exp2.F64.CR.QuickData
public import Mathri.Exp2m1.F32.CR.Gen
public import Mathri.Exp2m1.F32.NoFma.WideKer
public import Mathri.Expm1.F64.P9.Tail

@[expose] public section

namespace Mathri.Exp2m1.F32.CR.NoFma

open Mathri.Exp2m1

/-- `mathri_exp2m1f_cr` without FMA. -/
def fn : Mathri.IR.Fn1 := Mathri.Expm1.wideCRFn wide2R (wide2NIR Mathri.Exp2.F64.CR.QuickData.T512) Gen.fn
  "exp2m1f_cr_cell" "mathri_exp2m1f_cr"

/-- **`mathri_exp2m1f_cr` without FMA is correctly rounded in every rounding mode**, under
`Mathri.TMD.exp2m1f_cell`. -/
theorem spec (m : Mathri.IR.Mode) : Exp2m1Spec32RM m (fn.runM m) :=
  wide2NCR_spec Mathri.Exp2.F64.CR.QuickData.tabOK Mathri.Expm1.F64.P9.Tail.tail512 Gen.spec _ _ m

/-- `mathri_exp2m1f_cr` without FMA in round-to-nearest, as the family promises (`Mathri.Exp2m1.exp2m1f`). -/
def cr : CertifiedExp2m1fCR where
  fn := fn
  theorem_ := "Mathri.Exp2m1.F32.CR.NoFma.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ exp2m1Spec32CR_of_RM (spec .nearest)

end Mathri.Exp2m1.F32.CR.NoFma
