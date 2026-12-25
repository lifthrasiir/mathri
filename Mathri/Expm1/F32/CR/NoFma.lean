/-
`mathri_expm1f_cr` without FMA (docs/expm1f.md): in round-to-nearest the kernel in binary64 arithmetic
`Mathri.Expm1.wideEN` with a rounding test (`Mathri.Expm1.wideCRFn`), which needs no axiom; where the test
fails, outside its range and in the other rounding modes the program of `Mathri.Expm1.F32.CR.Gen`.
-/
module

public import Mathri.Exp2.F64.CR.QuickData
public import Mathri.Expm1.F32.CR.Gen
public import Mathri.Expm1.F32.NoFma.WideKer
public import Mathri.Expm1.F64.P9.Tail

@[expose] public section

namespace Mathri.Expm1.F32.CR.NoFma

open Mathri.Expm1

/-- `mathri_expm1f_cr` without FMA. -/
def fn : Mathri.IR.Fn1 := Mathri.Expm1.wideCRFn wideER (wideENIR Mathri.Exp2.F64.CR.QuickData.T512) Gen.fn
  "expm1f_cr_cell" "mathri_expm1f_cr"

/-- **`mathri_expm1f_cr` without FMA is correctly rounded in every rounding mode**, under
`Mathri.TMD.expm1f_cell`. -/
theorem spec (m : Mathri.IR.Mode) : Expm1Spec32RM m (fn.runM m) :=
  wideENCR_spec Mathri.Exp2.F64.CR.QuickData.tabOK Mathri.Expm1.F64.P9.Tail.tail512 Gen.spec _ _ m

/-- `mathri_expm1f_cr` without FMA in round-to-nearest, as the family promises (`Mathri.Expm1.expm1f`). -/
def cr : CertifiedExpm1fCR where
  fn := fn
  theorem_ := "Mathri.Expm1.F32.CR.NoFma.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ Mathri.Expm1.expm1Spec32CR_of_RM (spec .nearest)

end Mathri.Expm1.F32.CR.NoFma
