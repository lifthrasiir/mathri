/-
`mathri_log10p1f_cr` and `mathri_log10p1f_p0` (docs/log10p1f.md) with the division for `x < 0`
only (`Mathri.Log10p1.l1CrDFn`, `l1P0DFn`): the programs of `Mathri.Log10p1.F32.CR.Gen` and
`Mathri.Log10p1.F32.P0.Gen`, with their exceptions, checks and theorems.
-/
module

public import Mathri.Log10p1.F32.FnPos
public import Mathri.Log10p1.F32.CR.Gen
public import Mathri.Log10p1.Promise

@[expose] public section

namespace Mathri.Log10p1.F32.Inst

open Mathri.Asinh Mathri.Log10p1 Mathri.Log10p1.F32.CR.Gen
open Mathri.Asinh.F32.CR.CellPoly.Inst (atanhfW atanhf_words atanhf_poly)

/-- `mathri_log10p1f_cr`. -/
def crFn : Mathri.IR.Fn1 := l1CrDFn atanhfW log10p1fE log10p1fH "mathri_log10p1f_cr"

/-- **`mathri_log10p1f_cr` rounds `log10(1 + x)` in every rounding mode**, under
`Mathri.TMD.log10p1f_cell`. -/
theorem log10p1f_spec (m : Mathri.IR.Mode) : Log10p1Spec32RM m (crFn.runM m) :=
  l1CrDFn_spec log10p1f_ok Mathri.TMD.log10p1f_cell log10p1f_hashOK _ m

/-- `mathri_log10p1f_cr` in round-to-nearest, as the family promises. -/
def log10p1f_cr : CertifiedLog10p1fCR where
  fn := crFn
  theorem_ := "Mathri.Log10p1.F32.Inst.log10p1f_cr"
  sound := (funext crFn.runM_nearest : crFn.runM .nearest = crFn.run) ▸
    log10p1Spec32CR_of_RM (log10p1f_spec .nearest)

/-- `mathri_log10p1f_p0`. -/
def p0Fn : Mathri.IR.Fn1 := l1P0DFn atanhfW "mathri_log10p1f_p0"

/-- **`mathri_log10p1f_p0` is faithful in every rounding mode.** -/
theorem log10p1f_p0_any (m : Mathri.IR.Mode) : Log10p1Spec32 (p0Fn.runM m) 0 :=
  l1P0DFn_spec atanhf_words atanhf_poly _ m

/-- `mathri_log10p1f_p0` in round-to-nearest. -/
def log10p1f_p0 : CertifiedLog10p1f where
  fn := p0Fn
  p := 0
  theorem_ := "Mathri.Log10p1.F32.Inst.log10p1f_p0"
  sound := (funext p0Fn.runM_nearest : p0Fn.runM .nearest = p0Fn.run) ▸ log10p1f_p0_any .nearest

end Mathri.Log10p1.F32.Inst
