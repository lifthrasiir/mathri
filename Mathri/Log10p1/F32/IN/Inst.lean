/-
`mathri_log10p1f_in` (docs/log10p1f.md): the strict binary32 ends of `log10(1 + x)` in every
rounding mode, on the kernel, exceptions and checks of `mathri_log10p1f_cr`
(`Mathri.Log10p1.F32.CR.Gen`), under its axiom `Mathri.TMD.log10p1f_cell` and no other.
-/
module

public import Mathri.Log10p1.F32.IN.Spec
public import Mathri.Log10p1.F32.CR.Gen
public import Mathri.Log10p1.Promise
public import Mathri.Promise.AnyModeIn

@[expose] public section

namespace Mathri.Log10p1.F32.IN.Inst

open Mathri.Log10p1 Mathri.Log10p1.F32.CR.Gen
open Mathri.Asinh.F32.CR.CellPoly.Inst (atanhfW)

/-- `mathri_log10p1f_in`. -/
def fn : Mathri.IR.Fn1I := l1InFn atanhfW log10p1fE log10p1fH "mathri_log10p1f_in"

/-- **`mathri_log10p1f_in` keeps its promise in every rounding mode.** -/
theorem spec (m : Mathri.IR.Mode) : Log10p1Spec32In (fn.runM m) :=
  l1InFn_spec log10p1f_ok Mathri.TMD.log10p1f_cell log10p1f_hashOK _ m

/-- The enclosure, with and without FMA. -/
def certified : CertifiedLog10p1fIn where
  fn := fn
  theorem_ := "Mathri.Log10p1.F32.IN.Inst.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_log10p1f_in` in every rounding mode. -/
def any : AnyModeIn where
  F := log10p1fIn
  onRun f := Log10p1Spec32In f
  promise_iff f := by
    show Log10p1Spec32In f.run ↔ Log10p1Spec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Log10p1.F32.IN.Inst.certified"
  anyMode := spec
  theorem_ := "Mathri.Log10p1.F32.IN.Inst.spec"

end Mathri.Log10p1.F32.IN.Inst
