/-
`mathri_log1pf_in` (docs/log1pf.md): the strict binary32 ends of `log(1 + x)` in every rounding
mode, on the kernel, exceptions and checks of `mathri_log1pf_cr` (`Mathri.Log1p.F32.CR.Gen`), under
its axiom `Mathri.TMD.log1pf_cell` and no other.
-/
module

public import Mathri.Log1p.F32.IN.Spec
public import Mathri.Log1p.F32.CR.Gen
public import Mathri.Log1p.Promise
public import Mathri.Promise.AnyModeIn

@[expose] public section

namespace Mathri.Log1p.F32.IN.Inst

open Mathri.Log1p Mathri.Log1p.F32.CR.Gen
open Mathri.Asinh.F32.CR.CellPoly.Inst (atanhfW)

/-- `mathri_log1pf_in`. -/
def fn : Mathri.IR.Fn1I := lpInFn atanhfW log1pfE log1pfH "mathri_log1pf_in"

/-- **`mathri_log1pf_in` keeps its promise in every rounding mode.** -/
theorem spec (m : Mathri.IR.Mode) : Log1pSpec32In (fn.runM m) :=
  lpInFn_spec log1pf_ok Mathri.TMD.log1pf_cell log1pf_hashOK _ m

/-- The enclosure, with and without FMA. -/
def certified : CertifiedLog1pfIn where
  fn := fn
  theorem_ := "Mathri.Log1p.F32.IN.Inst.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_log1pf_in` in every rounding mode. -/
def any : AnyModeIn where
  F := log1pfIn
  onRun f := Log1pSpec32In f
  promise_iff f := by
    show Log1pSpec32In f.run ↔ Log1pSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Log1p.F32.IN.Inst.certified"
  anyMode := spec
  theorem_ := "Mathri.Log1p.F32.IN.Inst.spec"

end Mathri.Log1p.F32.IN.Inst
