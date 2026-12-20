/-
`mathri_exp10m1f_in`, the strict enclosure of `10^x - 1` in every rounding mode under the axiom of
`mathri_exp10m1f_cr`, `Mathri.TMD.exp10m1f_cell` (`Mathri.Exp10m1.x1InFn_spec`): the kernel and
the exceptions of `mathri_exp10m1f_cr` (`Mathri.Exp10m1.F32.CR.Gen`, checked there) inside the
interval shell of the binary32 `b^x - 1` functions. The program has no FMA: it serves both ladders.
The C runs it without the rounding-mode guard (`Mathri.Registry.anyModesIn`).
-/
module

public import Mathri.Exp10m1.F32.IN.Spec
public import Mathri.Exp10m1.F32.CR.Gen
public import Mathri.Promise.AnyModeIn
public import Mathri.Exp10m1.Promise

@[expose] public section

namespace Mathri.Exp10m1.F32.IN.Gen

open Mathri.Exp10m1 Mathri.Exp10m1.F32.Data

/-- `mathri_exp10m1f_in`. -/
def fn : Mathri.IR.Fn1I := x1InFn W CR.Gen.X CR.Gen.H "mathri_exp10m1f_in"

/-- **`mathri_exp10m1f_in` keeps its promise in every rounding mode.** -/
theorem spec (m : Mathri.IR.Mode) : Exp10m1Spec32In (fn.runM m) :=
  x1InFn_spec CR.Gen.ok Mathri.TMD.exp10m1f_cell CR.Gen.hashOK _ m

/-- The enclosure. -/
def certified : CertifiedExp10m1fIn where
  fn := fn
  theorem_ := "Mathri.Exp10m1.F32.IN.Gen.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_exp10m1f_in` in every rounding mode. -/
def any : AnyModeIn where
  F := exp10m1fIn
  onRun f := Exp10m1Spec32In f
  promise_iff f := by
    show Exp10m1Spec32In f.run ↔ Exp10m1Spec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Exp10m1.F32.IN.Gen.certified"
  anyMode := spec
  theorem_ := "Mathri.Exp10m1.F32.IN.Gen.spec"

end Mathri.Exp10m1.F32.IN.Gen
