/-
`mathri_dawsonf_in`, the strict enclosure of Dawson's integral in every rounding mode under the axiom
of `mathri_dawsonf_cr`, `Mathri.TMD.dawsonf_cell` (`Mathri.Special.Dawson.inFn_spec`), with the same kernel and
exceptions. The program has no FMA and runs without the rounding-mode guard.
-/
module

public import Mathri.Special.Dawson.F32.IN.Spec
public import Mathri.Special.Dawson.F32.CR.Gen
public import Mathri.Promise.AnyModeIn

@[expose] public section

namespace Mathri.Special.Dawson.F32.IN.Gen

open Mathri.Special.Dawson

/-- `mathri_dawsonf_in`. -/
def fn : Mathri.IR.Fn1I := inFn CR.Gen.X CR.Gen.H "mathri_dawsonf_in"

/-- **`mathri_dawsonf_in` keeps its promise in every rounding mode.** -/
theorem spec (m : Mathri.IR.Mode) : DawsonSpec32In (fn.runM m) :=
  inFn_spec CR.Gen.ok Mathri.TMD.dawsonf_cell CR.Gen.hashOK _ m

/-- The enclosure. -/
def certified : CertifiedDawsonfIn where
  fn := fn
  theorem_ := "Mathri.Special.Dawson.F32.IN.Gen.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_dawsonf_in` in every rounding mode. -/
def any : AnyModeIn where
  F := dawsonfIn
  onRun f := DawsonSpec32In f
  promise_iff f := by
    show DawsonSpec32In f.run ↔ DawsonSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Special.Dawson.F32.IN.Gen.certified"
  anyMode := spec
  theorem_ := "Mathri.Special.Dawson.F32.IN.Gen.spec"

end Mathri.Special.Dawson.F32.IN.Gen
