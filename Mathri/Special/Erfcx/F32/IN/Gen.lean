/-
`mathri_erfcxf_in`, the strict enclosure of `erfcx x` in every rounding mode under the axiom of
`mathri_erfcxf_cr`, `Mathri.TMD.erfcxf_cell` (`Mathri.Special.Erfcx.inFn_spec`), with the same kernel and
exceptions. The program has no FMA and runs without the rounding-mode guard.
-/
module

public import Mathri.Special.Erfcx.F32.IN.Spec
public import Mathri.Special.Erfcx.F32.CR.Gen
public import Mathri.Promise.AnyModeIn

@[expose] public section

namespace Mathri.Special.Erfcx.F32.IN.Gen

open Mathri.Special.Erfcx Mathri.Erfc.F32.Data
open Mathri.Exp2.F64.AnyMode.Data (T512)

/-- `mathri_erfcxf_in`. -/
def fn : Mathri.IR.Fn1I :=
  inFn Mathri.Erf.F32.Data.words T512 words CR.Gen.X CR.Gen.H "mathri_erfcxf_in"

/-- **`mathri_erfcxf_in` keeps its promise in every rounding mode.** -/
theorem spec (m : Mathri.IR.Mode) : ErfcxSpec32In (fn.runM m) :=
  inFn_spec CR.Gen.ok Mathri.TMD.erfcxf_cell CR.Gen.hashOK _ m

/-- The enclosure. -/
def certified : CertifiedErfcxfIn where
  fn := fn
  theorem_ := "Mathri.Special.Erfcx.F32.IN.Gen.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_erfcxf_in` in every rounding mode. -/
def any : AnyModeIn where
  F := erfcxfIn
  onRun f := ErfcxSpec32In f
  promise_iff f := by
    show ErfcxSpec32In f.run ↔ ErfcxSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Special.Erfcx.F32.IN.Gen.certified"
  anyMode := spec
  theorem_ := "Mathri.Special.Erfcx.F32.IN.Gen.spec"

end Mathri.Special.Erfcx.F32.IN.Gen
