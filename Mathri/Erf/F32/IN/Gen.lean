/-
`mathri_erff_in`, the strict enclosure of `erf x` in every rounding mode under the axiom of
`mathri_erff_cr`, `Mathri.TMD.erff_cell` (`Mathri.Erf.erfInFn_spec`): the kernel of
`mathri_erff_cr` (`Mathri.Erf.F32.CR.GenFma` with FMA, `Mathri.Erf.F32.CR.Gen` without) with the
sign of `x`, and the 14 exceptions of `_cr` (`Mathri.Erf.F32.CR.Gen.X`), inside the interval shell
`Mathri.Erf.erfInFn`, the ends of its binary64 by one comparison and two selects
(`Mathri.F32.tail2IR`). The C runs it without the rounding-mode guard
(`Mathri.Registry.anyModesIn`).
-/
module

public import Mathri.Erf.F32.IN.CellSpec
public import Mathri.Erf.F32.CR.GenFma
public import Mathri.Promise.AnyModeIn
public import Mathri.Erf.Promise

@[expose] public section

namespace Mathri.Erf.F32.IN.Gen

open Mathri.Erf Mathri.Erf.F32.Data

/-- `mathri_erff_in` with FMA. -/
def fn : Mathri.IR.Fn1I := erfInFmaFn words CR.Gen.X CR.Gen.H "mathri_erff_in"

/-- **`mathri_erff_in` with FMA keeps its promise in every rounding mode.** -/
theorem spec (m : Mathri.IR.Mode) : ErfSpec32In (fn.runM m) :=
  erfInFn_spec Mathri.Erf.hornerFM_HornerErr CR.GenFma.ok Mathri.TMD.erff_cell CR.Gen.hashOK
    (fun m ux x => by rw [erfSgnFIR_evalM]; rfl) _ m

/-- `mathri_erff_in` without FMA. -/
def fnNoFma : Mathri.IR.Fn1I := erfInNfFn words CR.Gen.X CR.Gen.H "mathri_erff_in"

/-- **`mathri_erff_in` without FMA keeps its promise in every rounding mode.** -/
theorem specNoFma (m : Mathri.IR.Mode) : ErfSpec32In (fnNoFma.runM m) :=
  erfInFn_spec Mathri.Erf.hornerM_HornerErr CR.Gen.ok Mathri.TMD.erff_cell CR.Gen.hashOK
    (fun m ux x => by rw [erfSgnIR_evalM]; rfl) _ m

/-- The enclosure with FMA. -/
def certified : CertifiedErffIn where
  fn := fn
  theorem_ := "Mathri.Erf.F32.IN.Gen.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- The enclosure without FMA. -/
def noFma : CertifiedErffIn where
  fn := fnNoFma
  theorem_ := "Mathri.Erf.F32.IN.Gen.noFma"
  sound := fnNoFma.runM_nearest ▸ specNoFma .nearest

/-- `mathri_erff_in` with FMA in every rounding mode. -/
def any : AnyModeIn where
  F := erffIn
  onRun f := ErfSpec32In f
  promise_iff f := by
    show ErfSpec32In f.run ↔ ErfSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Erf.F32.IN.Gen.certified"
  anyMode := spec
  theorem_ := "Mathri.Erf.F32.IN.Gen.spec"

/-- `mathri_erff_in` without FMA in every rounding mode. -/
def anyNoFma : AnyModeIn where
  F := erffIn
  onRun f := ErfSpec32In f
  promise_iff f := by
    show ErfSpec32In f.run ↔ ErfSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fnNoFma
  implThm := "Mathri.Erf.F32.IN.Gen.noFma"
  anyMode := specNoFma
  theorem_ := "Mathri.Erf.F32.IN.Gen.specNoFma"

end Mathri.Erf.F32.IN.Gen
