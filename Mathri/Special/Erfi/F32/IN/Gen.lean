/-
`mathri_erfif_in` (docs/erfif.md), the strict enclosure of `erfi x` in every rounding mode under the
axiom of `mathri_erfif_cr`, `Mathri.TMD.erfif_cell`: its kernel and its exceptions
(`Mathri.Special.Erfi.F32.CR.Gen`) in the interval program `Mathri.Special.Erfi.erfiInFn`. The C runs it without the
rounding-mode guard (`anyModesIn`). No FMA: it serves both kinds of targets.
-/
module

public import Mathri.Special.Erfi.F32.CR.Gen
public import Mathri.Promise.AnyModeIn

@[expose] public section

namespace Mathri.Special.Erfi.F32.IN.Gen

open Mathri.Special.Erfi
open Mathri.Exp2.F64.AnyMode.Data (T512)

/-- `mathri_erfif_in`. -/
def fn : Mathri.IR.Fn1I :=
  erfiInFn T512 F32.Data.smallQ F32.Data.words CR.Exc.X CR.Exc.H "mathri_erfif_in"

/-- **`mathri_erfif_in` keeps its promise in every rounding mode**, under `Mathri.TMD.erfif_cell`. -/
theorem spec (m : Mathri.IR.Mode) : ErfiSpec32In (fn.runM m) := by
  rw [show fn.runM m = _ from funext (erfiInFn_runM m T512 _ _ CR.Gen.hashOK _)]
  exact erfiInF_spec CR.Gen.ok Mathri.TMD.erfif_cell m

/-- The enclosure. -/
def certified : CertifiedErfifIn where
  fn := fn
  theorem_ := "Mathri.Special.Erfi.F32.IN.Gen.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_erfif_in` in every rounding mode. -/
def any : AnyModeIn where
  F := erfifIn
  onRun f := ErfiSpec32In f
  promise_iff f := by
    show ErfiSpec32In f.run ↔ ErfiSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Special.Erfi.F32.IN.Gen.certified"
  anyMode := spec
  theorem_ := "Mathri.Special.Erfi.F32.IN.Gen.spec"

end Mathri.Special.Erfi.F32.IN.Gen
