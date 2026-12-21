/-
`mathri_acospif_in`, the strict enclosure of `acospi x = arccos(x)/π` in every rounding mode under
the axiom of `mathri_acospif_cr`, `Mathri.TMD.acospif_cell` (`Mathri.Atanpi.aqpInFn_spec`): the
kernel of `mathri_acospif_cr` (`Mathri.Atanpi.F32.CR.AcosGen`) with its exceptions inside the
interval shell of `Mathri.Atanpi.F32.IN.AcosFn`. The C runs it without the rounding-mode guard
(`Mathri.Registry.anyModesIn`).
-/
module

public import Mathri.Atanpi.F32.IN.AcosSpec
public import Mathri.Atanpi.F32.CR.AcosGen
public import Mathri.Promise.AnyModeIn
public import Mathri.Atanpi.Promise

@[expose] public section

namespace Mathri.Atanpi.F32.IN.AcosGen

open Mathri.Atanpi Mathri.CellPoly Mathri.Atanpi.F32.CR.AcosData

/-- The exceptions of `mathri_acospif_cr`, and the hard inputs `0x36fce5f1`, `0x3976b694` and
`0xbad51373`, whose kernel result is on the end of their cell in some mode: the centres of the
cells. -/
def E : List (ℕ × ℕ) := X ++ [
  (0x36fce5f1, 0x3fdffff5e8000000),
  (0x3976b694, 0x3fdffec5e8000000),
  (0xbad51373, 0x3fe0043d28000000)]

/-- The perfect hash of the listed words (`tools/exhash.py`). -/
def H : Mathri.IR.ExHash := ⟨0x1ea1fc15#32, 3⟩

set_option maxRecDepth 100000 in
theorem hashOK : cpHashOK H E = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The exceptions of `mathri_acospif_in` hold a binary64 strictly inside their cell. -/
theorem excOK : posExcOKS E Mathri.TMD.acospifCellNear = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The kernel's results at the hard inputs, in every mode, lie strictly inside their cell. -/
theorem hardOK : posHardOKS Mathri.TMD.acospifCellNear E hard = true := by decide +kernel

/-- `mathri_acospif_in`. -/
def fn : Mathri.IR.Fn1I :=
  aqpInFn Mathri.Atan.F32.CR.CellPoly.AcosGen.W Mathri.Atan.F32.CR.CellPoly.AcosGen.Tn E H
    "mathri_acospif_in"

/-- **`mathri_acospif_in` keeps its promise in every rounding mode.** -/
theorem spec (m : Mathri.IR.Mode) : AcospiSpec32In (fn.runM m) :=
  aqpInFn_spec Mathri.Atanpi.F32.CR.AcosGen.ok Mathri.TMD.acospif_cell excOK hardOK hashOK _ m

/-- The enclosure. -/
def certified : CertifiedAcospifIn where
  fn := fn
  theorem_ := "Mathri.Atanpi.F32.IN.AcosGen.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_acospif_in` in every rounding mode. -/
def any : AnyModeIn where
  F := acospifIn
  onRun f := AcospiSpec32In f
  promise_iff f := by
    show AcospiSpec32In f.run ↔ AcospiSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Atanpi.F32.IN.AcosGen.certified"
  anyMode := spec
  theorem_ := "Mathri.Atanpi.F32.IN.AcosGen.spec"

end Mathri.Atanpi.F32.IN.AcosGen
