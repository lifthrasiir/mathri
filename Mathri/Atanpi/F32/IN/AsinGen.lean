/-
`mathri_asinpif_in`, the strict enclosure of `asinpi x = arcsin(x)/π` in every rounding mode under
the axiom of `mathri_asinpif_cr`, `Mathri.TMD.asinpif_cell` (`Mathri.Atanpi.aspInFn_spec`): the
kernel of `mathri_asinpif_cr` (`Mathri.Atanpi.F32.CR.AsinGen`) with its exceptions, signed, inside
the interval shell of `Mathri.Atanpi.F32.IN.AsinFn`. The C runs it without the rounding-mode guard
(`Mathri.Registry.anyModesIn`).
-/
module

public import Mathri.Atanpi.F32.IN.AsinSpec
public import Mathri.Atanpi.F32.CR.AsinGen
public import Mathri.Promise.AnyModeIn
public import Mathri.Atanpi.Promise

@[expose] public section

namespace Mathri.Atanpi.F32.IN.AsinGen

open Mathri.Atanpi Mathri.CellPoly Mathri.Atanpi.F32.CR.AsinData

/-- The exceptions of `mathri_asinpif_cr`, and the positive words of its negative exceptions
`0xb3f3b47b`, `0xb64365e8` and `0xbd82ffe0`, whose kernel result is on the end of their cell in
some mode: the centres of the cells, as those of the negative words. -/
def E : List (ℕ × ℕ) := X ++ [
  (0x33f3b47b, 0x3e6364b7b8000000),
  (0x364365e8, 0x3eaf193bc8000000),
  (0x3d82ffe0, 0x3f94dd0be8000000)]

/-- The perfect hash of the listed words (`tools/exhash.py`). -/
def H : Mathri.IR.ExHash := ⟨0xbdb82d83#32, 3⟩

set_option maxRecDepth 100000 in
theorem hashOK : cpHashOK H E = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The exceptions of `mathri_asinpif_in` hold a binary64 strictly inside their cell. -/
theorem excOK : oddExcOKS [] E Mathri.TMD.asinpifCellNear 0x3f800000 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The kernel's results at the hard inputs, in every mode, lie strictly inside their cell. -/
theorem hardOK : oddHardOKS Mathri.TMD.asinpifCellNear E hard = true := by decide +kernel

/-- `mathri_asinpif_in`. -/
def fn : Mathri.IR.Fn1I :=
  aspInFn Mathri.Atan.F32.CR.CellPoly.AsinGen.W E H "mathri_asinpif_in"

/-- **`mathri_asinpif_in` keeps its promise in every rounding mode.** -/
theorem spec (m : Mathri.IR.Mode) : AsinpiSpec32In (fn.runM m) :=
  aspInFn_spec Mathri.Atanpi.F32.CR.AsinGen.ok Mathri.TMD.asinpif_cell excOK hardOK hashOK _ m

/-- The enclosure. -/
def certified : CertifiedAsinpifIn where
  fn := fn
  theorem_ := "Mathri.Atanpi.F32.IN.AsinGen.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_asinpif_in` in every rounding mode. -/
def any : AnyModeIn where
  F := asinpifIn
  onRun f := AsinpiSpec32In f
  promise_iff f := by
    show AsinpiSpec32In f.run ↔ AsinpiSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Atanpi.F32.IN.AsinGen.certified"
  anyMode := spec
  theorem_ := "Mathri.Atanpi.F32.IN.AsinGen.spec"

end Mathri.Atanpi.F32.IN.AsinGen
