/-
`mathri_atanpif_in`, the strict enclosure of `atanpi x = arctan(x)/π` in every rounding mode under
the axiom of `mathri_atanpif_cr`, `Mathri.TMD.atanpif_cell` (`Mathri.Atanpi.atpInFn_spec`):
the kernel of `mathri_atanpif_cr` (`Mathri.Atanpi.F32.CR.Gen`) with its exceptions, signed,
inside the interval shell of `Mathri.Atanpi.F32.IN.Fn`. The C runs it without the rounding-mode
guard (`Mathri.Registry.anyModesIn`).
-/
module

public import Mathri.Atanpi.F32.IN.Spec
public import Mathri.Atanpi.F32.CR.Gen
public import Mathri.Promise.AnyModeIn
public import Mathri.Atanpi.Promise

@[expose] public section

namespace Mathri.Atanpi.F32.IN.Gen

open Mathri.Atanpi Mathri.CellPoly Mathri.Atanpi.F32.CR.Data

/-- The exceptions of `mathri_atanpif_cr`, and the hard input `0x332332e9`, whose kernel result is
the upper end of its cell in the modes that round up and away (the negative one is an exception):
its signed centre of the cell, as that of `0xb32332e9`. -/
def E : List (ℕ × ℕ) := X ++ [(0x332332e9, 0x3e49f951e8000000)]

set_option maxRecDepth 100000 in
theorem hashOK : cpHashOK H E = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The exceptions of `mathri_atanpif_in` hold a binary64 strictly inside their cell. -/
theorem excOK : oddExcOKS atpExact E Mathri.TMD.atanpifCellNear 0x3f800000 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The kernel's results at the hard inputs, in every mode, lie strictly inside their cell. -/
theorem hardOK : oddHardOKS Mathri.TMD.atanpifCellNear E hard = true := by decide +kernel

/-- `mathri_atanpif_in`. -/
def fn : Mathri.IR.Fn1I :=
  atpInFn Mathri.Atan.F32.CR.CellPoly.Gen.W E H "mathri_atanpif_in"

/-- **`mathri_atanpif_in` keeps its promise in every rounding mode.** -/
theorem spec (m : Mathri.IR.Mode) : AtanpiSpec32In (fn.runM m) :=
  atpInFn_spec Mathri.Atanpi.F32.CR.Gen.ok Mathri.TMD.atanpif_cell excOK hardOK
    hashOK _ m

/-- The enclosure. -/
def certified : CertifiedAtanpifIn where
  fn := fn
  theorem_ := "Mathri.Atanpi.F32.IN.Gen.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_atanpif_in` in every rounding mode. -/
def any : AnyModeIn where
  F := atanpifIn
  onRun f := AtanpiSpec32In f
  promise_iff f := by
    show AtanpiSpec32In f.run ↔ AtanpiSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Atanpi.F32.IN.Gen.certified"
  anyMode := spec
  theorem_ := "Mathri.Atanpi.F32.IN.Gen.spec"

end Mathri.Atanpi.F32.IN.Gen
