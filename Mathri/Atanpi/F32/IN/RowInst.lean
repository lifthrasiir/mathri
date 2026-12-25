/-
`mathri_atanpif_in`, `mathri_asinpif_in` and `mathri_acospif_in`: in round-to-nearest a binary64
kernel with the neighbour test (`Mathri.Atanpi.rowIn32`; the core of `atanpi_p0`, and the rows of
`asinpif_cr` and `acospif_cr`), and the programs of
`Mathri.Atanpi.F32.IN.Gen`, `AsinGen` and `AcosGen` as the slow path and in the other rounding modes,
which alone need the axioms `Mathri.TMD.atanpif_cell`, `asinpif_cell` and `acospif_cell`. They hold in
every mode: the C runs them without the rounding-mode guard (`Mathri.Registry.anyModesIn`).
-/
module

public import Mathri.Atanpi.F32.IN.Row
public import Mathri.Atanpi.F32.IN.Gen
public import Mathri.Atanpi.F32.IN.AsinGen
public import Mathri.Atanpi.F32.IN.AcosGen
public import Mathri.Atanpi.F32.IN.Core
public import Mathri.Atanpi.F32.CR.ArcRow.Rows

@[expose] public section

namespace Mathri.Atanpi.F32.IN.RowInst

open Mathri.Atanpi Mathri.IR

private theorem lenArc : CR.ArcRow.Data.T.length = 1024 := by decide +kernel

/-! ## `atanpif_in` -/

def atanpifFn : Fn1I := rowIn32 0x32000000#32 0x117f0000#32 (coreKIR F64.CR.ZData.Th F64.CR.ZData.Tl) Gen.fn
  "atanpif_in_full" "mathri_atanpif_in"

/-- **`mathri_atanpif_in` keeps its promise in every rounding mode.** -/
theorem atanpifSpec (m : Mode) : AtanpiSpec32In (atanpifFn.runM m) :=
  coreIn_spec Gen.spec _ _ m

/-- `mathri_atanpif_in`. -/
def atanpif_in : CertifiedAtanpifIn where
  fn := atanpifFn
  theorem_ := "Mathri.Atanpi.F32.IN.RowInst.atanpif_in"
  sound := atanpifFn.runM_nearest ▸ atanpifSpec .nearest

/-- `mathri_atanpif_in` in every rounding mode. -/
def atanpifAny : AnyModeIn where
  F := atanpifIn
  onRun f := AtanpiSpec32In f
  promise_iff f := by
    show AtanpiSpec32In f.run ↔ AtanpiSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := atanpifFn
  implThm := "Mathri.Atanpi.F32.IN.RowInst.atanpif_in"
  anyMode := atanpifSpec
  theorem_ := "Mathri.Atanpi.F32.IN.RowInst.atanpifSpec"

/-! ## `asinpif_in` -/

def asinpifFn : Fn1I := rowIn32 0x3c800000#32 0x03000000#32 (arcRowKIR CR.ArcRow.Data.T none) AsinGen.fn
  "asinpif_in_full" "mathri_asinpif_in"

/-- **`mathri_asinpif_in` keeps its promise in every rounding mode.** -/
theorem asinpifSpec (m : Mode) : AsinpiSpec32In (asinpifFn.runM m) :=
  asinRowIn_spec CR.ArcRow.φ_ok rfl CR.ArcRow.rows lenArc AsinGen.spec _ _ m

/-- `mathri_asinpif_in`. -/
def asinpif_in : CertifiedAsinpifIn where
  fn := asinpifFn
  theorem_ := "Mathri.Atanpi.F32.IN.RowInst.asinpif_in"
  sound := asinpifFn.runM_nearest ▸ asinpifSpec .nearest

/-- `mathri_asinpif_in` in every rounding mode. -/
def asinpifAny : AnyModeIn where
  F := asinpifIn
  onRun f := AsinpiSpec32In f
  promise_iff f := by
    show AsinpiSpec32In f.run ↔ AsinpiSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := asinpifFn
  implThm := "Mathri.Atanpi.F32.IN.RowInst.asinpif_in"
  anyMode := asinpifSpec
  theorem_ := "Mathri.Atanpi.F32.IN.RowInst.asinpifSpec"

/-! ## `acospif_in` -/

def acospifFn : Fn1I := rowIn32 0x3c800000#32 0x03000000#32 (arcRowKIR CR.ArcRow.Data.T (some CR.ArcRow.φ.H)) AcosGen.fn
  "acospif_in_full" "mathri_acospif_in"

/-- **`mathri_acospif_in` keeps its promise in every rounding mode.** -/
theorem acospifSpec (m : Mode) : AcospiSpec32In (acospifFn.runM m) :=
  acosRowIn_spec CR.ArcRow.φ_ok rfl CR.ArcRow.rows lenArc AcosGen.spec _ _ m

/-- `mathri_acospif_in`. -/
def acospif_in : CertifiedAcospifIn where
  fn := acospifFn
  theorem_ := "Mathri.Atanpi.F32.IN.RowInst.acospif_in"
  sound := acospifFn.runM_nearest ▸ acospifSpec .nearest

/-- `mathri_acospif_in` in every rounding mode. -/
def acospifAny : AnyModeIn where
  F := acospifIn
  onRun f := AcospiSpec32In f
  promise_iff f := by
    show AcospiSpec32In f.run ↔ AcospiSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := acospifFn
  implThm := "Mathri.Atanpi.F32.IN.RowInst.acospif_in"
  anyMode := acospifSpec
  theorem_ := "Mathri.Atanpi.F32.IN.RowInst.acospifSpec"

end Mathri.Atanpi.F32.IN.RowInst
