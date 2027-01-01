/-
`mathri_atanpif_in`, `mathri_asinpif_in` and `mathri_acospif_in`. The first: in round-to-nearest a binary64 kernel
with the neighbour test on every ordinary input and constants next to `±1/2` where the value is that close to it
(`Mathri.Atanpi.F32.IN.WideFn`). The others: in every mode the kernels of `mathri_asinpif_cr` and
`mathri_acospif_cr` with the ends taken from the bits of their value (`Mathri.Atan.AnyRow.fn`). The programs of
`Mathri.Atanpi.F32.IN.Gen`, `AsinGen` and `AcosGen` are the slow path, and the first also in the other rounding
modes; they alone need the axioms `Mathri.TMD.atanpif_cell`, `asinpif_cell` and `acospif_cell`. All hold in every
mode: the C runs them without the rounding-mode guard (`Mathri.Registry.anyModesIn`).
-/
module

public import Mathri.Atanpi.F32.IN.Gen
public import Mathri.Atanpi.F32.IN.AsinGen
public import Mathri.Atanpi.F32.IN.AcosGen
public import Mathri.Atanpi.F32.IN.AnyRow
public import Mathri.Atanpi.F32.IN.WideFn
public import Mathri.Atanpi.F32.IN.WideSpec
public import Mathri.Atanpi.F32.CR.ArcRow.Rows
public import Mathri.Atanpi.F64.CR.ZData

@[expose] public section

namespace Mathri.Atanpi.F32.IN.RowInst

open Mathri.Atanpi Mathri.IR

private theorem lenArc : CR.ArcRow.Data.T.length = 1024 := by decide +kernel

/-! ## `atanpif_in` -/

def atanpifFn : Fn1I := wideIn32 0x02800000#32 0x48a2f984#32 (coreWKIR F64.CR.ZData.Th)
  (constSlowIR 0x4b22f984#32 0x345d067c#32 (0xbf000000#32, 0xbeffffff#32) (0x3effffff#32, 0x3f000000#32) Gen.fn
    "atanpif_in_full") Gen.fn "atanpif_in_full" "mathri_atanpif_in"

/-- **`mathri_atanpif_in` keeps its promise in every rounding mode.** -/
theorem atanpifSpec (m : Mode) : AtanpiSpec32In (atanpifFn.runM m) :=
  atanWide_spec Gen.spec _ _ m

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

def asinpifFn : Fn1I := Atan.AnyRow.fn 0x02800000#32 0x3d000000#32 true
  (Atan.AnyRow.kerSIR CR.ArcRow.Data.T none asinpiSmallIR) (AsinGen.fn.cold "asinpif_in_full") "mathri_asinpif_in"

/-- **`mathri_asinpif_in` keeps its promise in every rounding mode.** -/
theorem asinpifSpec (m : Mode) : AsinpiSpec32In (asinpifFn.runM m) :=
  AnyRow.asinpi_spec CR.ArcRow.φ_ok rfl CR.ArcRow.rows m lenArc AsinGen.spec _ _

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

def acospifFn : Fn1I := Atan.AnyRow.fn 0x33c00000#32 0x0bc00000#32 false
  (Atan.AnyRow.kerSIR CR.ArcRow.Data.T (some CR.ArcRow.φ.H) acospiSmallIR)
  (constSlowIR 0x00000001#32 0x33bfffff#32 (0x3f000000#32, 0x3f000001#32) (0x3effffff#32, 0x3f000000#32)
    AcosGen.fn "acospif_in_full") "mathri_acospif_in"

/-- **`mathri_acospif_in` keeps its promise in every rounding mode.** -/
theorem acospifSpec (m : Mode) : AcospiSpec32In (acospifFn.runM m) :=
  AnyRow.acospi_spec CR.ArcRow.φ_ok rfl CR.ArcRow.rows m lenArc AcosGen.spec _ _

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
