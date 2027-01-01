/-
`mathri_acosf_in` with FMA, in every rounding mode: the kernel of `mathri_acosf_cr` with the ends taken from the
bits of its value (`Mathri.Atan.AnyRow.fn`), and the program of `Mathri.Atan.F32.IN.AnyCr` as the slow path, which
alone needs axioms, `Mathri.TMD.acosf_cell` and `acosf_in_tmd`. The C runs it without the rounding-mode guard
(`Mathri.Registry.anyModesIn`).
-/
module

public import Mathri.Atan.F32.IN.AnyCr
public import Mathri.Atan.F32.IN.AnyRowKer
public import Mathri.Atan.F32.CR.ArcRow.Rows

@[expose] public section

namespace Mathri.Atan.F32.IN.RowInst

open Mathri.Atan Mathri.Atan.F32.CR.ArcRow Mathri.Atan.ArcRow Mathri.IR FloatLib.Floats

private theorem len : Data.T.length = 1024 := by decide +kernel

def acosfFn : Fn1I := AnyRow.fn 0#32 0x3f800000#32 false (AnyRow.kerSIR Data.T (some φ.H) acosSmallIR)
  (AnyCr.acosFn.cold "acosf_in_full") "mathri_acosf_in"

/-- **`mathri_acosf_in` keeps its promise in every rounding mode.** -/
theorem acosfSpec (m : Mode) : AcosSpec32In (acosfFn.runM m) :=
  AnyRow.acos_spec len φ_ok (by decide) rows AnyCr.acosFn_spec _ _ m

/-- `mathri_acosf_in`. -/
def acosf_in : CertifiedAcosfIn where
  fn := acosfFn
  theorem_ := "Mathri.Atan.F32.IN.RowInst.acosf_in"
  sound := acosfFn.runM_nearest ▸ acosfSpec .nearest

/-- `mathri_acosf_in` in every rounding mode. -/
def acosfAny : AnyModeIn where
  F := acosfIn
  onRun f := AcosSpec32In f
  promise_iff f := by
    show AcosSpec32In f.run ↔ AcosSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := acosfFn
  implThm := "Mathri.Atan.F32.IN.RowInst.acosf_in"
  anyMode := acosfSpec
  theorem_ := "Mathri.Atan.F32.IN.RowInst.acosfSpec"

end Mathri.Atan.F32.IN.RowInst
