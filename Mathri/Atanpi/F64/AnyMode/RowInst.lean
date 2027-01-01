/-
`mathri_asinpi_cr` and `mathri_acospi_cr` with FMA in the directed modes (`Mathri.AltDir64`): the first stage
of the program for round-to-nearest in the caller's mode (`Mathri.Atanpi.F64.AnyMode.RowFn`), and on NaN the
interval version. And `mathri_asinpi_in` and `mathri_acospi_in` with FMA there, on the same kernel
(`Mathri.Atanpi.F64.AnyMode.RowInFn`).
-/
module

public import Mathri.Atanpi.F64.AnyMode.RowFn
public import Mathri.Atan.F64.AnyMode.ArcSpec
public import Mathri.Atanpi.Spec
public import Mathri.Promise.AltDir64
public import Mathri.Promise.AnyModeIn
public import Mathri.Atanpi.Promise
public import Mathri.Atanpi.F64.AnyMode.RowInFn
import Mathri.Atanpi.F64.AnyMode.RowInSpec
import Mathri.Atanpi.F64.AnyMode.RowSpec
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode.RowInst

open Mathri.IR Mathri.Atan Mathri.Atanpi Mathri.F64 FloatLib.Floats

/-- `mathri_asinpi_cr` in the directed modes on `0 < |x| < 1`. -/
def asinpiDir : AltDir64 where
  func := "asinpi"
  F := .mk asinpiR
  alt := asnRowFn "mathri_asinpi_cr_any"
  lo := 1#64
  bound := wArHi
  anyMode := fun m hm x hx h0 hc => by
    rw [Erased.out_mk]
    refine asnRow_spec _ hm hx ?_ (ar_hi_cond hc).2
    unfold alt64Cond at h0
    rw [word64_abs_toNat] at h0
    exact Nat.pos_of_ne_zero fun e => h0 (by rw [e]; decide)
  theorem_ := "Mathri.Atanpi.F64.AnyMode.RowInst.asinpiDir"

/-- `mathri_acospi_cr` in the directed modes on `|x| < 1`. -/
def acospiDir : AltDir64 where
  func := "acospi"
  F := .mk acospiR
  alt := acsRowFn "mathri_acospi_cr_any"
  lo := 0#64
  bound := wArHi
  anyMode := fun m hm x hx _ hc => by
    rw [Erased.out_mk]; exact acsRow_spec _ hm hx (ar_hi_cond hc).2
  theorem_ := "Mathri.Atanpi.F64.AnyMode.RowInst.acospiDir"

/-- `mathri_asinpi_in` with FMA in every rounding mode. -/
def asinpi_in : AnyModeIn where
  F := asinpiIn
  onRun f := AsinpiSpec64In f
  promise_iff f := by
    show AsinpiSpec64In f.run ↔ AsinpiSpec64In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := asnRowInFn "mathri_asinpi_in"
  implThm := "Mathri.Atanpi.F64.AnyMode.asnRowIn_spec"
  anyMode := by exact asnRowIn_spec "mathri_asinpi_in"
  theorem_ := "Mathri.Atanpi.F64.AnyMode.asnRowIn_spec"

/-- `mathri_acospi_in` with FMA in every rounding mode. -/
def acospi_in : AnyModeIn where
  F := acospiIn
  onRun f := AcospiSpec64In f
  promise_iff f := by
    show AcospiSpec64In f.run ↔ AcospiSpec64In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := acsRowInFn "mathri_acospi_in"
  implThm := "Mathri.Atanpi.F64.AnyMode.acsRowIn_spec"
  anyMode := by exact acsRowIn_spec "mathri_acospi_in"
  theorem_ := "Mathri.Atanpi.F64.AnyMode.acsRowIn_spec"

end Mathri.Atanpi.F64.AnyMode.RowInst
