/-
`mathri_asinpi_cr` and `mathri_acospi_cr` with FMA in the directed modes (`Mathri.AltDir64`): the first stage
of the program for round-to-nearest in the caller's mode (`Mathri.Atanpi.F64.AnyMode.RowFn`), and on NaN the
interval version.
-/
module

public import Mathri.Atanpi.F64.AnyMode.RowFn
public import Mathri.Atan.F64.AnyMode.ArcSpec
public import Mathri.Atanpi.Spec
public import Mathri.Promise.AltDir64
import Mathri.Atanpi.F64.AnyMode.RowSpec

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode.RowInst

open Mathri.IR Mathri.Atan Mathri.Atanpi Mathri.F64 FloatLib.Floats

/-- `mathri_asinpi_cr` in the directed modes on `|x| < 1`. -/
def asinpiDir : AltDir64 where
  func := "asinpi"
  F := .mk asinpiR
  alt := asnRowFn "mathri_asinpi_cr_any"
  lo := 0x0040000000000000#64
  bound := wArHi
  anyMode := fun m hm x hx _ hc => by
    rw [Erased.out_mk]; exact asnRow_spec _ hm hx (ar_hi_cond hc).2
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

end Mathri.Atanpi.F64.AnyMode.RowInst
