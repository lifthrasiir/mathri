/-
The data of `mathri_log10_cr`'s first stage (`Mathri.Log10.F64.CR.FastData`) for the programs that end its
kernel otherwise (`Mathri.Log.F64.CR.FastKer`): `mathri_log10_p0` and `mathri_log10_in`.
-/
module

public import Mathri.Log.F64.CR.FastKer
public import Mathri.Log10.F64.CR.FastData

@[expose] public section

namespace Mathri.Log10.F64.KerData

open Mathri.Log Mathri.F64 Mathri.Log10.F64.CR

/-- The constant of the rounding test, small enough for the neighbour test. -/
theorem width : LFWidth FastData.P (Real.log 10) :=
  ⟨7 / 4, by decide +kernel, by
    have := (lfBase_spec F64.CR.FastData.tab.base F64.CR.FastData.tab.hL).2.1
    push_cast; linarith only [this]⟩

end Mathri.Log10.F64.KerData
