/-
The data of `mathri_log2_cr`'s first stage (`Mathri.Log2.F64.CR.FastData`) for the programs that end its
kernel otherwise (`Mathri.Log.F64.CR.FastKer`): `mathri_log2_p0` and `mathri_log2_in`.
-/
module

public import Mathri.Log.F64.CR.FastKer
public import Mathri.Log2.F64.CR.FastData
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Log2.F64.KerData

open Mathri.Log Mathri.F64 Mathri.Log2.F64.CR

/-- The constant of the rounding test, small enough for the neighbour test. -/
theorem width : LFWidth FastData.P (Real.log 2) :=
  ⟨47 / 8, by decide +kernel, by
    have := Mathri.Real.log2_lt; push_cast; linarith only [this]⟩

end Mathri.Log2.F64.KerData
