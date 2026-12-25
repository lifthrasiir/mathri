/-
The data of `mathri_log_cr`'s first stage (`Mathri.Log.F64.CR.FastData`) for the programs that end its
kernel otherwise (`Mathri.Log.F64.CR.FastKer`): `mathri_log_p0` and `mathri_log_in`.
-/
module

public import Mathri.Log.F64.CR.FastKer
public import Mathri.Log.F64.CR.FastData

@[expose] public section

namespace Mathri.Log.F64.KerData

open Mathri.Log Mathri.F64 Mathri.Log.F64.CR

/-- The constant of the rounding test, small enough for the neighbour test. -/
theorem width : LFWidth FastData.P 1 :=
  ⟨33 / 8, by decide +kernel, by norm_num⟩

end Mathri.Log.F64.KerData
