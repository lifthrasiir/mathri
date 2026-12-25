/-
The check of the table of `mathri_exp2_cr`'s first stage (`Mathri.Exp2.F64.CR.QuickData.T512`) for the
`pN` tiers that leave its tails out (`Mathri.Exp2.pnTabOK`).
-/
module

public import Mathri.Exp2.F64.CR.QuickData
public import Mathri.Exp2.F64.PnEnd

@[expose] public section

namespace Mathri.Exp2.F64.PnTab

theorem tabOK : pnTabOK CR.QuickData.T512 = true := by decide +kernel

end Mathri.Exp2.F64.PnTab
