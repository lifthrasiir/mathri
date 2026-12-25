/-
`Mathri.Expm1.tailOK` of the table `T512` of the first stages (`Mathri.Exp2.F64.CR.QuickData`), for the
`p9` tiers of the binary64 `expm1`, `exp2m1` and `exp10m1`.
-/
module

public import Mathri.Exp2.F64.CR.QuickData
public import Mathri.Expm1.F64.P9.Rough

@[expose] public section

namespace Mathri.Expm1.F64.P9.Tail

theorem tail512 : tailOK Mathri.Exp2.F64.CR.QuickData.T512 = true := by decide +kernel

end Mathri.Expm1.F64.P9.Tail
