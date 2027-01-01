/-
The checks of the rows 56 to 63 of the binary64 `digamma` in any rounding mode.
-/
module

public import Mathri.Special.Digamma.F64.AnyMode.Row

@[expose] public section

namespace Mathri.Special.Digamma.F64.AnyMode

theorem chk7 : chk 7 = true := by decide +kernel

end Mathri.Special.Digamma.F64.AnyMode
