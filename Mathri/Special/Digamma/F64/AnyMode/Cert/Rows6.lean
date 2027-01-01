/-
The checks of the rows 48 to 55 of the binary64 `digamma` in any rounding mode.
-/
module

public import Mathri.Special.Digamma.F64.AnyMode.Row

@[expose] public section

namespace Mathri.Special.Digamma.F64.AnyMode

theorem chk6 : chk 6 = true := by decide +kernel

end Mathri.Special.Digamma.F64.AnyMode
