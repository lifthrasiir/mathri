/-
The checks of the rows 40 to 47 of the binary64 `digamma` in any rounding mode.
-/
module

public import Mathri.Special.Digamma.F64.AnyMode.Row

@[expose] public section

namespace Mathri.Special.Digamma.F64.AnyMode

theorem chk5 : chk 5 = true := by decide +kernel

end Mathri.Special.Digamma.F64.AnyMode
