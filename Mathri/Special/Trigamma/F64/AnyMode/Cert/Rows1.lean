/-
The checks of the rows 8 to 15 of the binary64 `trigamma` in any rounding mode.
-/
module

public import Mathri.Special.Trigamma.F64.AnyMode.Row

@[expose] public section

namespace Mathri.Special.Trigamma.F64.AnyMode

theorem chk1 : chk 1 = true := by decide +kernel

end Mathri.Special.Trigamma.F64.AnyMode
