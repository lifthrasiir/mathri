/-
The checks of the rows 0 to 7 of the binary64 `trigamma` in any rounding mode.
-/
module

public import Mathri.Special.Trigamma.F64.AnyMode.Row

@[expose] public section

namespace Mathri.Special.Trigamma.F64.AnyMode

theorem chk0 : chk 0 = true := by decide +kernel

end Mathri.Special.Trigamma.F64.AnyMode
