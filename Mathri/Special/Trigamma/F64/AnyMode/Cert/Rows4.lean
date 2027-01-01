/-
The checks of the rows 32 to 39 of the binary64 `trigamma` in any rounding mode.
-/
module

public import Mathri.Special.Trigamma.F64.AnyMode.Row

@[expose] public section

namespace Mathri.Special.Trigamma.F64.AnyMode

theorem chk4 : chk 4 = true := by decide +kernel

end Mathri.Special.Trigamma.F64.AnyMode
