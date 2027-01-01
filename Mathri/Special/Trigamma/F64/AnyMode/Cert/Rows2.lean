/-
The checks of the rows 16 to 23 of the binary64 `trigamma` in any rounding mode.
-/
module

public import Mathri.Special.Trigamma.F64.AnyMode.Row

@[expose] public section

namespace Mathri.Special.Trigamma.F64.AnyMode

theorem chk2 : chk 2 = true := by decide +kernel

end Mathri.Special.Trigamma.F64.AnyMode
