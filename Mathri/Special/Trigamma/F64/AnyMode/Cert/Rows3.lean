/-
The checks of the rows 24 to 31 of the binary64 `trigamma` in any rounding mode.
-/
module

public import Mathri.Special.Trigamma.F64.AnyMode.Row

@[expose] public section

namespace Mathri.Special.Trigamma.F64.AnyMode

theorem chk3 : chk 3 = true := by decide +kernel

end Mathri.Special.Trigamma.F64.AnyMode
