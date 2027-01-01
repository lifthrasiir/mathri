/-
The constants of `Mathri.Atan.Lane` for `asinf` and `acosf`: the polynomial of the binary64 `asin_p0`
(`Mathri.Atan.F64.P0.SqData`), `RN(π/2)` and `RN(π)`; for `acosf` the
binary64 above `RN(π/2)`, with which every listed input but one rounds right.
-/
module

public import Mathri.Atan.F32.CR.Lane.Fn
public import Mathri.Atan.F64.P0.SqData

@[expose] public section

namespace Mathri.Atan.Lane

open Mathri.Atan.F64.P0.SqData

/-- The constants of `asinf`. -/
def coefA : Coef where
  K := 0x3ff0000000000000
  H := 0x3ff921fb54442d18
  H2 := 0x400921fb54442d18
  e0 := wC13
  e := [wC11, wC9, wC7, wC5, wC3, wC1]
  o0 := wC12
  o := [wC10, wC8, wC6, wC4, wC2, wC0]
  ex := none

/-- The constants of `acosf`. -/
def coefAc : Coef := 
  { coefA with H := 0x3ff921fb54442d19, ex := some (0xbf880d99a0000000#64, 0x3ff95216c8000000) }

end Mathri.Atan.Lane
