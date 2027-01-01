/-
The constants of `Mathri.Atan.Lane` for `asinpif` and `acospif`: the polynomial of the binary64 `asinpi_p0`
(`Mathri.Atanpi.F64.P0.AsinPoly`), `RN(1/π)`, `1/2` and `1`.
-/
module

public import Mathri.Atan.F32.CR.Lane.Fn
public import Mathri.Atanpi.F64.P0.AsinPoly

@[expose] public section

namespace Mathri.Atanpi.Lane

open Mathri.Atanpi.F64.P0.AsinPoly Mathri.Atan.Lane

/-- The constants of `asinpif`. -/
def coefP : Coef where
  K := 0x3fd45f306dc9c883
  H := 0x3fe0000000000000
  H2 := 0x3ff0000000000000
  e0 := wD14
  e := [wD12, wD10, wD8, wD6, wD4, wD2]
  o0 := wD13
  o := [wD11, wD9, wD7, wD5, wD3, wD1]
  ex := some (0x3f253e2760000000#64, 0x3f0b0c1288000000)

/-- The constants of `acospif`. -/
def coefPc : Coef := { coefP with ex := some (0xbf2ed6d280000000#64, 0x3fe0009d08000000) }

end Mathri.Atanpi.Lane
