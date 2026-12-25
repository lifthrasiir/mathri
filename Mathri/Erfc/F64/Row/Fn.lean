/-
The rows of `erf` (`Mathri.Erf.rowKer`) with other constants, for the binary64 `erfc` with FMA
(docs/erfc.md): `erfc x = 1 - σ'·erf a` for `a = |x|`, `σ'` the sign of `x`. For `2^-60 ≤ a` and
`a < 32.5/16` (`x > 0`) or `a < 95.5/16` (`x < 0`):

    j/16 the cell nearest to a,  z = a - j/16,  zs = -σ'·z       a product by ±1
    h0 + h1 = 1 - σ'·erf (j/16) and the test's constant: words 10 … 12 of the row, or 13 … 15 for x < 0
-/
module

public import Mathri.Erf.F64.Row.Fn

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Erf FloatLib.Floats

/-- The word of `2^-60`; that of `32.5/16` less it; and that of `95.5/16` less that of `32.5/16`. -/
def rcLo : ℕ := 0x3c30000000000000
def rcP : ℕ := 0x4000400000000000 - 0x3c30000000000000
def rcD : ℕ := 0x4017e00000000000 - 0x4000400000000000

/-- All ones for `x < 0`. -/
def rcM (x : Binary64) : BitVec 64 := 0#64 - bits64 x >>> 63

/-- `-1` or `1`, the sign that is not `x`'s. -/
def rcSg (x : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits ((bits64 x &&& 0x8000000000000000#64) ^^^ 0xbff0000000000000#64).toNat

/-- The start of the constants, for the row at `r`. -/
def rcR (x : Binary64) (r : BitVec 32) : BitVec 32 := r + ((rcM x).setWidth 32 &&& 3#32)

/-- The kernel of `erfc` on `x`, `a = |x|`. -/
def erfcRowK (f : Bool) (T : List (BitVec 64)) (x a : Binary64) : Binary64 × Binary64 :=
  rowKerF f (rowW T (rwJ a <<< 4) (rcR x (rwJ a <<< 4))) (rwZ a) (rcSg x * rwZ a)

end Mathri.Erfc
