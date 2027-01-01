/-
Roundings to nearest that do not depend on the rounding mode (`Prim`): to an integer, as FRINTN and FCVTNS of
AArch64 or ROUNDSD of SSE4.1 do, and to 24 bits of significand, on the words.

A program for the directed modes takes its table index from `rintd` and `rintw`, in place of an integer rounding on
the words of `x + 1.5·2^30`, and ends in `snapd`: a binary64 `y` close to `v` rounds to a binary32 more than an ulp
from `v` in a directed mode only if a binary32 lies between them, and then `snapd y` is that binary32.

What the C gives beyond the range where the meaning is written out (`2^51`, `2^31`) is an unknown value: an `opaque`
function, of which nothing can be proved.
-/
module

public import Mathri.IR.Prims

@[expose] public section

namespace Mathri.IR.Prim

open FloatLib.Floats

/-- `mathri_rintd(x)` from `2^51` on, unknown. -/
opaque rintdFar (x : Binary64) : Binary64 := x
/-- `mathri_rintw(x)` from `2^31` on, unknown. -/
opaque rintwFar (x : Binary64) : BitVec 32 := wordD x |>.setWidth 32

/-- `x + 1.5·2^52` to nearest-even: the integer next to `x` in its low bits, for `|x| < 2^51`. -/
def rintK (x : Binary64) : Binary64 := x + doubleW 0x4338000000000000#64

/-- The integer next to `x`, ties to even, a zero with the sign of `x`. -/
def rintdS (x : Binary64) : Binary64 :=
  if ExecFloat.Binary.abs x < doubleW 0x4320000000000000#64 then
    let n := rintK x - doubleW 0x4338000000000000#64
    if wordD n = 0#64 then doubleW (if 2 ^ 63 ≤ (wordD x).toNat then 0x8000000000000000#64 else 0#64) else n
  else rintdFar x

/-- The low 32 bits of the integer next to `x`, ties to even. -/
def rintwS (x : Binary64) : BitVec 32 :=
  if ExecFloat.Binary.abs x < doubleW 0x41e0000000000000#64 then (wordD (rintK x)).setWidth 32 else rintwFar x

/-- `mathri_rintd(x)`: `x` to the nearest integer, ties to even, in any rounding mode. -/
def rintd : Prim [.f64] .f64 where
  name := "rintd"
  cheap := true
  sem := fun (x, _) => rintdS x

/-- `mathri_rintw(x)`: the low 32 bits of the integer nearest to `x`, ties to even, in any rounding mode. -/
def rintw : Prim [.f64] .u32 where
  name := "rintw"
  cheap := true
  sem := fun (x, _) => rintwS x

/-- The word of `x` to the nearest multiple of `2^29` (the C clears the low 29 bits). -/
def snapdS (x : Binary64) : Binary64 := doubleW (((wordD x + 0x10000000#64) >>> 29) <<< 29)

/-- `mathri_snapd(x)`: `x` to 24 bits of significand, on its word. -/
def snapd : Prim [.f64] .f64 where
  name := "snapd"
  cheap := true
  sem := fun (x, _) => snapdS x

end Mathri.IR.Prim
