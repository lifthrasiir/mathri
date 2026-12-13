/-
The binary32 infinities and zero, as the special-value clauses of the promises name them.
-/
module

public import Mathri.F32.Ops

@[expose] public section

namespace Mathri.F32

open FloatLib.Floats

/-- `+∞` in binary32. -/
def inf32 : Binary32 := ExecFloat.Binary.ofNatBits 0x7f800000

/-- `-∞` in binary32. -/
def ninf32 : Binary32 := ExecFloat.Binary.ofNatBits 0xff800000

/-- `+0` in binary32. -/
def zero32 : Binary32 := ExecFloat.Binary.ofNatBits 0

end Mathri.F32
