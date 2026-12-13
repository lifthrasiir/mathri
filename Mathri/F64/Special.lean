/-
The binary64 infinities and zero, as the special-value clauses of the promises name them.
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats

/-- `+∞` in binary64. -/
def inf64 : Binary64 := ExecFloat.Binary.ofNatBits 0x7ff0000000000000

/-- `-∞` in binary64. -/
def ninf64 : Binary64 := ExecFloat.Binary.ofNatBits 0xfff0000000000000

/-- `+0` in binary64. -/
def zero64 : Binary64 := ExecFloat.Binary.ofNatBits 0

set_option maxRecDepth 100000 in
theorem zero64_spec : Fin64 zero64 ∧ val zero64 = 0 := by
  have := of_decodes (w := 0) (q := 0) (by decide +kernel)
  exact ⟨this.1, by rw [zero64, this.2]; norm_num⟩

end Mathri.F64
