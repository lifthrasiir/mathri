/-
The FMA-free `tgamma_p0` with its long paths split into C functions, for the functions of `Mathri.Special`
that run it on many lanes.
-/
module

public import Mathri.Tgamma.F64.P0.GenFree

@[expose] public section

namespace Mathri.Tgamma.F64.P0.GenFree

/-- `p0NoFma` for binary32 functions, which run it on 16 lanes: there the stack frame of the reflection
exceeds a page unless its parts are functions of their own (`Mathri.Emit.Vec.isFramed`). -/
def p0Wide : CertifiedTgamma :=
  mk true "_nofma" "Mathri.Tgamma.F64.P0.GenFree.p0Wide" fun part => some (part ++ "_frame_nofma")

end Mathri.Tgamma.F64.P0.GenFree
