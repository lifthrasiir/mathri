/-
The inputs that `mathri_tgammaf_cr`'s cells leave out outside round-to-nearest (`Mathri.Tgamma.tgdFn`).
-/
module

public import Mathri.Tgamma.F32.CR.Estrin.DirSpec
public import Mathri.Tgamma.F32.CR.Estrin.Data
public import Mathri.Tgamma.F32.CR.GenFma

@[expose] public section

namespace Mathri.Tgamma.F32.CR.Estrin.DirGen

/-- The listed inputs whose value the kernel puts on the wrong side of a midpoint or a binary32 in some
mode. -/
def X : List (BitVec 32) := [0x3b33ba13#32, 0x3c7bb570#32, 0xbd99da31#32]

end Mathri.Tgamma.F32.CR.Estrin.DirGen
