/-
Where a run of a two-argument binary64 interval function fails (`Fn2DI.fails`): the failures of
`pow_in` and `powr_in`, which may fail (`Mathri.Pow.CertifiedPowIn`).
-/
module

public import Mathri.IR

@[expose] public section

namespace Mathri.IR

open FloatLib.Floats

/-- Whether a run of a two-argument binary64 interval function fails. -/
def Fn2DI.fails (f : Fn2DI) (x y : Binary64) : Bool :=
  f.body.failsP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil))

end Mathri.IR
