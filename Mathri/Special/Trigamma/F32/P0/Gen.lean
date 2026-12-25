/-
`mathri_trigammaf_p0` (docs/trigammaf.md): the binary32 `trigamma` for `x > 0` within one ulp, with no
axiom (`Mathri.Special.Trigamma.F32.P0.Spec`). It has no FMA and serves both ladders.
-/
module

public import Mathri.Special.Trigamma.F32.P0.Spec

@[expose] public section

namespace Mathri.Special.Trigamma.F32.P0.Gen

/-- The certified function. -/
def certified : CertifiedTrigammaf where
  fn := fn "mathri_trigammaf_p0"
  p := 0
  theorem_ := "Mathri.Special.Trigamma.F32.P0.Gen.certified"
  sound := fn_spec _

end Mathri.Special.Trigamma.F32.P0.Gen
