/-
The FMA-free binary32 `atanf_p4` of round-to-nearest, within `2^4` ulp there with no axiom:
`Mathri.Atan.atanfFnN` around the polynomial of degree 7 of `Mathri.Atan.F32.P4.NoFma.AtPoly`. In
the other modes the registry runs `Mathri.Atan.F32.P0.Inst.atanf_p0NoFma` instead.
-/
module

public import Mathri.Atan.F32.P4.NoFma.AtPoly
public import Mathri.Atan.Spec

@[expose] public section

namespace Mathri.Atan.F32.P4.NoFma

open Mathri.Atan

def atanf_p4 : CertifiedAtanf where
  fn := atanfFnN AtPoly.atPolyIR "mathri_atanf_p4"
  p := 4
  theorem_ := "Mathri.Atan.F32.P4.NoFma.atanf_p4"
  sound := AtPoly.spec _

end Mathri.Atan.F32.P4.NoFma
