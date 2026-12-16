/-
The FMA-free binary32 `atanf_p13` of round-to-nearest, within `2^13` ulp there with no axiom:
`Mathri.Atan.atanfFnN` around the polynomial of degree 4 of `Mathri.Atan.F32.P13.NoFma.AtPoly`. In
the other modes the registry runs `mathri_atanf_p0_any` (`Mathri.Atan.F32.P0.Work.atanf_p0w`)
instead.
-/
module

public import Mathri.Atan.F32.P13.NoFma.AtPoly
public import Mathri.Atan.Spec

@[expose] public section

namespace Mathri.Atan.F32.P13.NoFma

open Mathri.Atan

def atanf_p13 : CertifiedAtanf where
  fn := atanfFnN AtPoly.atPolyIR "mathri_atanf_p13"
  p := 13
  theorem_ := "Mathri.Atan.F32.P13.NoFma.atanf_p13"
  sound := AtPoly.spec _

end Mathri.Atan.F32.P13.NoFma
