/-
`mathri_sinhf_p5`, the binary32 `sinh` within 32 ulp with FMA in round-to-nearest: the short kernel of
`Mathri.Sinh.F32.Quad` on the table of `mathri_sinhf_cr`, and `Mathri.Sinh.F32.P0.Inst.sinhf_p0` for
the other inputs and the other rounding modes. No axiom.
-/
module

public import Mathri.Sinh.F32.CR.HypData
public import Mathri.Sinh.F32.P0.Inst
public import Mathri.Sinh.F32.Quad

@[expose] public section

namespace Mathri.Sinh.F32.P5.GenSinh

open Mathri.Sinh

def sinhf_p5 : CertifiedSinhf where
  fn := Tab.quadFn Tab.SC false P0.Inst.sinhf_p0.fn "mathri_sinhf_p5"
  p := 5
  theorem_ := "Mathri.Sinh.F32.P5.GenSinh.sinhf_p5"
  sound := Tab.sinhQuadFn_spec Tab.SC_ok P0.Inst.sinhf_p0.sound _

end Mathri.Sinh.F32.P5.GenSinh
