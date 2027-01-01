/-
`mathri_sinhf_p2`, the binary32 `sinh` within 4 ulp with no axiom (`Mathri.Sinh.shFull_sinh`), in
binary32 arithmetic with FMA: a polynomial on `|x| < 1.25`, `2^(n-1)·(e^r - 2^-2n·e^-r)` with
`mathri_expf_p1`'s reduction and polynomial on `|x| < 87`, and `Mathri.Sinh.F32.P0.Inst.sinhf_p0` elsewhere;
outside round-to-nearest it runs `Mathri.Sinh.F32.P0.DirTab.sinhf_p0`.
-/
module

public import Mathri.Sinh.F32.P2.Spec
public import Mathri.Sinh.F32.P0.Inst

@[expose] public section

namespace Mathri.Sinh.F32.P2.GenSinh

open Mathri.Sinh

/-- Within 4 ulp. -/
def sinhf_p2 : CertifiedSinhf where
  fn := shFn true Sinh.F32.P0.Inst.sinhf_p0.fn.body "mathri_sinhf_p2"
  p := 2
  theorem_ := "Mathri.Sinh.F32.P2.GenSinh.sinhf_p2"
  sound := by
    have h := shFull_sinh (slow := Sinh.F32.P0.Inst.sinhf_p0.fn.run) Sinh.F32.P0.Inst.sinhf_p0.sound
    rwa [show (shFn true Sinh.F32.P0.Inst.sinhf_p0.fn.body "mathri_sinhf_p2").run =
      shFullF true Sinh.F32.P0.Inst.sinhf_p0.fn.run from
        funext (shFn_run true (fun _ => rfl) _)]

end Mathri.Sinh.F32.P2.GenSinh
