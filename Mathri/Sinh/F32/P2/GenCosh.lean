/-
`mathri_coshf_p2`, the binary32 `cosh` within 4 ulp with no axiom (`Mathri.Sinh.shFull_cosh`), in
binary32 arithmetic with FMA: `2^(n-1)·(e^r + 2^-2n·e^-r)` with `mathri_expf_p1`'s reduction and
polynomial on `|x| < 87`, and `Mathri.Sinh.F32.P0.Inst.coshf_p0` elsewhere;
outside round-to-nearest it runs `Mathri.Sinh.F32.P0.DirTab.coshf_p0`.
-/
module

public import Mathri.Sinh.F32.P2.Spec
public import Mathri.Sinh.F32.P0.Inst

@[expose] public section

namespace Mathri.Sinh.F32.P2.GenCosh

open Mathri.Sinh

/-- Within 4 ulp. -/
def coshf_p2 : CertifiedCoshf where
  fn := shFn false Sinh.F32.P0.Inst.coshf_p0.fn.body "mathri_coshf_p2"
  p := 2
  theorem_ := "Mathri.Sinh.F32.P2.GenCosh.coshf_p2"
  sound := by
    have h := shFull_cosh (slow := Sinh.F32.P0.Inst.coshf_p0.fn.run) Sinh.F32.P0.Inst.coshf_p0.sound
    rwa [show (shFn false Sinh.F32.P0.Inst.coshf_p0.fn.body "mathri_coshf_p2").run =
      shFullF false Sinh.F32.P0.Inst.coshf_p0.fn.run from
        funext (shFn_run false (fun _ => rfl) _)]

end Mathri.Sinh.F32.P2.GenCosh
