module

public import Mathri.Sinh.F32.P2.NoFma.Fn
public import Mathri.Sinh.F32.P0.NoFma.Inst

@[expose] public section

/-!
`mathri_coshf_p2` without FMA, the binary32 `cosh` within 4 ulp with no axiom
(`Mathri.Sinh.shFull_coshN`), in binary32 arithmetic: `2^(n-1)·(e^r + 2^-2n·e^-r)` with
`mathri_expf_p1`'s polynomial on `|x| < 87`, and the FMA-free `mathri_coshf_p0` elsewhere.
-/

namespace Mathri.Sinh.F32.P2.NoFma.GenCosh

open Mathri.Sinh

/-- Within 4 ulp. -/
def coshf_p2 : CertifiedCoshf where
  fn := coshNFn Sinh.F32.P0.NoFma.Inst.coshf_p0.fn.body "mathri_coshf_p2"
  p := 2
  theorem_ := "Mathri.Sinh.F32.P2.NoFma.GenCosh.coshf_p2"
  sound := by
    have h := shFull_coshN (slow := Sinh.F32.P0.NoFma.Inst.coshf_p0.fn.run)
      Sinh.F32.P0.NoFma.Inst.coshf_p0.sound
    rwa [show (coshNFn Sinh.F32.P0.NoFma.Inst.coshf_p0.fn.body "mathri_coshf_p2").run =
      coshFullN Sinh.F32.P0.NoFma.Inst.coshf_p0.fn.run from funext (coshNFn_run (fun _ => rfl) _)]

end Mathri.Sinh.F32.P2.NoFma.GenCosh
