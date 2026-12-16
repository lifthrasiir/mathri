/-
`mathri_coshf_p2`, the binary32 `cosh` within 4 ulp with no axiom (`Mathri.Sinh.shFull_cosh`), in
binary32 arithmetic with FMA: `2^(n-1)·(e^r + 2^-2n·e^-r)` with `mathri_expf_p1`'s reduction and
polynomial on `|x| < 87`, and `mathri_coshf_p0` elsewhere and outside round-to-nearest.
-/
module

public import Mathri.Sinh.F32.P2.Spec
public import Mathri.Sinh.F32.P2.Alt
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

/-- `mathri_coshf_p2` keeps its promise in every rounding mode: `mathri_coshf_p0` outside
round-to-nearest. -/
theorem coshf_p2_any (m : IR.Mode) :
    CoshSpec32 (coshf_p2.fn.runAlt Sinh.F32.P0.Inst.coshf_p0.fn m) 2 :=
  coshf_alt _ _ Sinh.F32.P0.Inst.coshf_p0_any (by decide) m

end Mathri.Sinh.F32.P2.GenCosh
