/-
`mathri_tanhf_p17`, the binary32 `tanh` within `2^17` ulp (a relative error below `2^-7.3`) with no
axiom (`Mathri.Sinh.t17_tanh`), in binary32 arithmetic with FMA and no branch on finite inputs:
`±(a + a³·H(a²))` on `a = min(|x|, Xc)`, `Xc ≈ 2.6`, `H` of degree 3; `mathri_tanhf_p0` on
infinities and NaN. Outside round-to-nearest it runs `mathri_tanhf_cr`
(`Mathri.Sinh.F32.TanhCrAlt`).
-/
module

public import Mathri.Sinh.F32.P17.Spec
public import Mathri.Sinh.F32.P0.Inst

@[expose] public section

namespace Mathri.Sinh.F32.P17.GenTanh

open Mathri.Sinh

/-- Within `2^17` ulp. -/
def tanhf_p17 : CertifiedTanhf where
  fn := tcFn wT17Xc (Kernel.oddPolyIR t17C t17Cs) Sinh.F32.P0.Inst.tanhf_p0.fn.body
    "mathri_tanhf_p17" "tanhf_p17_slow"
  p := 17
  theorem_ := "Mathri.Sinh.F32.P17.GenTanh.tanhf_p17"
  sound := by
    have h := t17_tanh (slow := Sinh.F32.P0.Inst.tanhf_p0.fn.run) Sinh.F32.P0.Inst.tanhf_p0.sound
    rwa [show (tcFn wT17Xc (Kernel.oddPolyIR t17C t17Cs) Sinh.F32.P0.Inst.tanhf_p0.fn.body
        "mathri_tanhf_p17" "tanhf_p17_slow").run =
      tcFullF t17Ker t17xc Sinh.F32.P0.Inst.tanhf_p0.fn.run from
        funext (tcFn_run (fun a _ _ => Kernel.oddPolyIR_eval _ a _ _ _) (fun _ => rfl) _ _)]

end Mathri.Sinh.F32.P17.GenTanh
