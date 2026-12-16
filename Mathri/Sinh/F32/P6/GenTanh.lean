/-
`mathri_tanhf_p6`, the binary32 `tanh` within 64 ulp with no axiom (`Mathri.Sinh.t6_tanh`), in
binary32 arithmetic with FMA and no branch on finite inputs: `±a·P(a²)/Q(a²)` on
`a = min(|x|, 7)`, `P` and `Q` of degree 3; `mathri_tanhf_p0` on infinities and NaN, and outside
round-to-nearest.
-/
module

public import Mathri.Sinh.F32.P6.Spec
public import Mathri.Sinh.F32.P2.Alt
public import Mathri.Sinh.F32.P0.Inst

@[expose] public section

namespace Mathri.Sinh.F32.P6.GenTanh

open Mathri.Sinh

/-- Within 64 ulp. -/
def tanhf_p6 : CertifiedTanhf where
  fn := tcFn wT6Xc (ratIR t6P t6Q) Sinh.F32.P0.Inst.tanhf_p0.fn.body "mathri_tanhf_p6" "tanhf_p6_slow"
  p := 6
  theorem_ := "Mathri.Sinh.F32.P6.GenTanh.tanhf_p6"
  sound := by
    have h := t6_tanh (slow := Sinh.F32.P0.Inst.tanhf_p0.fn.run) Sinh.F32.P0.Inst.tanhf_p0.sound
    rwa [show (tcFn wT6Xc (ratIR t6P t6Q) Sinh.F32.P0.Inst.tanhf_p0.fn.body "mathri_tanhf_p6" "tanhf_p6_slow").run =
      tcFullF t6Ker t6xc Sinh.F32.P0.Inst.tanhf_p0.fn.run from
        funext (tcFn_run (fun a _ _ => ratIR_eval _ _ a _) (fun _ => rfl) _ _)]

/-- `mathri_tanhf_p6` keeps its promise in every rounding mode: `mathri_tanhf_p0` outside
round-to-nearest. -/
theorem tanhf_p6_any (m : IR.Mode) :
    TanhSpec32 (tanhf_p6.fn.runAlt Sinh.F32.P0.Inst.tanhf_p0.fn m) 6 :=
  tanhf_alt _ _ Sinh.F32.P0.Inst.tanhf_p0_any (by decide) m

end Mathri.Sinh.F32.P6.GenTanh
