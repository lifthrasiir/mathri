/-
`mathri_tanhf_p6` without FMA, the binary32 `tanh` within 64 ulp with no axiom
(`Mathri.Sinh.NoFma.t6m_tanh`): `±a·P(a²)/Q(a²)` on `a = min(|x|, 7)` as the FMA program
(`Mathri.Sinh.F32.P6.GenTanh`), with a product and a sum for each FMA; the FMA-free
`mathri_tanhf_p0` (`Mathri.Sinh.F32.P0.Inst.tanhf_p0NoFma`) on infinities and NaN, and outside
round-to-nearest.
-/
module

public import Mathri.Sinh.F32.P6.NoFma.Spec
public import Mathri.Sinh.F32.P2.Alt
public import Mathri.Sinh.F32.P0.Inst

@[expose] public section

namespace Mathri.Sinh.F32.P6.NoFma.GenTanh

open Mathri.Sinh Mathri.Sinh.NoFma

/-- Within 64 ulp, without FMA. -/
def tanhf_p6 : CertifiedTanhf where
  fn := tcFn wT6Xc (ratMIR t6P t6Q) Sinh.F32.P0.Inst.tanhf_p0NoFma.fn.body "mathri_tanhf_p6"
    "tanhf_p6_nf_slow"
  p := 6
  theorem_ := "Mathri.Sinh.F32.P6.NoFma.GenTanh.tanhf_p6"
  sound := by
    have h := t6m_tanh (slow := Sinh.F32.P0.Inst.tanhf_p0NoFma.fn.run)
      Sinh.F32.P0.Inst.tanhf_p0NoFma.sound
    rwa [show (tcFn wT6Xc (ratMIR t6P t6Q) Sinh.F32.P0.Inst.tanhf_p0NoFma.fn.body "mathri_tanhf_p6"
        "tanhf_p6_nf_slow").run = tcFullF t6mKer t6xc Sinh.F32.P0.Inst.tanhf_p0NoFma.fn.run from
        funext (tcFn_run (fun a _ _ => ratMIR_eval _ _ a _) (fun _ => rfl) _ _)]

/-- In every rounding mode: the FMA-free `mathri_tanhf_p0` outside round-to-nearest. -/
theorem tanhf_p6_any (m : IR.Mode) :
    TanhSpec32 (tanhf_p6.fn.runAlt Sinh.F32.P0.Inst.tanhf_p0NoFma.fn m) 6 :=
  tanhf_alt _ _ Sinh.F32.P0.Inst.tanhf_p0NoFma_any (by decide) m

end Mathri.Sinh.F32.P6.NoFma.GenTanh
