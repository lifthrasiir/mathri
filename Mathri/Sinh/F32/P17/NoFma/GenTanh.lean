/-
`mathri_tanhf_p17` without FMA, the binary32 `tanh` within `2^17` ulp with no axiom
(`Mathri.Sinh.NoFma.t17m_tanh`): `±(a + a³·H(a²))` on `a = min(|x|, Xc)` as the FMA program
(`Mathri.Sinh.F32.P17.GenTanh`), with a product and a sum for each FMA; the FMA-free
`mathri_tanhf_p0` (`Mathri.Sinh.F32.P0.Inst.tanhf_p0NoFma`) on infinities and NaN, and outside
round-to-nearest.
-/
module

public import Mathri.Sinh.F32.P17.NoFma.Spec
public import Mathri.Sinh.F32.NoFma.OddPolyKer
public import Mathri.Sinh.F32.P2.Alt
public import Mathri.Sinh.F32.P0.Inst

@[expose] public section

namespace Mathri.Sinh.F32.P17.NoFma.GenTanh

open Mathri.Sinh Mathri.Sinh.NoFma

/-- Within `2^17` ulp, without FMA. -/
def tanhf_p17 : CertifiedTanhf where
  fn := tcFn wT17Xc (oddPolyMIR t17C t17Cs) Sinh.F32.P0.Inst.tanhf_p0NoFma.fn.body
    "mathri_tanhf_p17" "tanhf_p17_nf_slow"
  p := 17
  theorem_ := "Mathri.Sinh.F32.P17.NoFma.GenTanh.tanhf_p17"
  sound := by
    have h := t17m_tanh (slow := Sinh.F32.P0.Inst.tanhf_p0NoFma.fn.run)
      Sinh.F32.P0.Inst.tanhf_p0NoFma.sound
    rwa [show (tcFn wT17Xc (oddPolyMIR t17C t17Cs) Sinh.F32.P0.Inst.tanhf_p0NoFma.fn.body
        "mathri_tanhf_p17" "tanhf_p17_nf_slow").run =
      tcFullF t17mKer t17xc Sinh.F32.P0.Inst.tanhf_p0NoFma.fn.run from
        funext (tcFn_run (fun a _ _ => oddPolyMIR_eval _ a _ _ _) (fun _ => rfl) _ _)]

/-- In every rounding mode: the FMA-free `mathri_tanhf_p0` outside round-to-nearest. -/
theorem tanhf_p17_any (m : IR.Mode) :
    TanhSpec32 (tanhf_p17.fn.runAlt Sinh.F32.P0.Inst.tanhf_p0NoFma.fn m) 17 :=
  tanhf_alt _ _ Sinh.F32.P0.Inst.tanhf_p0NoFma_any (by decide) m

end Mathri.Sinh.F32.P17.NoFma.GenTanh
