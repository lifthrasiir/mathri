/-
`mathri_tanhf_p3`, the binary32 `tanh` within 8 ulp with no axiom (`Mathri.Sinh.thFull_tanh`), in
binary32 arithmetic with FMA: `x` on `|x| < 2^-12`, `±(e^ρ - 2^-n)/(e^ρ + 2^-n)` with
`mathri_expf_p1`'s reduction (on `2|x|`) and polynomial on `|x| < 10`, and `mathri_tanhf_p0`
elsewhere and outside round-to-nearest.
-/
module

public import Mathri.Sinh.F32.P3.Spec
public import Mathri.Sinh.F32.P2.Alt
public import Mathri.Sinh.F32.P0.Inst

@[expose] public section

namespace Mathri.Sinh.F32.P3.GenTanh

open Mathri.Sinh

/-- Within 8 ulp. -/
def tanhf_p3 : CertifiedTanhf where
  fn := thFn Sinh.F32.P0.Inst.tanhf_p0.fn.body "mathri_tanhf_p3"
  p := 3
  theorem_ := "Mathri.Sinh.F32.P3.GenTanh.tanhf_p3"
  sound := by
    have h := thFull_tanh (slow := Sinh.F32.P0.Inst.tanhf_p0.fn.run) Sinh.F32.P0.Inst.tanhf_p0.sound
    rwa [show (thFn Sinh.F32.P0.Inst.tanhf_p0.fn.body "mathri_tanhf_p3").run =
      thFullF Sinh.F32.P0.Inst.tanhf_p0.fn.run from funext (thFn_run (fun _ => rfl) _)]

/-- `mathri_tanhf_p3` keeps its promise in every rounding mode: `mathri_tanhf_p0` outside
round-to-nearest. -/
theorem tanhf_p3_any (m : IR.Mode) :
    TanhSpec32 (tanhf_p3.fn.runAlt Sinh.F32.P0.Inst.tanhf_p0.fn m) 3 :=
  tanhf_alt _ _ Sinh.F32.P0.Inst.tanhf_p0_any (by decide) m

end Mathri.Sinh.F32.P3.GenTanh
